import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 140753863868496) (lf 57349)) (node (lf 31338833174537) (lf 11274879016) (lf 31338833174537) (lf 31338833174537)) (node (lf 1925323) (lf 954862085371232308) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 74772159856648) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7305658333200028598407) (lf 13691543628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 1015880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 1008922873085821012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320661) (lf 7231862348601457147924) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1224988445433233416) (lf 1008913531129298998) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 954849990743326750) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 747687708499165220) (lf 8389369941) (lf 8389369941)) (node (lf 1720439936224313406) (lf 7305793448880598712356) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10551960982613777399822) (lf 7527055287578597376016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 8264925065921484406828) (lf 175926223028284) (lf 175926223028284)) (node (lf 9003074085041038983332) (lf 1044942876092203076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 130857453863016) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 127554691580040) (lf 123156845821996) (lf 127554691580040) (lf 127554691580040)) (node (lf 990904631520952460) (lf 9150503894947532996662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 78074720927756) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 16643981347) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 131956428636256) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 1130531058946473992) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896983) (lf 140747421122580) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 954875276826345507) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 9150368779262130241576) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 1130511269750145062) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 134151559610406) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 8855256889685120040976) (lf 319523) (lf 319523)) (node (lf 42336097181701) (lf 8265060173910305767468) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257831) (lf 138005084799056) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 1107993268392067128) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 878294295977984016) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 105565196386356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1071978770662473870) (lf 8855392024062220468288) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 1062926485121597452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112709673787525) (lf 819747502097350696) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857884217955877012) (lf 756691607138664478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967253) (lf 1130485979774369812) (lf 8120967253) (lf 8120967253)) (node (lf 1117028512710705334) (lf 1107967979624529942) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044238822162438) (lf 116557896908816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 9150404808059149271080) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 13288824902) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8707908129171172032550) (lf 3490065) (lf 3490065))) (node (node (lf 125906229469349) (lf 918813497142902800) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504451858498) (lf 8265006131814288850990) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108807751488355205353373736) (lf 630578719991365640) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490125) (lf 8560181070686570725444) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543626759) (lf 13087604776) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 136351656640566) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 1008923970718318664) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 747675608838094862) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 810743601377476654) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1130494776001740822) (lf 2056413) (lf 2056413)) (node (lf 1153058410315284712) (lf 7231871364596804927524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118209782145159) (lf 7527028265980833103888) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 9150503887250951602216) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 2097403) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 127556503011396) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528713) (lf 8265006135112823734324) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 91268592222216) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 1071965570347958342) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3228021) (lf 1153056760107286632) (lf 548871)) (node (lf 57728185999397) (lf 123156577386536) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162635) (lf 1008905280899776564) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823949) (lf 8560172030501967134728) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282405043) (lf 131955086458956) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 9150666047623862812768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205941) (lf 747678907372978196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956877) (lf 105564055601216) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023593) (lf 9150593953745941037086) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832804045) (lf 137999715598372) (lf 14832804045) (lf 14832804045)) (node (lf 141303419248833) (lf 1153030367264423972) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12819095695) (lf 6715425569931664982032) (lf 12819095695) (lf 12819095695)) (node (lf 17248559293) (lf 8264952087519248678956) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 140754334285892) (lf 7047274567) (lf 7047274567)) (node (lf 3211577) (lf 130857722298476) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 98967723868206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 9150593966940080570422) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 90169349013516) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13624254603) (lf 1015875) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 16107143280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 140747891343368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113038991888536552793096246) (lf 9076536757075279380502) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295408787) (lf 1117015863829921888) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 810740296735686696) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 137999850012710) (lf 17248821471) (lf 17248821471)) (node (lf 3482023) (lf 91264834273318) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 7822284257551779889168) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 9150593961442522431532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 17181925456) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 129749620490296) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 878301992559493136) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 117659824472116) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 9150548936441364922432) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792527921232) (lf 8560181039900245147660) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 918813498284261508) (lf 107213658587176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508531) (lf 8264916051025648255006) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549291054145634376) (lf 10403086356) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 66528440393785) (lf 9076680872263355498518) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642899) (lf 136349106503696) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 8855301938875533361192) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 15570526312) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 1153055656166457382) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 9150539902853831098384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 1080959575597318190) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 78074452492296) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277145) (lf 1153030369411907652) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 116561118134336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852433491) (lf 1080987063388209224) (lf 7852433491) (lf 7852433491)) (node (lf 16577880275) (lf 127552879132686) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480971) (lf 864790095440904244) (lf 10671480971) (lf 10671480971)) (node (lf 135801968320663) (lf 864777994706092062) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 137998776074262) (lf 2056415) (lf 2056415)) (node (lf 140754200461544) (lf 11006312484) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1237129) (lf 9150341744470226436112) (lf 1237129) (lf 1237129)) (node (lf 516127) (lf 8855392010868080934952) (lf 516127) (lf 516127)) (node (lf 7852564517) (lf 138001997414456) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 13288210502) (lf 3260711) (lf 3260711))) (node (node (lf 127005875314855) (lf 112160789856286) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 954862082686779444) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 9002758780282980319240) (lf 16040943787) (lf 16040943787)) (node (lf 3424615) (lf 8781695123058330501190) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3309943) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 95669054717996) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 8855301946572114755638) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 1153030365385375752) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9740205152083120300036) (lf 14362632278) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308953267) (lf 123159530176596) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 1130493675550572552) (lf 7986667591) (lf 7986667591)) (node (lf 1117027414004498612) (lf 17181081620) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1543675923) (lf 112163272884296) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 7822194198753371848744) (lf 516157) (lf 516157)) (node (lf 794719) (lf 1130538757407031332) (lf 794719) (lf 794719)) (node (lf 141303352131776) (lf 9003074047650059616292) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1843359) (lf 7822230214356251344912) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 8855256905078282829868) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 17181868148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 918839882200711232) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 747674509326467084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 107212987498526) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 6715371534432717832222) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 16845471756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440055) (lf 108861718052886) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295670933) (lf 92368640737296) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 1130538757541249062) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 882796791798988838) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 963849490866438160) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 8264952088618760306734) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642313) (lf 1130537662727225452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 1062977062656868408) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 963877532305375248) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 12080611380) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1116998269026631744) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347177) (lf 666610815545278478) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918828891648401540) (lf 1080956280485314600) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 30239992635415) (lf 7822203200455068467230) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956256328) (lf 1130511268542185492) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121131113) (lf 9002902903167637831702) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159239) (lf 7526983229984559317008) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 1008898681950765096) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 15973179502) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 15570108472) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 8855446040869469945872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 8855446057362144362542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 6124994647185017716744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490139) (lf 140750642348100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 136352327729216) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 9150539935839179931724) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 882783596854050830) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 1008913530995081268) (lf 11745222791) (lf 11745222791)) (node (lf 1107986125593821334) (lf 963857187447832606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 85222218137622) (lf 1728667) (lf 1728667)) (node (lf 1711436585663037500) (lf 127554355527716) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1302683) (lf 7527046280379342618640) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 8855401018067335692328) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 138005084799032) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 17181491270) (lf 3309867) (lf 3309867))) (node (node (lf 8486322024707362447522) (lf 131951999451166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047094345) (lf 1116991671688036404) (lf 7047094345) (lf 7047094345)) (node (lf 68726792478797) (lf 108860778528776) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178861) (lf 1062977062656868432) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 11543314476) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960629957) (lf 1080963973643829302) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 140746615816200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 882786896194338836) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 117653516124227) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 7084333443002902364200) (lf 516139) (lf 516139)) (node (lf 778271) (lf 16845684774) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 819734301850910736) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 918828887084433452) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118569510) (lf 140754334302278) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408193) (lf 1044942872669356088) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 9664225296) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 122059348295822) (lf 7822338327135587500096) (lf 122059348295822) (lf 122059348295822)) (node (lf 1080995317913796782) (lf 129751768203276) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743115) (lf 1080971123556745246) (lf 95117487743115) (lf 95117487743115)) (node (lf 846776247694688404) (lf 7822176178857304195102) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510272585) (lf 747682759824424974) (lf 6510272585) (lf 6510272585)) (node (lf 1117028513516142806) (lf 17181098006) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 47830836371475) (lf 100065222246416) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 819747495990444072) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1269816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1062940778772955174) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 7822338300747308433424) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 9150404811357684154414) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487820872) (lf 140754334695542) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342663) (lf 140753326932024) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 89619862355984) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 116560447045686) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 112158508154952) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541484) (lf 6125057700878335901710) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 25840603750411) (lf 864785697394393132) (lf 25840603750411) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 810734799177547806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765570287955020955674) (lf 1130537656821645332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141303956300021) (lf 140747555340310) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118208171532435) (lf 6641584550441164013584) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 7822338313941447966760) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 16510050422) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 16509747256) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952419553314) (lf 1116971880747565072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465768) (lf 90169080578056) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408225) (lf 1153051260133146692) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 589859) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 14362001480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1080976069077368908) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305913909) (lf 1044913185855504398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 98966986260532) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 918821193724297246) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 1107970730551590934) (lf 1810525) (lf 1810525)) (node (lf 210014640652382) (lf 17181212708) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 34636696838159) (lf 9150359758868735950864) (lf 34636696838159) (lf 34636696838159)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 891820488761327684) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 16375513168) (lf 3359023) (lf 3359023))) (node (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 12175328511995280900106) (lf 8855355988668131672116) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 130851011411976) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244399) (lf 140753058463824) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 140753998102608) (lf 90117)) (node (lf 57728185999399) (lf 112161460944936) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663115) (lf 8265105214304626065460) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 140746615619592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1122313) (lf 13690830915) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 116561923440716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 9150666041026793046100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320629) (lf 8707601874500905631764) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1225023080250851340) (lf 1080963977066709046) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953542185) (lf 8265105202209998159902) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 1130494776941264932) (lf 8389369933) (lf 8389369933)) (node (lf 141303956250849) (lf 8781532974780047196196) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 86441664369572064459407374) (lf 7822203192758487072784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028280) (lf 7084360466799689891884) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 134155988795496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 127554691563656) (lf 131952938975276) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062962225558880396) (lf 8855392018564662329398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 666609716033650700) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 16644333688) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 136354475212896) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976533143) (lf 1130533257969762312) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 1153055654958497812) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039678052057092) (lf 1080976068271767587) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548459) (lf 783718702461075496) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 891803996086911014) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 135251071254566) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 7896161321232462676012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577847527) (lf 135250333057104) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 140750642249784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 774708755769425936) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 12080185396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53331750395977) (lf 9150539929242110165056) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 882782498147827724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552868493) (lf 864783498371137576) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675319459988) (lf 6420241643651337650206) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120868937) (lf 1130493676355878932) (lf 8120868937) (lf 8120868937)) (node (lf 1112522164304265398) (lf 140747555143702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777044239291965446) (lf 117657408552976) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 864783492264230952) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 16845946950) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 9003056034351061729318) (lf 3522833) (lf 3522833))) (node (node (lf 99517413499013) (lf 7896161305839299887120) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 864786794288775214) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803303) (lf 8559919828922833928200) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178833) (lf 8781541999571487998020) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617368583) (lf 11543085091) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 12214829110) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309182611) (lf 1080981565829988424) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 8560036925811680657422) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671497359) (lf 864786796906020910) (lf 10671497359) (lf 10671497359)) (node (lf 135801968418983) (lf 7896026205547059920926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (node (lf 140754200477940) (lf 8707610890496253411364) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7896026205551422750854) (lf 7822176171160722800656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516151) (lf 918826691282436136) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 107762541953080) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 129755526299716) (lf 3309861) (lf 3309861))) (node (node (lf 96218610196615) (lf 100066161770526) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9150449850652492824628) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 7231871349203642138632) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 1098987168514834502) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 1153055660864077932) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1116991671956865076) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 1153029265873731592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79791760605864921497911300) (lf 14227767363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 1117015861212676192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641074869) (lf 9932570644) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9731956873) (lf 918839888039215168) (lf 9731956873) (lf 9731956873)) (node (lf 11511056563710617616424) (lf 1008893186271871006) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 123160135106764) (lf 891802896575283236) (lf 123160135106764) (lf 123160135106764)) (node (lf 141303889133792) (lf 8707908128071660404772) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 8191210140077751713934) (lf 7084360451406527102992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 810742499248603180) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 108862053679174) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 135255768875116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 1008906380411404342) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 7231862344203410636812) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 16644014200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 140754333794312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538391) (lf 91269531746326) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117110136283283) (lf 123156242071648) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 7527082322370501181480) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1130534359494672422) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 1062940778772758566) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1008900882853265452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 134148203872312) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 89619861930000) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 123157382692916) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 8855446067257749012544) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 9076689873965052117004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7527046280383705464964) (lf 918841537642201128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772698647) (lf 9150359766565317345310) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956272724) (lf 16845537300) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147497) (lf 1153029266813255702) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671546503) (lf 9664692240) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 918826688061177896) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 16846225512) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 13153894456) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 954842294161932304) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 8265060175009817395246) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 639585919246123016) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293529) (lf 1044942872669454404) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (node (lf 11142328842320922066958) (lf 117660629778496) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6241820693) (lf 1117015860944044104) (lf 6241820693) (lf 6241820693)) (node (lf 16577880243) (lf 129751902421006) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 98966985834548) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 7822284265248361283614) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 882790749182656534) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 107763145932836) (lf 2056435) (lf 2056435))) (node (node (lf 1220745) (lf 756683910557270032) (lf 1220745) (lf 1220745)) (node (lf 12953575607) (lf 9150539916047970631720) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 10402529336) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 127556637229126) (lf 3309863) (lf 3309863))) (node (node (lf 100617059360903) (lf 116558836432926) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028805) (lf 963869282075738164) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023324234301610) (lf 1153012773199069192) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178857) (lf 9076843028238220197958) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 98967589650476) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 864791192335286326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 1044909887320621064) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731907719) (lf 14362001475) (lf 9731907719) (lf 9731907719)) (node (lf 16308920467) (lf 131955623329876) (lf 16308920467) (lf 16308920467)) (node (lf 5839052823) (lf 10402988040) (lf 5839052823) (lf 5839052823)) (node (lf 1117027414004367540) (lf 882786895388934164) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10134659219) (lf 116561319460936) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 7895981175048344272936) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 140748495478820) (lf 6510338079) (lf 6510338079)) (node (lf 1157561459784024256) (lf 1153051257985663012) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15100797073) (lf 8264952072126085890064) (lf 15100797073) (lf 15100797073)) (node (lf 680003) (lf 9150404810258172526636) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1130533262130511942) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 17181884534) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 116559910174766) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 954868679756546112) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 9395699724) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217707533) (lf 918841536971112478) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996881045) (lf 7084306415907579953182) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272597) (lf 85221546852364) (lf 6510272597) (lf 6510272597)) (node (lf 136905775308983) (lf 10066984982) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136283269) (lf 94567664025616) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 9150395800859894513704) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 140748629696550) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 1153029267886997542) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1080943082922901520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 7084369475098456277038) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642281) (lf 1130538762775740532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 1099005860212703288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 1008895936393117712) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 105565330604086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843385361) (lf 954875276826345544) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731837160) (lf 82472901722126) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 92369916493864) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 8264925058224903012382) (lf 65424633258023) (lf 65424633258023)) (node (lf 778333) (lf 1130512368053829652) (lf 778333) (lf 778333)) (node (lf 66528306077753) (lf 1044917583902015510) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 7822131135164449013776) (lf 14429642887) (lf 14429642887)) (node (lf 105565801316524) (lf 1080956277062434856) (lf 105565801316524) (lf 105565801316524)) (node (lf 1990851) (lf 16846274670) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 15838576696) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 9150593946049359642640) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9150593962542034059310) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579048063144) (lf 7305586267904576503816) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539291) (lf 8707908145663846449220) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 12885917760) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 954875279510765644) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 78070694739982) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745353871) (lf 1080962877555081268) (lf 11745353871) (lf 11745353871)) (node (lf 1107989974220062870) (lf 1080950779504295966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 1130531059885998102) (lf 2056395) (lf 2056395)) (node (lf 1711436585662906428) (lf 129753378816036) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269907) (lf 7822194185559232315408) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 9150548923247225389096) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 135250333057080) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 15570108496) (lf 3375405) (lf 3375405))) (node (node (lf 8486285992611741450374) (lf 136350046027806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416009) (lf 98964368588852) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478765) (lf 9127460872) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244397) (lf 1071984262045827152) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 112161729380396) (lf 127554691580068) (lf 127554691580068)) (node (lf 121509793800333) (lf 1116992771199664182) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 9003056017858387312648) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11342520453) (lf 16107044899) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864371) (lf 131955757547606) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 85221278613512) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 1062930883168305172) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 117660831105096) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 783718698971414568) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 91269867438118) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 15101075601) (lf 7527091316375616405520) (lf 15101075601) (lf 15101075601)) (node (lf 1728707) (lf 1080958476085690412) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 127553751547984) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 1062957271447273528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 734173610343907344) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 136351119769646) (lf 24741897609229) (lf 24741897609229)) (node (lf 130855441318030) (lf 8265060184905422045248) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 17181016076) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 774711505823563816) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319574692) (lf 8264898036627138740254) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120967255) (lf 10403037198) (lf 8120967255) (lf 8120967255)) (node (lf 1117028513516142774) (lf 882787994900561942) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 47832446984211) (lf 105562780467216) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056347) (lf 7527091329569755938856) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 2056248) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 1098969576328790054) (lf 3326221) (lf 3326221))) (node (node (lf 95119098552453) (lf 8265060158517142978576) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 864786790799114286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 76974940848136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244363) (lf 1108019656671526968) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1543577607) (lf 10940039198) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 117659958689846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 963886874261880904) (lf 16309199059) (lf 16309199059)) (node (lf 140753663541480) (lf 7231862345302922264590) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96216999387275) (lf 918828892922937388) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 7527082316872943042590) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 136905775554793) (lf 9076843001849941131286) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118209782145171) (lf 6715371526736136437776) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 7896125290236420390952) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 16846340214) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 2097208) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 8264961099116549947444) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621449384) (lf 7231862342004387381256) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473761) (lf 1153055658179723332) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 1335368) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 15033172040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 8855401042256591503444) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329300533) (lf 1153055654555844622) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361898509) (lf 864791194952532022) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136309) (lf 7896161313535881281566) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1130538756467507222) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652350) (lf 882795691481956388) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10551816850382935736334) (lf 774698309066784784) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 1008898683830009896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1130512371275055172) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 16509747280) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174565) (lf 98967321215016) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679563) (lf 8265096207105371308084) (lf 1679563) (lf 1679563)) (node (lf 68726792429645) (lf 134149546344456) (lf 68726792429645) (lf 68726792429645)) (node (lf 3285391) (lf 140753326932048) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 9076897090125446414440) (lf 155653)) (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 8855446060660679245876) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 7305793433487435923464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 22541129293831) (lf 13691805772) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 9150593984532266614870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 91269397528596) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250851336) (lf 1080971125167358006) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524816023605) (lf 8855401012569777553438) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305045) (lf 11007123492) (lf 15101305045) (lf 15101305045)) (node (lf 141303956250817) (lf 1153029267752779812) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10671546511) (lf 8855220860888101011472) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 810742495758942252) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 135255500439656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 8855401025763917086774) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 7305586270103599759372) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 15033401440) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1130537656016338952) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7231862349700968775702) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645083369476) (lf 963886881576763476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 6715425583125804515368) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 17181229094) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 819734305340571664) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 8265096202707324796972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 138005219033168) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 1107994367903711288) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 810737552788455440) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 112162266251316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843418185) (lf 954868682440998976) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171752) (lf 8560172032700990390284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112711552835717) (lf 878307491728326696) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 774706002158518302) (lf 1499191) (lf 1499191)) (node (lf 8120967241) (lf 747682760227078164) (lf 8120967241) (lf 8120967241)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 123154966773776) (lf 10671546515) (lf 10671546515)) (node (lf 8389140541) (lf 7896071247040891846696) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1269840) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 9076843010646034153510) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 8265096187314162008080) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 918829986596061230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404841) (lf 6051171642093026263048) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211601) (lf 9002902928456405270596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764852231) (lf 11544059948) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 12885491776) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 1117010363385823304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 9529917454) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 95662343831587) (lf 11745239183) (lf 11745239183)) (node (lf 105015642742935) (lf 8264961087021922041886) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 16845553686) (lf 1827027) (lf 1827027)) (node (lf 136905708437736) (lf 9002758795676143108132) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1237141) (lf 8264898028930557345808) (lf 1237141) (lf 1237141)) (node (lf 4228243487) (lf 7896161319033439420456) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 138001863180344) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 134153572876356) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 105563719991326) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 864790092823658548) (lf 5436416069) (lf 5436416069)) (node (lf 15906726059) (lf 7305658325498614562824) (lf 15906726059) (lf 15906726059)) (node (lf 3195235) (lf 1107994367903793222) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1153056760509939822) (lf 1106053)) (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 864791188845625398) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 891787498379329544) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9740205152082650513412) (lf 14228676692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 13691224140) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 16844980251) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 9932767252) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731940489) (lf 954868685058244672) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364200) (lf 1080950780309930014) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 141303889133760) (lf 9003056033251550101540) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1302673) (lf 810727102596153360) (lf 1302673) (lf 1302673)) (node (lf 565315) (lf 7822239236948668891180) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 138001997496390) (lf 7986864231) (lf 7986864231)) (node (lf 3359035) (lf 17181802604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 9150666024534118629430) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 91268860657676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624270987) (lf 810737553727979550) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 6420223629252828135454) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 1130484879725854732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775538359) (lf 7305658333195195957270) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147925125) (lf 123158389555296) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 7822230227550390878248) (lf 1564827) (lf 1564827)) (node (lf 140752589668572) (lf 1130537658029604902) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 140748628885542) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 918813493921644560) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1080958476891324460) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 135247849717816) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 79169669586960) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 131953475846196) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 9150593972437638709312) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363565) (lf 1044912086343876620) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401546) (lf 954855490918711336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508519) (lf 6715398556030482104350) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248285167688) (lf 85222083723284) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440295481) (lf 891795194960723990) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282224791) (lf 6420178585559972954128) (lf 12282224791) (lf 12282224791)) (node (lf 12953559221) (lf 954855485617012776) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 15838961772) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 13288128568) (lf 3277079) (lf 3277079))) (node (node (lf 8412490009117514285188) (lf 9150548910053085855760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036103) (lf 8855355985369596788782) (lf 14430036103) (lf 14430036103)) (node (lf 136904835899561) (lf 8559928836122088685576) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 1062957271447371844) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 123158187999296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433477) (lf 123153624596552) (lf 7852433477) (lf 7852433477)) (node (lf 16309182643) (lf 135249460641806) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 954862087988478004) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974220161190) (lf 7896071241543333707806) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 1130511268676403222) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427))) (node (node (lf 10067542152) (lf 6715389541134645952528) (lf 10067542152) (lf 10067542152)) (node (lf 12953575599) (lf 954855488301465640) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 138004279394360) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 129755660517446) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 117658348077086) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 1008905279020531764) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 9127264264) (lf 1941613) (lf 1941613)) (node (lf 3211625) (lf 9076897071433748742214) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 100067101294636) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 963870381587365942) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1098953083654373384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11342520455) (lf 15033720928) (lf 11342520455) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 136353669906516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667543) (lf 16845438984) (lf 7986667543) (lf 7986667543)) (node (lf 1103514964915290292) (lf 81369229623316) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013707411) (lf 117653516124195) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 8264916056523206393896) (lf 499739) (lf 499739)) (node (lf 778327) (lf 140754334023716) (lf 778327) (lf 778327)) (node (lf 1157561459784024256) (lf 1153055656032239652) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1581201) (lf 810727106085814288) (lf 1581201) (lf 1581201)) (node (lf 1614019) (lf 864785691287486508) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 891820483057057848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 117659421818926) (lf 15771984011) (lf 15771984011)) (node (lf 16040845455) (lf 1008911876090298432) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797121270329483274) (lf 1008895937332641822) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134702859460773) (lf 756691603649003550) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167561) (lf 1130531059214909452) (lf 5839167561) (lf 5839167561)) (node (lf 135805995245751) (lf 127553416003606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087049461892) (lf 95667175669776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 810740300225347624) (lf 2056371) (lf 2056371)) (node (lf 876647) (lf 140754334040102) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 1153030367398641702) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1116971880478736400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839618) (lf 7896026214343152943150) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129453998121) (lf 140753864188020) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260743) (lf 1108013059601662008) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 1080953530431176720) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 12214403126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192721) (lf 1080976068271767624) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 7305586271203111387150) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 17043571204107) (lf 783720904101576748) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258007) (lf 8855220868584682405918) (lf 65424633258007) (lf 65424633258007)) (node (lf 761883) (lf 1130531059751780372) (lf 761883) (lf 761883)) (node (lf 8121131065) (lf 1098960780235767830) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429905047) (lf 9150296708473952649232) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 1116985074618269736) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 16375832692) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 15972810808) (lf 3440927) (lf 3440927))) (node (node (lf 30239724216359) (lf 1008885489690476560) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 1008901982364893230) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461608) (lf 675614716265152520) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3318163) (lf 9003056050843736145988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 13690830920) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 8855401037858544992332) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 140747018272782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6420178585566483398790) (lf 1080971125033140276) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653868811560468630) (lf 86869740683294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 1130533258909286422) (lf 1663131) (lf 1663131)) (node (lf 1711436585126035516) (lf 134151425392676) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1269899) (lf 7895981161854204739600) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 963862687556223016) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 138005219033144) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 15838576720) (lf 3391789) (lf 3391789))) (node (node (lf 8486322021408760414342) (lf 10604216350) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930661) (lf 127552476479496) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162479) (lf 1099005860212703312) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 116559775957036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 7822338321638029361206) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1153049057083326472) (lf 1957999) (lf 1957999))) (node (node (lf 11342585993) (lf 16107462768) (lf 11342585993) (lf 11342585993)) (node (lf 64324987412517) (lf 136353804124246) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 137997836746760) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 1098959680724140052) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 136350381572168) (lf 14161436819) (lf 14161436819)) (node (lf 11584834534455200006170) (lf 7822203205952626606120) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 137999849816102) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 11140726822) (lf 3219847) (lf 3219847))) (node (node (lf 123158188507280) (lf 7822239221555506102288) (lf 123158188507280) (lf 123158188507280)) (node (lf 1613893) (lf 1116987273641525292) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 138004279394384) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 1071964470836232248) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 878288798419763216) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 11677958190) (lf 59926403964965) (lf 59926403964965)) (node (lf 130856783528078) (lf 9150503900445091135552) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946281) (lf 882782497342423052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 783718705078321192) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675319574676) (lf 8855193846986918133790) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120885321) (lf 16845488142) (lf 8120885321) (lf 8120885321)) (node (lf 1117028513516011702) (lf 891795194289520662) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47830836371463) (lf 9664266256) (lf 47830836371463) (lf 47830836371463)) (node (lf 9224227824150015983770) (lf 8264961092519480180776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 13154607172) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 1107976775717748774) (lf 3375377) (lf 3375377))) (node (node (lf 125905692598437) (lf 8855355968876922372112) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 7527136368864564609070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 7231754255613330292744) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293515) (lf 140753863868472) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 123157516910646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 1080980466318344264) (lf 14295916691) (lf 14295916691)) (node (lf 140753663525096) (lf 8560027918612425900046) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731956875) (lf 918841537910636588) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 8264952079822667284510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 1130493676490096662) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 9076897045045469675542) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 100615985488007) (lf 7084306408210998558736) (lf 100615985488007) (lf 100615985488007)) (node (lf 532543) (lf 8265060171711282511912) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 2097179) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 108864805060676) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 94568603549726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 864790089333997620) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 1044943972181082182) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 589891) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 16107044936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510330671253) (lf 963886876812034132) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 7231799298206673846292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898505) (lf 100066497462326) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558569) (lf 8855392005370522796062) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 140747891458070) (lf 6510321741) (lf 6510321741)) (node (lf 210014640521278) (lf 1062939679261130788) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10551960965571011592206) (lf 7084333429808762830864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 1116985074887098408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 107762542051396) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 2097232) (lf 3506479) (lf 3506479))) (node (node (lf 22542605918217) (lf 100066832859176) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 8855392017465150701620) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 17180983304) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375473) (lf 140753461166160) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155655) (lf 3195253) (lf 1153055660595642472) (lf 155655)) (node (lf 31338833158153) (lf 117659019165736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 882780299124572168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 40133315338247) (lf 14227767331) (lf 40133315338247) (lf 40133315338247)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1008923972597448790) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 7231871355800711905300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724190736521) (lf 1116992774085738550) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279119913) (lf 9150548917749667250206) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 16845668388) (lf 15101305037) (lf 15101305037)) (node (lf 141303956119745) (lf 9076689887159191650340) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 14966579351) (lf 9150368766067990708240) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 7822230229749414133804) (lf 17248559295) (lf 17248559295)) (node (lf 7986815079) (lf 1130538759554515012) (lf 7986815079) (lf 7986815079)) (node (lf 3178809) (lf 17181769832) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 11543740460) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 8855446061760190873654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 675616915288408076) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 1335420) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 136355548954736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 1130538755527983112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 7305649325995941199894) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1080981571400237142) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 7084360464600666636328) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 91269867634726) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375365) (lf 882796790993584166) (lf 3375365) (lf 3375365))) (node (node (lf 1351843) (lf 864770298124697616) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 8855392013067104190508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 17181139024) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 127550328799288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 819744752043212816) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 116560312827956) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388905489) (lf 8855401031261475225664) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792662171728) (lf 891789697402585100) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 774698310208405636) (lf 92369916067880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 7822194193255813709854) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449786155080) (lf 1130494775867523092) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147509) (lf 882787995705966614) (lf 8121147509) (lf 8121147509))) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 4094074925) (lf 8265006128515753967656) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 2056272) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1153049059096592422) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436549) (lf 8855391997673941401616) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 1008901980485648430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 6124958618387998687240) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211609) (lf 9076689904751377694788) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 112163071557696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1744981) (lf 117656066375752) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 9530114062) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 819754099167117364) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 9150404802561591132190) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 85222217941014) (lf 1827019) (lf 1827019)) (node (lf 140754200477928) (lf 1153012775078117412) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10134659209) (lf 8855193839290336739344) (lf 10134659209) (lf 10134659209)) (node (lf 516143) (lf 8265096200508301541416) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 108862053597240) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 17181474884) (lf 3162407) (lf 3162407))) (node (node (lf 100616656707719) (lf 10603790366) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 918833285130944564) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 747672310303211528) (lf 16040943819) (lf 16040943819)) (node (lf 3228003) (lf 140750776565830) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 11275305000) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 8560181037701221892104) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9740205152083120300038) (lf 14362001443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 5839151127) (lf 138004279394331) (lf 5839151127) (lf 5839151127)) (node (lf 1117027414004498644) (lf 134150351650836) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79724123619464) (lf 1008911880586788928) (lf 79724123619464) (lf 79724123619464)) (node (lf 11511308769138242388008) (lf 774711499716657192) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135)) (node (lf 141303889002688) (lf 1153049058962374692) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1581215) (lf 7527082309176361648144) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 17181818990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 11677532206) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 1116992771468492854) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 7231871351402665394188) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 89620801454110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 6641584558137745408030) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553853078) (lf 10403020812) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440087) (lf 10066788374) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14295408773) (lf 86871082516496) (lf 14295408773) (lf 14295408773)) (node (lf 2056383) (lf 7896017203845363302440) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 1107976778201088038) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 954842291477479440) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7084360467899201519662) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130537662458789992) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 17180524600) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 954852740864573456) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 136351522422836) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 1008911877969543232) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1062926485121794060) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918828891447050372) (lf 954870334661230632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 783713201413275678) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549304248956272712) (lf 137998641856532) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147449) (lf 8560181045397803286550) (lf 8121147449) (lf 8121147449))) (node (node (lf 14429708439) (lf 711647910793822224) (lf 14429708439) (lf 14429708439)) (node (lf 12953559213) (lf 963862685005971496) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 16846258284) (lf 1925315) (lf 1925315)) (node (lf 3293463) (lf 655416) (lf 3293463) (lf 3293463))) (node (node (lf 8412526037914533249156) (lf 963849493416689680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777927) (lf 8265105211006091182126) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803241) (lf 666607517010395144) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391835) (lf 1098986069003206724) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 131954281152576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704818709) (lf 8855392030659290234956) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056519836713138) (lf 17181032462) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480967) (lf 1008905283517022260) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220161174) (lf 9150449838557864919070) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 891797948437413910) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037532) (lf 11006509092) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 253979) (lf 774698305577123856) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 8265105207707556298792) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 138004547862584) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 135253218738246) (lf 3457321) (lf 3457321))) (node (node (lf 6715398561535624495238) (lf 123155906297886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 1080962874132201524) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 107761266884616) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309929) (lf 1153055658313941062) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 105564659515436) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 1008906378532159542) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 1107960283043332104) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9731907717) (lf 15033172035) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 14228095060) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1130511267736879112) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117027413064843444) (lf 7305793440084505690132) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14161191059) (lf 117658683621448) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 6641611585233067819048) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 11141341222) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 11140530214) (lf 3162371) (lf 3162371))) (node (node (lf 1843345) (lf 7084369458605781860368) (lf 1843345) (lf 1843345)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 107757508788280) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 10939924496) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 123156980039726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528134) (lf 1116998268757803072) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 9395896332) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 1008913529518686238) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702322458773) (lf 7527028273677414498334) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120885333) (lf 1130537656284774412) (lf 8120885333) (lf 8120885333)) (node (lf 135805189939383) (lf 135249997512726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 7084369471799921393704) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 458779) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 1044926379995037734) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 79173159288848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954875284410613892) (lf 8264961095818015064110) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500509225) (lf 140754334679156) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 140753058463800) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1116982327450206224) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226405969936) (lf 1117004865827602504) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507124990184) (lf 9076473702282449567758) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 25840603766799) (lf 810742501865848876) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 9150368773764572102686) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 1130533258775068692) (lf 778267) (lf 778267)) (node (lf 8121032761) (lf 1107967979624726550) (lf 8121032761) (lf 8121032761))) (node (node (lf 100615985488019) (lf 6420223621556246741008) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 92367298822184) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 16846323828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 16375513144) (lf 3473695) (lf 3473695))) (node (node (lf 56628003282983) (lf 1080943083728535568) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259987013) (lf 819754093060210740) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425576) (lf 1153003977105915912) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375457) (lf 1153049061109858372) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 14227767368) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 1008918475039309900) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867061) (lf 882783597659455502) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 1116991674574110772) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 9150503881753393463326) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1130537656955863062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088509751603462204) (lf 135250937036836) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302559) (lf 8264916043329066860560) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 8855446054063609479208) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676933) (lf 17180327963) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 15972810832) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707295297670) (lf 94569274638376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 8265060178308352278580) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930637) (lf 129751499767816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211631) (lf 1108013059601662032) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 117659287601196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464516) (lf 8265060179407863906358) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211051) (lf 1153055654153191432) (lf 7584211051) (lf 7584211051))) (node (node (lf 756683911430455428) (lf 16107044931) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987412501) (lf 14362312790) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 1107966880113098772) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7748434236364146507923) (lf 10939760712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 8264925063722461151272) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 882796796832153638) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 7896026197850478526480) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 94566322077740) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 134150821412944) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 1098986069003108408) (lf 3506497) (lf 3506497)))) (node (node (node (lf 78582687194285503361908741) (lf 756694357259911184) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 59926403915789) (lf 100067638165556) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783495310) (lf 918839885421969472) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946257) (lf 76971183112204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95117487743109) (lf 810740302842593320) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098977826827436180) (lf 9150341752166807830558) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510256201) (lf 85221681070094) (lf 6510256201) (lf 6510256201)) (node (lf 9150697582724241866934) (lf 82468741251094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 112159850332176) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 16845930564) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 140748629082150) (lf 3457297) (lf 3457297))) (node (node (lf 99517145063557) (lf 9150503874056812068880) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 7305541231908302716936) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342667) (lf 891820483728162884) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 116556554731592) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 91268994875406) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387271) (lf 94568939749420) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730988573316399126) (lf 7084369466302363254814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 747682760361295894) (lf 1810635) (lf 1810635)) (node (lf 141303956283625) (lf 91270471270436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118209782210711) (lf 756683907067609104) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 8855355982071061905448) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 2097307) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 13153992772) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 7822284277342989189172) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 1153011673687425032) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 1062958370958999622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 1597512) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 16643981384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 9150593983432754987092) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 675621313334919188) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361882121) (lf 107214598111286) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 9150539910550412492830) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 140754333909014) (lf 8389402717) (lf 8389402717)) (node (lf 210014103650366) (lf 140748494667812) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10551960982613777399830) (lf 783705504831881232) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 783720897994670124) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 138001863278660) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 129757942218856) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241189) (lf 105564391079976) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 9150539922645040398388) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630988) (lf 882780298319167496) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408241) (lf 1108019656671526992) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p36205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc41755105a20a441c884510b8a7614f431c5109a20a3e9a883c6d51fe91ec62bb88208367205c3d883c4806b067c01a823f0365441636b86d11f55440e33190488d83029407a40cb814a032a35ec6bd0a8e1b02880cf751eee18f47b950ff835207de2d581f6a1fb0db483850fb906a1e4e18e87a30f2543e616e90f7905e1e1640a8784a1eb095412e822d019143ce35d86b905d212a2878c0a5019143be0ba80c8a13f116c33748079032201a7c2d09f1f0943b60d5822d004d434e02f90d2a1d70b340ee50e98036155a873c597078b0e3c1e250e58da21b5c7dd50e3871e01ac1e3480b8ec21fec40550e185120cf286fc1a90b4e155a86ed02d0e61436e28e8438a1b301b48554991a1b2265433a8990a1b319dc33c89caa1af206439950d5a05a1faa869c38f078a022c868c7b1102e1cc2867c22b04f143366b882a119b1432e02383baa193155c375866909ed431e18e879710561e320dbc19f20be06da862c35906f9430e1a286f0a18313fc37743a7871a0e9a85fc38f078142f640b87b0a177138c27a8420a173067c0d950b786921bc2859c6eb216542d61c6855f07ce0e9a859c66509ed42c61508561007206d2857c55f07d616f2856c1a100ce0b2c0ed8767861a1d9c40b8786a15708ac05580f481a3053c290818a819b033400780d08f930d643e450a9869617f437a50a7868a13fc28790a58a4e0e043ee87df0f3d408e28185f720451c7602883b68e37002c38e871aa147149c37f90a1a02e1f5a7c2cf510d9e3e1284fc6d70d963d6284ec5710769426e2b982130ba93cee2b081b28013002407f8f3aa1330bbc255828908b204d2004c0ff00be00247b4447b88ea11ec27b50978a4a0672138c0ab04e203d284ac29106793fde28484249d1b1a2c37247f585120bb2004c00921291f261a283808e8f1d1c7d386cb1f591d1e36b86cf1fed021e3af8788801316b484b80ff00123d7c02c8e670b5a06a41cb8747010a021c07b808300ae41ac0fa827704e209d40b28e8d1e9e1f2410983d11dde123425282a11ef61b3c60d874508e23df436f8f788f933d3c7bb825f030a35146a383970fea3dca38fc71f0f921332004c5ad0012425e1cb805702aa0f42848ca8b016628923c5c7fb0f151d1e07f87471e77016c759474781fe017c3a38f689cc30e540d38053004d34a622c84f6856b0abc15a833c8e8f1d1c16280ff010a021c07b805d00b2020c02b8397212241ac7988d271cc234a40c280f5085a10c40b2800f003e3a247948163091a129424e8f3d09ee1b3c79d83bb0af615c42bf86e5043e2d52848d091212b03fc02e8f1c9e77119c23d8745054a3cea849c50909ed42463a380ff010a021c07b80590106059473382c500ae06a42d681f5072e02c413882771ebe3a347a78d471a8a42447b9857104260f44777842d08621234252849d05423dec27b86cf0e8a119c23883b51ef210647ba85eb04ae08fc2ab8b9d0d062e123a2c00700021d12848c2771eee35146a38f4f04ea09c40c282c500ae06a42d681f504be0e5c2d787f58dae16141118053085a10c407580270232046c19e84f721223dd42ad863d0bbe16f431487eb102e1fd2848c0530afe106412783bd03a21414406c34d03391c86390880ca11f1d7c3f6508d8afe014c1dc508b8faa1eb23a2c1250e8a13323afc8190ebd1d9608a833c8e4b1c943b240af82ea02ba834c0f70339002607f8085010e059402e805f00b2015c00480070002399c7b48f1d1d1a3d3c21981a90b5a11bc7bb81f521163dcc1098eef0ad60a8483483a8a1170024000855f0b0a1b5c2de90550751422622c8162a10f1fec3e450858a0e420e1fd8420a10306ec01347518c3a09fa3a3c2c501fe021c02d805d00be015c004800700023da47598f1d02ca06a42d68e8d03ea11bc09187470e3e1eac1d4855f0ad63dcc1098eee8e5f1d44397907f8fae149a83ec4ff150141ee2d581f4a0f306a40fb50778322279283ac0f304fd41ce094812f004d41c6115827ea0df1424241506da0c2149a835c1a90b5a07da834c1250f56419e3fd87468fe7203c3f950578cc61a3a264d05909911d1682b8744a0cb20643d350638b5a07d23bac81f0ee9418640e87d8a0bf1eb43ea8762a0bb0d3c821505b899a41663d3905790321f1a82ac7a710321fb25ddc35d06ce2eea414c67706921bca410c5e10c25191e41486468f031e0440a8820a0a708ac13d50518b3a1742827c22b0c1e41360de8254a09715bc34885470ba1176e29d86ba8bb3176429d85daa093168c35d4829905220ac3fe480182660ebc24547298e522002823d017103541160d581ad0679410e1158258a0830ffc27b503f864609ea3a0d03106f91cae3958740a07b06e41a882528eff207c3bf503b87320e6c27b5021a042192281cc289206940de1a28a80a06b08ac1a8833ca0670c1433b837d0de240c640e8798a05f15ec1dd502d902e1d9a815c38306211f8e41a87a186fa1cb639687a08e331c643f18538a05320c43bdc8030ef51de64158778a04f044c013502588b21212811c6470dea40863ff881d903e207280fc16f06b60e040c0901d8f2e406e4158750a03320cc3acc7df0eb1405e4158828a02b0d4412a438587020e0e414882b0f2d0c461c283110705404e0b7851306b605fa808c5eb066e13da807c401086d) (ReplayFast.packedGroup 6 0x46262af85baa26716941e85129a1ce448e8a19148a23f103485a50f38dd2198c37350778aee0ee2808c4e509da10e279dc403004d20ae77882031dbd207e2d381f2902f0f941ed8f009003136c40048158a3a186a407c5ad07a1200e2cf83d09003137c21c47e9a076463a3f3c5ab21e51f7e2c591228fbb0f8c89447c780d61f1a3eac34b223d1f4e37690108b2b0b342ca453380ce14ca3e8c39522651f3e0cf8f3a8f9b066483b47c18a1220020bdc16f02f506060b78180836b067c0da43a3871a0e8a1d2c38d07490eae1c683aa830705bc0c1417f82de05fa0bec16f02f9077e0d081de878f0e3c1e341db8342076a0ecc1a103b10f261c783c88f7f0fac8d347a38db246223adc7a30eb51d0e3d187428f231f7c3c847bd8fbe1f723cac7df0f811c8e3ca87228e771e5439d47398f2a1ce2393c7d50e4d1ede3ea87b68e9f1f543a7476f90061dba39fc8030e7d166640a85988f1f207c3c74717903e1c5a3ddc82b0f751e0e41587828ee3203c3b8400b902e002a2ccc7e90b3114e63f3853889b31f4c26c47bb8f9a13623c8c7d109b11e3e3e784d887f31efc1fc47718f760fe2393c7bd07f10c763c8831c8e2f1e3c18e42298ee208a201fc727007d002e38b800a8e471c8c00551ad8a9a184a8a4c06b22910bce1cb82f2a2ab0f848aa5113834e444a84fc6eb213d00d62b28034a1cf01ac87340d182e20342858c20921611c761ca871ca13b0e5484e509b8b42426a138c07704e1047e0b9811e8cdf1bac3374237835608da0f9c1a903e507c60d481f083a3069c0e841cf834e073a0e5c1a7039507360d381cc83df06a40f743b7872a0eda1dec395077917ae37685ea87a30e5c1e84295835a0a52232c39b08c907260d381c8831705c40c543b9872a0ee21dac395076941ee03d907aa2f316a48bc506b80fe41aa846c395211946ae198832b05d944e6013854903e50f062c4838f22720f0286ac459094d2d165b986e716e21c145a25055828a009a12ec3eb20a907762c581a121aa077212bc257064609728d4c4df0879448631986568ed3019c0d091650ed24482898c3eb2261469e01d9130a2bf15dc8af503986e240e28b6c20322d946961fd8424a347168c35c51a18bc2403a8cfc5e10aad415601d90af20aa44c23b3c2030ecd435686a85bca0f706a4174907aa33b1c6c3d9519b89da12c28ccc51f0955465e291919587f610da898c38d0abe44c28c9c1770339460e1c79182a3231004308518fa16613dc08d8464a223007c09a4117822e13da23ec47d22210ea61c683a8a31b06840ee516d8342162c8b6518b81f2022a0fbc07b03520ba40fb51898aea415a8c3c02d011946160758026a307124c1e35181815213da8bfc589227545f62f184f6a2f71784308515b8942456a218c43109ed45e61cb807d094a0f4240cc5df0fcb18a429c87f710321f923fdc0670ff51b2628484848d5305541784595840201742ca86c90d51428e28890a2887f0fec27b443b8876139c21f51758ace11cc33f47f9901e1fe23c6c82b0f1a0c728aec5cd0aad2e2e2cf915c824b0444237803b0249204e28e852c9023198c35c47c789261f1a3e5c52f07891f1e1c782010b2e45d416591488a630e3429847a780ce16543fd476d83522e2a354c0910cc21aa4409876c89171acc1784487890e1374245453188de00ec26687c70f9620643ea87a710220ea429886a8a2d301ac8b451778d6612b21ddc395077545d68a183c6a2e713b427384a6a2e3168410a91508e93205c3a4516f809204d2299c5330a5e45b616581dca2d713b4253515f872a457a8b4d147228602428b3c3fb087902460d0809089a31e9c23788190f8e1342300c5df0c0145960888140a2c715242a58026a287450c3db5161872e15b48afc04d083a0ee220bc41b082e13da8aec5710ba1456e24d84f6a2b3147c27b5157809203228aac05f228d0b9e17182e70679204e3ca88128f5b20643f2853883eb06a40fa47218e421eb28a9c59f22a315c42eb4005800a0502875c1a100ba02462ca90ea811f023c0008090a29f0e3401883a8a29b44dc308514b84660cf286bd0d70f4d45260d0859703b9451e1c7859309220f1a892c05102d91d9e16586d3054a1d9c8925145a0ca1eca8a1c7d50ed545062d19049227f153431c5139a27216f289ec5bd22770f1489cd0bd0fd544de2a6868ea1970e342b3846d07511ee639c87950f720f121e1c38f078512be1cb90ca895b12b427284aea26b116425551338cc615ec2ab513188de0ea2817c395205d44be018808ca25b0124878512b85ae44923a6c74d0f6944a688b805f0fde023439bc7d50e6d0bce2d4807307a10bc6178832905e542c60cf90b0a24f1a3c1468616a24b0684890512383420b3410181dd21aa16fa890c58b00ce07723fdc1a102220b2c0ee81410ed31da43a6c7fb0e990b0e0df8133057f0b0c19082bea0c705bc28883690dfa40640bf4b8b80fe418a5c1c14f0a4212aa34bc69717ca0d2c5c14697868a0d041a18b8a8d27069c02581c88c370fec21c46178d2e14fc349453d8c3614f430b511f8a0602cc85485fd048a4476411877790061dda88dc6770cf2311288cc43f086e02b407a51178b1216f288ac22704d9444e2bf81d0a22311dc27b510f814a031a886c6630d214426331857b0d2142b615190aca20f)) (q (ReplayFast.packedGroup 6 0xb641bf879b8f0a1e6a98dc6ed0bce13da98cc1ab035209e298bc2b7260d4c56118827ea6270e541cc841ea4b30d8c92c47438e861f82988c4ed09ce12aa8cdc51f23361102831c699026e418a987c3fb084d4c361f483e71c393f5e7e88e0b07ea3f5a985c1e104f94c2629d85450c32195a963c09d258d4a56191831f03c64a52983c57d03a14c160f182188503147c1e6844084fb0a04195827ca607147c980c14909554bfe07292fd8c6609fa97dc1e105e14be697c8bf105fe2f5a97cc30505ee306a97bc6171f214bd68d5827aa5e70df4978c3830df94bbe7ab92571dd14bb63bc8266a5d716ac0f852e989fe20a2973c2270fa94b96230811ea5c701dc0f752e18eda10ea96fc62325b54b760aa82eea5b70da428c86fea5b3049c0968026a5af100c05752d58af2073289fc547227d4b4e28186f4a48b089c92250fb8d3a0a1c87d86fc8ea3034c3a852d18f1a1dcc12152cf9df23e340e5c57903951df63ac877ca4b3144492c50a98a0642a2966c1d10afa1b92965c1e3004d4b2631980e508794b1e2e78222a58b100c06e80aea587074c34c82f0a58307ac88352bf8c1618142ab52918a2a4a4295ec35d0df94aee18190c4a5730d2433e86f2a56702fc95952b786060df295ac6230dfd4ace05c8026a56306e410c52af85120af2956c4e708494aae2bb83baa5531d0437952a78d3204dc17852a58a32496a951c37d0f2b40c437a44138f2a104a16ec2dd21ef43dc37e52a18262121294fc1d305b51e061a487810de51d563c28754a53b15ec1dc529b8b4e07c294cc45d023d4a5e0fe8f1ea52b037c13c5293903a1bca948c69b0df94a3e12c928d84a64a2e2bc81cea51317b437a528783720aea942c45909514a0e0ea86fd250343dc16d527f9052290a93ec3cb0aad49ee0ea82daa4f301dc01352778c46191a93ac3cd02a612b2811c44d204549ce92d8675105a207486052718c1a030c12c46478c8e1bfa567c36706d22b3a937c3690dfa49b680c81808f031e04155526b86620952934c4590901499e1958254a4cb140433a86f2a4c7411c37952618f2220ca92fc36d04fd497635386fca4b70d8c92cc69d0df91e563ca8824a4af15f40e5525584a6494e1178610a4a31214240805120ed493e2ba8691249b15343084ead809e07226f2c1370d320bba6e9c1e104f137462b981ca80b7016c6e9806b00d237426e9c05b1bca019c6e9405b80b6017402f8eaca1a301741f08597011a43441e3505b88de00ec82d83a8a49715cc02281cca49315c42ea51f5a44e0a8c04350d78ade435a8e7c03d244e417c865502780ea409a08ac115052944c603b91f48013002404650d78b36193c36f85d2805b00b48c390d7226111ce23991ce856b003c05582b5039d460e03b9182a48f162c36b90aea48b1e343b98244a4870fec1dc5241809a106c1dc523f8096073291ec797070148b62bf922ca477084c0e75239867a48de3338294a46b013c2be82b7039d48ce02683b6a46315fc02983bca45f00ac86942378bd208da8c5c02b00b2462a004c009011d48b602983baa3ff15ac1d390b9080e08e406541b383661d728dcc051237110c610991fe885b10b421852278546489a915c56f0dbe1742914c56b074d489e2b481b4a36715ac8d952258b1e00ac07f90d2a44704c415e522187fa17aa90fc59f0ba9487614482ee810f021c18650dd8b22017407e8265011643740ed521b80f647fa90cc5ad03e5451620383c5228a0e9a90bc03b054206d28c6c0670596463290ac57d039d423e01e83d7036a423c88b521385120dc4177521189b612aa907c351208548360618422a417052408f52098ae60732903c45922b1481628491a4a40700f42b5920305421ebc39281b4a40711bc1d45201810e0c3a8e0c59b238147fe2d0857323fb07d40f981cf207207328cec57f039d1ed619582588e3f15fc0e6438f8e3e1ed2019c111014600cc1c7919d0a6147ee02281c893a7147c8b3442980e6027a211c42309be10a222bc4930b260b3c22b43a580760e924e6c9cd13a612cc4e451f98c1a195a8fbd08307f6136c21b51f584ee47762d39078a30709dc40f4ea989263aa285fc37305dd1f2e231866b023d1f168ee90be8a6301a48c144578d9e14c201bc037081a115a3e1c78f0fb1115e22b87c50f86419485e87caa3e70a2415c51f18b5607ca8f7c82d0dfd47b61198556a3d71394276843ca3d313ac27a8438a27b16242af913ca3cf151430851e58a46062a783c5e9014e08da753cf071d4d478e36e8ef8a3c3102c85a43a588de0e928efc3fb083d477684387b4899f451c24884cea3b7200440951d98ab6190c2dc44cf8f6a421c267516d80ce45b2268c4d10f7d475e2828482a3ab04e438d51a38cc61b648d15059a0b20e8a8e9c55f0dae07728e8c12b023d1b4e2ae86d30b79447e01b911ea39f159c1d451cd8a460dcc0c551cb808e47262b883b89d53124475451c7887a47161fd91c3815203228e0c64f0ba146fe10a8071013d20462ce86db102146f6147811e905720ac7744f078926125478345c187720edc2bd84848b7f170429785bea37715dc8d251b988fe40ba3efc6cd0fbd46de0398802a36b05ac2424d0d87fe02ba685cd0b1a1a13da8d9c40d074d1f2e3e583a6a36315b432585d4a35f03ec71451a78f2e0dfa8c7d01b02fd) (q (ReplayFast.packedGroup 6 0x1ccc39b90650ebe1fbc3dc8d67019e263c2dd863b0a79359e203841d1a8a42d469e47b9997e353411c82510f9e3412392c1750f7106ce02f8d4d02ea03dc0d980290062032420e8d3c836703dc65f8d4d02ea06cc06480c7080e10746a2823904a234f485a8d050f5e1c943e741b381ee162465f804b1a0a06cc0268d3d131e16248a241b3819a08e40d987ce996708e406747b9805200c40178d3d1a0a107412880ce8abb15746a0839d00ae363c65f8d4907c61624917858907c61ee49b08cb29ab3178432686389aab35241f78d3c83b716440ed826519751576196839d00f20cdc03f827900fa006c65f8d4d1a2e32ec6a48caf19c635142c5802b07ea43748c58d510e661cc439b85e10b4a419481687ef223e44ac69e8d590fa235542ae85bb0c7618e2666d06d0de932fe0198d4c95c735241068d38806700cc0fc84f509d62b8c4cf839d19264d7c68b82011a71267e025899e95c700cc649933b1a091c863909174933f15e412881cc806705a40b5936f03f24dc40198c5b237e027c03680731a2e338c27584f109520ccc19682eb066e0b2c13c8d411976124c571899e806700cc8df8071021a0e72019cd1b0066316e0868093073900ce67380670342333427584f1013e01b40398cbf0952359c249859718b6457c6b58cb307b600ca62dcccd09c613c42418d6308de0f5462d536fa6de4dc6006804107394dbe6a481f926de345c1018d38a6df01c41ce810d013d4d460b9817526a14db60b981750a9e1544013535789ea13ac0369356a6d713044f9438f8d9e0e3a9b4c337064a05d406480cd009609529b3c17302ea06a403f8026a6cb09549b1c4f509c605d406680c7009a107a9afc07726bd4d86106808ea6bf01fc21c535d8a320602998c04f26614d6e09f86a719f1486603f9218a6b31ddc3ce535780e610e29aac3dd24494d4e2b685d48f8f0f843e34d8f873a0cdc275832d09e232bc6c78cbb01f2324c037807100e6338c13c8d410952124c571cd1719c60cb419981711a720bac1658ae301ae2ed26c7c4eb09e201b403c80751926350467184a907c2124c53c4d819b020fac6c74d819af20f7c6c04d8f87aa363a9a8c5410a86009a9a7c39708714d361cb8436a69705549a4c6b305dd4d1e0b98175072a011c0135345866e0cb40ba817101ea10cc13d534381ca043a9a0c52d07160672937c51924dd4cde8bc816ca62f05540b6521789ea13ac220519f809e4c5a857c4f509d610da004c02b0011185602f83c68acf178486f439d873a32bc2b38d491a721b5c90b8c93005608341fb80090e661cdc832875f0fde18541ca83971a7a35042c490ae8c2b1b5c30a8d3d0abe432c92390af21a2355468b85830b0a35642ba86630352467c6a8461582e605d473086151a0a009c2b081a90b7a162c68b52178ace352499b81a70352345c10d9216a66f159c6a48d3922c64cdc36b817302ea009c1ca83971a7a35042af816b02d23324671849320b54cde0238045008634f46828cc90412480a90bc1a710be07fc682516387e23512868c5870d9616f24c7c55f0ac234f40298d04910b070c129461580a6014468290b11991159e27a817309c605d42b38615004e0e546a28421195e0e5469e840d1109248602f82070119236e100808c8c2b0e740d38325066e094c2a8856d11b6184a2eec17302ea458a2b3d0d11a7a263c64983ed0c2a07e40148013002a0e742b68caf1a8a42ec20692170ace192c8bd45679a7a0e342b684e3066613c46a888db0ba6357c36f86dd1aaa12043378d590ace11b486586610aae163449087a50bba1c6290bc4f509d6166c2cf8436931f43444c751b38a8a18624c7cd3d0086332465784e309e211bc2418d45217610345414615a1a234f4014839d0ada0cdc192898f0c9617848d98c93008a010c1298d05199218542b5846f080e0eac3d78725242e34e28d9c98f073a15b42f0864b21a2020c69e8caf09c613c46a290bb081a46cc30a8cc900aa120c0dd846f16b1263e8688d3d005232bc4c78c9307da351420691b319924cdc1d251b387da00a40278d0523664cde3d787390011263e8688d3d0086332423784f109c6120c0228caf1a8a42ec2068b591a0a332419b8325065a0ccc0ba81710132085413d8d39057203d41508cbb01f6263a868c39d195e014c0238d0519264cec0238c9300524cdc2d0859f0b3a345c6a08d590922434299bc0471926014c68280291a8a03fc1f9808f0e661d7c6af8651245635549138d3891b719446af439d91b63534657839d1a7a011c6499337267f0fcc6a25337808e324c0298d0500524cdc99dc2071a714cde99b8034873b32bc6a688db09ea138c278839d0822109c99d823f1a0a013c6648483267b11bc541533b89c613d41ce8427195e35342088325066e096450d5339836e0e9a99bc7630e6e002299ac5a103e54cce1cb844091b70c9419b825909ea138c6a68caf26661094682823f11b6103c6a25333995e353427a817309c605d40d38e61004e109c69e841111094cc60b98175039a069c2a0802691bb0d6c1bf48db82e605d446d88dd004d451e0f38220871f12441c79146a65f0784110532d826205b2995c4bf098226d2994c5cf02da013c11153278c0618242ab532587360e5c25453238aee15d4240532189fe4a8a98fc5210d66057c255531d86ae) (ReplayFast.packedGroup 6 0x70411151ffa29a19528eac289029a0bba8e9c61d04d147362ab86b103da0bb28e2c33104b51ac635686b10aad46ee0598244a31718ac3178556a17f0a2485f51898372088a8bac51f0879458e1a881c522c308ac12a514d8c5a18c42ab42b582ea0ad21e9c36724ed00de1e9803699f30db467c408d87ae02328a2c3452641236e02e88da92430f84490513d8a2249ca847c56b211d44ee109921a89a30fac26847b387d61eca896c3d7227944ae1b392b49a5f0fec697483d9b3e20f2889c461260543a61019246a1cb0d4494350dd80924712114c1a304511dc61c8877087f30e441fc472787221c9a6acc5191ab135461b18d50a17314748b350b58a3a346a857c507234942b601e9228a0bf140495c503f8b3e4922239c03b08e540ce2b9923a9ba70d148194da38d9643926a0c5231a8110662bc84189b3f0e5c9b3471f80a61c7a6c5c2172495203e03f880e9b03014c8894d7d86d2406c80b85191ab205fc34c8137095535e627e84490a4d35ae846915f04a5359e413872d0f9135661b486fc9aab07848834d518a2a49726a6c6ad0d624c9a6a4c34306f5351628c901b202e05fc16786fc9a830dd4079818a9a7b1a2c2424d2fa3761082691cd230aae1bac14690349a4f0a2c6624d2383ca18c48294d1f82be473268dc5070a590b4e80b86ff0df6135c169878c9a030bf41884cf9a07e0e2a678c5130a4e428c3eb861d203643f4069818099df428437e4ceb86e2374a673c4db09ca338e34592a099bf05341b982ea99930cc419081b904a9331613d827f014a49e265fc35124d60aea65dc351037249ac9434cb3868a499262dc4911cad26c61fd88b90849249e03b90fe917322e421e49038e5e060245cc6c100f210da398c6830aad0b1e16382668833012c12881d0882b105420c84f6896f15d42b3408d8062157c2c4808d0fba1ccc3989065217a0ea425b861490a30424896484d858a0b2c1678e5f1cda21262d581f4887f46dc28f8571095e472c2848459087d20f62b883b900fe0eec40187cf8a120fec90347b38406474a02bc17302ea015a392c5752299115e2d68436805b00b422b8c928b27164c6c583e51af1164e1ea83db1af9115e62d84eb09e2115c1ce8d8f00e601bc25485931a9235046719163092626c22c9c457073a01cc6a687cf00e61c9222bd3711a9a457c22b85dd00e601b42c98d810b36485a2c9c9031a99115e6a6937122be32cc22b9357013e164c1cb93670435164e6a68cb31b021eca2c7c56b1099115e9b890ef1a9a05d406386070b1e32ec22b87cf215d115e6a693710b1e43bc0ba80c70c0e183c2e88cbb237e05cc22b80270b261b740b8817309e213ac253832d06660bb40b18d4d0b1e32fc45c883d08a6351241ec171107a21449ad8848917305c445c892726b6241265fcd4d22be240e65987b28b270c94275832d09c605c49a04457864a13ac19684e302e24d046a68175018e43bc307858f0ba21b148af8cb3197e05cc19284eb065a138c19984f102e21b7c36e84810576129c176813502c647a4360825f0b26240c22b8cef19d6337c67c8ce707aa45a222bccc508ad240e47e884708a6240a662c2cb05ae35ca22bcd231a3e346c6978cc507b6115a65dd371237e13d419b84eb065a01cc9a282790c7210f265cc169095532ce0ba8251018d213601e884c8f67341469e803d0f65164e6938eef1b4635ac6788d8b1b3e164c8564caf807a15ac85c472589ea13ac03684408b1f05d4063855d8c1a03221eec0792689076e00e90e8836713d4275855d0c7100b60168d4d03b6163c6a881b30f9e0e720d9cd4d0e4a06cc0ed8d4107ba13d4275915f1a7a1ecc08484388f6732fc6a681750192031c203823904a234142b5884c8b1f35343928d450366076c6a083dd00be32fc0ba858f244a434c1e28caf01ee03f43d9915f018e32ec832875f1a7a09448ff8d048e4b00ac3928cae909b0e9c82f90b88f9f166c6af84f509d635642aec0f108710f761ee8d4483b74cfc2ae807919760e5c0d9936700fa338c68b805d0342020c65f817103b6363c657808f0056028c399810f079a26c44a7884d23a9076e2ae832d072e06cc9b3833700f209e468b805d005a167c6a68cbf0e4a0234398902d03b635442f087b98c9618e22aec39703664d9c68b805d005a32fc6a6817302ea0e74013872522c2069c69e8d050ad60fb4046873320ca1d7c91490b9080e32ca0d9c00d073a013469e83ed001a0e740248cc9009634140268d3d197e480c69c408b8c220314309402d9a9a1574016915f1aa900b60168d4880af069c0258026805b35142ae81b3216a015c0268049197e34f4664808b19760164016408b821232fc6a684331aa2161432091890fda41943af8d670f72033202bd0b503660e5c2ae8cbf1a9a4d9c3e7913b1972015c86e808a80af05cc0ba805700ba009c0d38d009973157485a87cf227606cc1cb9367010632fc0d7821d2256022c02c8cb8a27735340ba80f7018e1ee482f8d66997332e4045512b9a9a437639990651acd32e60b9817500ae01740138cb9021220fa3e7c1b3072e4d9c85a855d197e05d406790ef047203dc86e87cf0ec61cdc045805d00b2042465c50dd9a9a05d406782511a0942d62ae87251a9906ce0d9855c931f44ec36941b3997e35340ba8d4100be16240d987250116)))) (q (q (ReplayFast.packedGroup 6 0x44c15c5407868a1bca5c0c4d70df92b2656482d3170141d63199074a7c318749f0540582ca35029d7d3af0df5500e144903906e21bb48e654018a3e203a9ffc68b27fb04c415f53fb8b461b0a398d3c10e620afa9fcc1b904ad4fde44c8556a7eb1a240e082bea7e7183412b53f184664dd29b0d36109513b0e06b8ec2a03f145c80f420f841e2a929f7c1bf05714fb60df82bea7d7026c10f53e9a2a6108a9f3c12d05714f966a48a20a7c7183412a53e181a6459a160c2c127bf423424353dd809a120a9edcb1f01ae2aea9ecc6990dc54f5e8898026a7ab058c0b653cba6ce06725d4c169265d2e3e5d48b8e9a4f0ca41988d26a77718cc32d420f841e0d141ae93bb05124f2c1c053d39ab24f4680c817ea7970dc43cb901b202e4e744f785191bcb35646f2817ea78f148c319939ea77f13742768426a777083c07b819d06ba0d141c08797202e29746a8936715314e8e098828b27794e7e0799166a71b06b49b9537186ba4e7a3a8d2db0ea24d729b3c14f1a814a2640e9288a55b10447cb4c6189b64ab2107ca37041e1f243cc881d0f2e405c1ac871118c20d14550862326ce1bec52e933f0d321b8c9e54c61946e0d74107834507021e5c3cc881d202e1c4407b8c61267e4dc49c6819ca6e3439452e937114114e361a2835d07021e5c80b8799103a4cfc9d481ad06520a2c1ae83810f2e405c52e88991aa22a649c580d0a67f19c49bc86f31546134c92d8a5c841f083c99f8a3726cf0d741a283810f2e406c16989ef068a0d741c08797202e0a241b98cdf029a074c17786990dfa14340c580d3277d4cfe51b8c61041d4ae6376822f0679474e1a881c50d120aea630c359068a0e043cb87992036405c40e91d3276631828e9c28906e6337c0a682ef0d3216ac37e850d09a6062c37980ef0ce243940f94ec382de406c3bc93670f19083e1078a3697532ea49528ac8841f4c0c1a283810f2e406c1078d7793de0b4e28c92b8841f083c981834507021e6452e8797267e35dc06985230ef22884543822722ce187416982689aef474c1079303068a0e043cc8a5d0f2e405c6a8933f1aee3b0c093812d1442226444a8a871532089c976852105a618749c591669d87173c1a283810f3220749bc87970eea0afc0d78a21044e4bb416982430c3a17b432b4d77a6060d141c08a5d0f2e1e0c3bc870f15460bfc9e3869d1cea35dc9d781850f1a099c1688ec2a3a7083c981834507021e6452e933f0f2e1de49c680d30a4628845438a09044e459c0ea91d2a71b29749c693a325d94e3658a82fd271a4b8c732472b8e5604129cfc81b104e49ee6a287a0841f083c8344c61a6ba27ba107c20f146d1dbe0a59054841f1f243ce876f0f3220743cb901718c2034c1a8834524f604c45488a5d26ae14046a893790dea2a642f680d119760ca450482bb05fa07540d7820f011229ea93dc7c90f32207463080d306a20d1493d9379057a0ca40688a5d0f921e5c80b8d51153149ee1a287c90f3220749dd939e98c328dc98183450f921e5c3cc9017103a31840988a9114ba4d5c2808d5126f21bd454c85ed029e32ec504927b05fa075434c84ad20d63c5a630c7c90f3a1dbc3cc881d0f2e405c1a8834501ee4eec9cf937927520af415f8329035e4f4452e8d5116de075463053d181a2053c0b693cf80da027a630cc6116de0bf4044820ea7770d440dc93baa73f1c3c9cf53cd8bf2089c12153cb8e2a2a8c17f8f5aa73f4e7c7ad53c982d60afa9e3c7c90f2e1de4136822714414f161a8833d0572070c87653c38d12172437453c1838a1a2415f53bfa5da28829dec14525314e2e077938aa7770ae415f8cc90ce217b437853b986f64ede80e817ea4f71e0c3bc81d505fa49ea9dac1b904354ece51b80d713dd4ec6142878ca75f0c6c13182daa75b0d940c0518581e246129d5c173051640d29d4c1c3025a0afa9d3cf3f1db20b2c7d753a59cca4b8c78b524b81ae0d94925539fa74a4e7c5bc53a586120bf4614527ba4f60c6c13353a383aa2822976c3590f92089c9768796a7431a3c15e539f85fe2cf29cec14d1a814e6e80e8380a7330afc9cbc71f090d4e561ac835b15a54e4e0a7819ca723178412a538f86a20cc41568252a71b2e049c48b8ea71703a4013538983aa0bf478b538786620c8c19b91eca70b0cc419182baa707150c2a08331064608c415e82bb009e049c013533387324cca9c0c16505794dfe9af833106464dea9bec28d0cdd39ae73580f91bed1c863908472a6f70aec15e804f03994de6338868b0de6140454853778dea49269248826a6eb10042f553738516009a9b8c2fd1eb54dbe1a89035208a0a342ab536784ce0b440bd536387f622e2395c72b0f3d4d862768436a6bf09ec9a0827ea6b7138c27a936308494d5e5518cb3152147b682291ed06794d361ad835715c94d16025910ea6070d64981534180ee07d299fc81d2152288299dd0ab0d8240f2990c503150d4c0e1ab8bb6a5a70a3419e52b981ae060295acbd301ae2c228e2d1c505814a1e1cc934c877b01341de527980e207ba93bc5010bf21bd28ddc5fd237549ce1179220a4bb0d5c3a0524b8a2e06023eac34521521f54413831924931cb41c0524786e60cf291dc1b919920ae2917c13f0a2e05fa810c5f7089a4084912522989da107a912c5f725a5486e0988486a42f) (ReplayFast.packedGroup 6 0x40f412a82b90c1a2f468ab801720f205ac2d082228e6302141b5872103a607c497192790b420dac1b793b317a22822390c08506520d44390808506d61cc452e4e578c1a1962710c45f0d561a0c9be4d23a57e2dbe9ba85568e63282404283871e4a075451b47218372508410c420f82d212b20d9c3690a324f4496d4085841e29b4390808503660d441c581a911321cc4710822b06a206e412a85ed005a348a0d9c721010a2dbc0f681eb035206cc8b1889928721bac3768556836706cc710c35119271c2c1c54b6f8e4202140d9818f06a20e2c115870b0c6643f49af80d30b56324c1b4935d0eb220cc5b74c9395762b9458483010d3a3d625b7caa3254a29720d9c0850e4206a40d981eb03da2dbc376854f28712dbe14491d306a22dbc1778165057a1a0c9fb4b6f913251020d9c08506a20e2c382872104561db45b7827f0b4e07d407b822b1c42007431a81db0dd606cc9b74b6f8e4202141a8838b0e0a063c115934119262dba72ac16d056e1b925b7d3410b4216ac2a480d30352461414581272756444c277811f02d22f3c55d8b3d16de1a9c9374c938a8a14ec1a894328e430d44042838b1926414c3908df89c43003400b8351038a0954129860f019137e6319870a9b930da4a0e472186a20e2c6e4828905da1c846644dc994ba27bc1b0941c99930a241754c93810a08aca1d4c5ba1560cf22aec55d04a51e8e0b48218810b0214a1f41efa7164792042c351071602140f781b9031e316c14481e721ca0d4414482b9113205940968131024e0bbc87687a304a9316e0dc8351071641ac62d82230b4241e403b807b03720d4407b93b313de297464990e50572394c36f813115461a3c33184ad153204fc34f8e569927003400b8331051a332481e856d0192181c0ed4c5ba0d603dca11807126764ecc4f78a5d02d212b454c813f18b639520f7c085031e07ba58fcdc91c4203fc73345dd89b6137c22041ef86a20e2c6fc81ef051217741778a090b5607cc03b801d243206a46498b1f1ca6174c72fc64f0875394e1a8945e963f4ecc6e48b1f1cc9324e144835128821b7495c8a0915c72b8c64945dd851237e41a8807b02ca051c0f982b9141215242d081c321da177419e8bcf992a2c0e69d820d1a9507be90c81d303e24a6c97581ef25c6168403d8b03281e2f3a581ce5f1ca62f4406b92b515ca466c1808b031cd31a7c7ac4e53967a4f6c72993a5059e39b272fc70528964ecc5e84df9a4f201c414494469a2f37246dd80fb1be5309e34782ba97a70fec2204bd19b924e9458fc20d1cd102161a8838b010a06e410c821b282606e41a8809502d60ae415f81ad06620a2c66486df0ade40f432885d10a921514a1548b78872186c8c84085946e22dc042484d909a34ea45bc18f01ee0a24175816905da0d441c5815102ca05540a382b9057a468c50488b71a763c5c7aa8265286d22de0e280f7109a2c7c5e88d171cbe4f1406b88b697a308046e482651bf12c7e15a80f4909b34641008c948e430a241a886d9270102164268a37010a2972267d0ab0d820962042c18f06a20e2c14b808514120754a2c8f16810b1b14382944b184e378478b80850112083478f86dd0dbe3c8c79082cf099e19847558f1b02ca40fc74287211e3121360c78351071605a4426806d00e6514c5e38bb7163e2f445e983011e9a0f6c7a74bd1976e1c145e88bcf0b6a12b436e8f511e3e0b2c75a5453a8d251ac7328e531cbe0b2c52e484d946e05a40c783510716514c426546d8d3a49ba426d469109a51ae9ed80d7256a2b940ea83011e2d21367328e5328d621343678c28a8d73994729884d24de2b92a34c7052896309c9d98e5ea8a703dc0c79452a8cf147c21b54658572518e1988252a82706e41a880430082504aa05d40b1bd5518628f9360a8bf07142b782baa8830a24a20545d8b5601dc0f9545b8c3a10eaa2cc3011545515e2ce86baa8ab01b4a29c09f001e03d2a28c7cf02c5309e0ea8c26979f2edc5e78ad3289f145c1b48d51027e4f42613cc2715ca51361b2941ea8972c7c5bb8b3d15760d7ca0f5449855a0cf2a23c1f30b5605a417754458ce21b92a21cf2d1bd6081c7735441a3a61ac2a1fc20f14d950f60208252a87703cc13c543981ee40e49d58175005a363c01385ed018a4da2a1bcd39286e39929e2c351067a4f1409690eca86f0cf4a1ac075215550ce0e182550116094aa0ec22b04f2414c069861d283a4d72a18d26f25fb034c97e542fa6be168413d542d84fe09e42d3942980e207d2a10c16b05711cc61b6822b207a06e4a108731285150860dc8351045609542f6802d0436414c2e685c70bc25084375936e8e6308ac81e804103720d4412a81e502d60ae439885e11a4d1d563aa82dea857009c05e86109a47458c3028d22a853088c36f90e5057e0a34145804928423312a13c6eb0aad5096111821b284701c487f5421837217342e386df0aae178465f51dd80e24772107c379041d507e31182d3283b406496d541b88da3e8aa0cc5152255505e1159074a2c7182c8b1507586ea41d2a0ac6b302be0bbaa09d03d06620ae217ac1d30d3204dc17a540da5365032a08d0110951503e975906b03de01ec256540da0d64b8c21d540b9bbe07fc70e54098c3a459aa01c28923a640e4375940285b3099c18d82d89017202c33f41138516)) (q (ReplayFast.packedGroup 6 0x489482f8a870f9e2a42917c361245d52b629d8690a90f0dd4a4354ab8b3a1b0a8cec053233952a60428a4aa94f15bc34854a5844a1e32a51d4a317b60c0c60754a385f20bf45f054a18d0e155a90ac25904aa012c90a549f8042004c064549d89ce1082a4dc04b00920ae2642c69d0d4e3212a23d4470f2d4ad61a182429ccb38cc95a8e64848b0d0c1225499857a013c15d54978046005406353e7837e4f9aa4ac51906d205faa49c36d071535161b48d44a92305aca47535d86d24d72213c509084e13b4244548fa582011415c548d86961e5ca1d8a6ca52f4a5c141548b8c66459aa44c2031bd50dee1ab837aa90b08f437854838ae615bc15f54118a3e5042a40c61d01a609f2a3cd2e104f950fe2ba8612a8471f8c37f53ef84624b5a9c1c1ab035209ea9bcd1852909447688e86f0a6633d4c774823f1c6549b696d83690a3249b2965c20b1bd94b0615c87e9039947368c2827925ae4b2a8a5c1e504f90216042943e97a31a9c3804085831e0212496c2890d121a0c8e642c78dda452a042caa5058e4de44968633010924b6163836d069a324a042d379125a0a24a1182c706da0d34042948303f22f4415e82bb26f605940b5857325822f3c998938306792f461a58289058e19c45518895113227bc5e88de503da206c85492650de22a1c54885ed0d1a1a142ab823324414de6496828928460b1c1b6834d0716021438289ef26f20af415d812d02ca05ac9608d55220e0bbca2c937b266248249c182e7179e353c2fc8b76a6f30d2c14493791bca206a496c18f12594a9631a86370aad39ae19a87ce9c7351f4887492d925a0b1c1b6834d07161c2c49689ef284638e45524b8fa02e1cc41b0816f2036405c9ae8b6701a62e3c3c64e3994ba0d8471c8e6b0c3a2a8428c85f927dd39ae163836d069a4a948dd834b112a226455085f91cd609fc13e93150662078c0138127057938e6163836d010a29749528361069603dca3c8aa10a3217e47358e390c3a4fbe323845314f539ae44c889506c2034c9ae926f0ea61a64353881d1532489437a9113150e14048c287c1152138e61b6834d04fe0cc415e945902d639ac71c52a586c20d2c0b782c726f2206c413901b202e4d7496d8b6701a618743c98b8f844a09fa496caa5058e508c5c78633069a0b1c1b6838b0e0a4a9433881f9125a034ca4052a586960b1c04280f72902034c5518a5d13de4a94416881d0c6642a437986f104fe2a1c27c85ed27de46925c7c34d058e0db41c58705171e18cc16380851546282452e947b28fe0c040698f5904fa16ac35d853f26fd51e6a3e9478971f51eca408a0901a62a8c52e83011eb2440c3318b8f04f9055e0ae8157004d521e0798d411a5201ec13c548584fa4c540f58026a9070b1c1b6818f058e28244f781e117a12d9e1b185191ab20b540bf492d869a0db498c827f04fa4c5419882bd025a049c0988b67125a4b2c5bd4b6796ce078c44c802696cf2d9c33a8b78a90351eca3fd26f13dd4b4e37592d2a8fb012402582bea7df0cc411880c700924fbaa3dcaa30d3a2972694cd2904fd51e688780c7002e08c498a8d2984f2169c0fa4d178a1234a211bc0ab046d2c7e68b8b1f01f203f471b54778cc6176c347547588c213daa39c38328e30d0c1c0546f8a3e2f4aa36c1d305d551ae0d381ad057549f621e843b080249f2a0ac373282948fe3f4923f0571379628c83692036405c6f247e9857215f415e4187830e1fa2a34c28906e60bb2923c289248d517e18e82d2a7b70fec9ed431d8eb20c72a2cc2bb0af24deaa29c21b044601c483c544b81ae49baa23d0171ab10b1e163943ea7db074c176533fa67e1bd2564cac9146d46ee09693ec858f28dc1b3834d154a0214510834b044e0b1c0c789ef02de0b4c3a987750e2e46ec1428a8705760af40d781310482090c05885ed288348b4211543b86ba0e029d7c35f202e1e0c9d7878ca873089c1205437809a443a564c18f15910b1e163943ea8671b04006910e84db0d9c311826ca827142420f533f89a61bfa80cc6890d06462a78dc52322cd3b0e2d486ba971f16ac35d42c7831e0b1c7424ac99e3627ba163ca3727660b1c1b59423044e0d9c4f78bd105a6074ca0942c7946e0d34042836714ba4ecc163838b0e0a2b245c789ef0696089c76182d310361d64419933e971f2c2ca368c8a95932b2480c8b8e858f4ecc52e9423154a27bc1c3816f058e3d6a6bbc5cf0cb90b1e1138367069635dc3a987570e2e1dec1635423810a2882a10c6990dcd507e0b282b8a83b082478f54138efa099a9fbc5750ade194a9edc57b083d4f4e26d8482a7a313bc2708482a78b1c141c553a58d82003487852978eda11028cdd19b1de24a5c6fa519ba33608141058edea7030f2c691533b80da01c413c415182a24b02975c331055e095295ac0f91bd9499e933838aa4f337f479281fd1df1466e6ec81ff1bc146461a881c3287943962d386389eab4ae431c4f1b86ca507c5504e6d8b42174a5e8c51906d20a241768cc90e431a6409b93d2810b0214390836d06ea41a2424c4ad00e22122398c61d25b51c86a1f808506d60cac194835101ee1c847368731037240f4872825517a20ae2742caa1146e51344f74bd18aea06e45e8860702d6088c2d090790ba21a0c0ed4e6d810a0dac390832b06520d4407b87310372) (q (ReplayFast.packedGroup 6 0x3012811c71101a21b0c3734c0584560dd413c90710c3a03dc2918d41026e03444078a5d239a301430d80c8980b08ac13c81d3010a031498e8c09180a408c5fb531d850e4c728e6c0a908713e160f08cde9853050c137941704de050c5e891cd0e2608ac7c28253034e4e740de8375113230a27c2c14304de08ac83a8bd1239a1c3c0a1837502e209bc115942111323e148b080f320e209e42f081e31a8205a40a282230ada022ca154f8584de050c5e891cd0e1e05c41ba9421273a226411581bd185351ec838827903ca084ca138375254a19ac0688c29190b32147c94c299f0a30a2a13c37502e20b1ca13833ca63b29b452e834105ee4c729ebc2950cd61b928e6c89927ae09bc0a1822b04a606ec0de81a720860dd40b8947b20e209e42b393b3239951ee0798142a7af09bc0a18bd1282e050c1ba81710e22508444c93d6a843358482253d78e22050c1ba826f04564f5c079907104f2350431a81692842458411185cd0c2150860de821321e64a929ebc14304de08ac06280bd20a94ece3758293067941561ba8d4101e609e40f19054a503007c00880c897a3050c137808506da063c5e88a4b13de2a8c96183691b922974a3d81d3050e0bec9408d58991b406c80b875097a30d3ca49836d010a4f1444c8895149627bc5528aa125860d2452e8b8f289e206c54c905f244a2a445438bd1209e43f495286eb0d561a04a578333213d2f4622c850901e203ac839902520de1b641d793d68287050c50449b18682534a380c51517a1050e0a18701146e52a41b380f7154a2a8c4f793b328fe0d2433b82d30d361d4c3ac8a99103a20cc41486f125b613e499085ed0c3a147c4d84701810a292c0a1826f146e03dc0ce8367154a27bc28c82d3289a1d4c3ac8aa1103a20cc2e787050e02187432a860d26423232380c51928421c020a1c1431411535614394d48287050c0c7870f031e050c0428a4b14da2a8c1828f5a828728dc0a194df010a292c5528a5d06921f2414382f70f2e1e6480b881d1aa2417c54c8a9108b22e0c69b8699275d538e17b8c2aa9c30d2491254df831e29b29dec39f1ebd09ae0a691e48287063c0a18a3704d61c427c7c1bb0136088a135caa5029a173c3a68373010a22645258a6d0f92479407480ef0f32207482f8a9120e605b404d81ef051e4ef20a1c26f0286173c3a6865d113209aa3a6c1a70352086a1e1c1bd0d2909ae302860b0d621b9a0a1c373058a053451b81771d722a843118f8f23ca034c2198f711efa01a4229912904d61dec418941907861d340a154dd8376031412b54db80820322a6cc53b0c71535e14782eea9ab1a749d754d386ba5346182837e844b1a74112548d85ee0bfc6035431860a30a29f2d10f030a4c1e024929f808205b287dc21b260e0882112c36305f60a1c0b785191ab249bc87d882f01a608943c2929f04f14f668818484a6af198c35d530b901e200297ec36b07154bb62cf85569d0b405c895426f954a09bc50489ef1d0a4bb497e8a2114da52343ea901b150e18cc1fd935d01a64c2c8ba8a5d289e2a6297ec9ef14da0d6c5108a3705a6406ca4652ed94424bb41b689ef25864bf42e7870507161b9c191869928614bf652e89ef06d214640428a4b069205bc551947b21f651fc11292fc991b0d2464652ed93de28dc1b2822727660214525834902de0b4c3a987570e2e1dec142828704ce29740e9836b05da1a64a3f4e8584de282407b819d154227bc74292c314ba28842fc808514960d241b6802d171e52bc40d84ef09c21bb46a7905f0c2650fc2bb848115214b0e1b881e125861d644198d5925b61a6430e92f4a5870da428c935d02fe034c09b8ba9975233aa646c5cf0e0a1b9c37486990ce21c0437b861d0bda19525d4c3311aa909ce5d48d5484df2a940c78a09010a09cc5258a6d04de2a8c18283110f2e1e6480b881d26ae20a42698a6d06ba496c95e929114ba1a6454c852102be44d2137ca6d144202145258c8d05ee29740a68a6d010a292c1a487d5291a50ec54390170ef21e6440e905f152209bc9ce8a3684df0d741b9822704de479454c80d30a2a099c96192bc991b173c5108a6d010a292c1a481710faa0c441ae93e5150e1e6440e905f15224bb452e82871aa22a6464693c7146d323e34c8b82991b089c38b87cf191a323c1f88a7aa5db02145258a2114da0c443cc881d20be2a441ae93e50b9e4bb451b81e11eb6086c11094d11b0205ac36c8486a5db021452583110f32207482f8a910faa2a1c1ae852304de2a6428a92bd0dfe1a6430e916701a64bb40e9818505e142de1478d5484e7063ca548a2114da2a842fc827315460c1433b8311206242da139c18f15422884a5483490e2229b42fc943b291a1e6480b881d0dea1bc4269867127b24af211bc273046d4c1e0229306a9a307848d592fb030a33aa87cc3630d4e43e46a847938f26209c37854c18af25302a67c1eb04f153361708278a9970954a64c04b298f15cc0e754c58d02427aa61c16b023d530602281ce9cd7406c80b8de506621d42137c1711cd509ae137831904d550563598155091648642564e6b9cd65052a5fc6710dc552f60aa94bb8a3e44d2a5cc3ad0b0152de2b88486a96b15bc34a54b38a4644d2a58c6870dd14f9641a90170e5a52349f28b968ea30da43a854af86922e3ca27881b1532) (ReplayFast.packedGroup 6 0x566aaced08d076a1c742bd82beab3701dc0f992e30a760a24347937aab330a2466482ef0426415c15d55979562195aacad52f221d564e7a78df304023c72ac8c5c520f144de2ba91370c31032ea9780caa27b26fc2eb937b0a8e1a3a4dfc56f0ae60aea4dac9bf136925ae4b4896312b644f44b5558f8ca2107c87bc5710775311627f84fb1889312634e86a718910b7e87b82deab1b0d0c51251c5aa8e5522583c35d2a4d2bfe02991c494b71a7452d4afb95fe12ec2608afa95ff2bfc2598b06a5d70d44975558b80ee133aac4d287271954ae26d952aab03252c4a48941127e24ccac08938ab0b0044ac2553f872e06740799549243254fcaa35583839a560aac3c5250e1d561602991f302c5560e9609127057d56062fe913caaff07dc253557d87f61424a098425075e443aabdd557033955e60d381a9043955de32885c50b964fc4a9e5553834e554aabac1bf044555ce289872f02f926fe22189be80ab06fc02a55718ca2172c9ba953caadf0ee40098556aadb030401351d185164742ab5c4ff141d55a62a185510c31482e145920aa36714ec8d9556786b60e02ab2c25704aa43d4198949a856f423415b55638d1a0aeaab0c4ff09fa2a3284fc685213d557e27f84fd1381557638f82b789060adc240555b801e003407a5559889630c2aabc1312a914fa69f48656aaab13fc27d8a96a55b4ab47d45553835208628b5d16b086d4dce2a185790aea55440138127057d2ace1a8824903864dca558c57707690ef62bb83bc86030c045598abf05fe2ac2aa8c12d00a941b6289906ca7f30d449fc81b922c24e92aa7c343068a289aaa6c073008a027aaa5c045279d55260c2816caa8f04b4aa3496188a2110c4b05547824e4e2a8e2c351009a01448e25545838a15bc65f55438ca2172caa0c3bb084554fe8cd885e9e3f54fc78b8f1f041a3782a9fd53f1bea080c6f6553f840a08047a8553d8aae4e0ca82553b824e04b48c25537851654daa9cc49b085954de093811eaa6b01d403b8cc895f313fc27e8af891bf0d0c1a288deaa6713fca034c3f89fe13f461f4c5988a23162a98d04526e74dcc19e49cd8f7a149a4d7d32b139213144d749c38a4a273425d84c1138554bea4d947d224e15d42b78656aa5b151c29d868e984f069c0d68c26aa57137c21b55298ce2549e1a29249280d548e03a806d02d9309e2aa8543184d32ce65983450e812bbe40e90a895cf144c1ad890295bf548c62184bf186d2ace18482fd15cd0c065598aef06022b7aa92c5910ff52f16228844b1789548e26284c1186554862258b4aaa3f13fc27e84fb18e52bc6289850f15e22bec2618b06aa3b13b4220551b857a198c9d0c7e9274125ee1a1834512f51cae39583108ea3405c80d822b06e21d42a50c019001a04d2340c68129413fde1fd80c31fed546621e84f708b64a923f1c35d0fc64a42134c22704d1545e03d84a88d271c7c0e58693084554560d88ef8aa270654a88c1431289543e0f080e504f139ee82386f49ba70d6c6e94c818ada20825fdcbfb190230225fdc67717f539d673a86d51cf5541683a95050aad54360f091ab19d5542e2bc81d0a94701ec83c4b4785963ae259ecd8103a215e420f4b31a9462cf459882f7168d538ea718c08aa1301048785507803e006407a550583b6008c07a55038af61a52a80c295067953fe0d88ee8a9fb174410d54fb85460a8474754f9837e026c10c466b8cd60a52a7bc16f13dd53d62ba8694a9e70a8477c54f1828e42daa77c7e31aa143e63459222959304fc87c4143810a292c564814314da4b3e1818f5a95934b3c1a79493159152a60ff8e128e030d8c3805111a222455a169c36705a54b3e96794a89cd70dc47354427a4ae072c3498d811d5a109a967d4ef028602145508a2103624b3c2fc8aa497f719d45fd4793868e08ec15182990f2553be0fc81429ba717e46e94119823248daa76c04f04a52ede28f8d7c97632ec417b8bb6a75f537c34a4b81a02e2e049d74081879a0202a75c341070153a61a286f4a9cf102c62a54d5a02e535426b925aa91b1aaca4654e588be13daa6fc6ab08be129aa57c6ab0d5e4afaa46c6af264d51fe230811f066a13da864c5a9219151ee277811ea8db089c1a387168def0d2437b54478a7615e4a294d558d5e0f2c256472186e207841b485191aaa1c841765431903a1bc4a15c7750e2e0a7412153ed8ea61d5c38b877b050a4fb41335427a1661a523cdc28706ae0dec3cd82daa04706ec8115423a03a0deaa10c1bd04ad4c760de821aa39b173c11051a98af2184283ac021003603d218dc31b050a51b41335055869e0e2a640c6791901199e3338690a04703141294c4d8cda118414a414382862822607c2f706f52f4634e944682872f440a1906897b7303c5f0948d17b5303e607948d2861303e62682fb181d3e1614882ec990b07841b88dc885530a1c1544c2989b646a2602c1e106e2414a2a9c35d284509be231866e8287050c137822b20ea154a45bc463023d154e2a9814304de2f44079822b19d61c441ba80d114ba1af46424553828609bc8e68bd118520dd41158c05116e06ec9ce947b04f2079410990230aa64b5c82a48b784de050c5e88c29180a0dd4115825728f609e42918d4102d2034411185cd101e22da602c33f06423e1460251cd86ea03cc98c4c0581e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd341c3818f056a1cd49ad9413075a09ca15ac68d0d0a5412157d38d0579073629282af0e0a06741578009086a10cc327864d039a4d14111918327ca552478f8423025a049c42f839527150abe004862b0c5e18cc3279587069a0e1cacd9433046e26bca178d8f242e09ce969950481570d74851400984e602ac1a885250e1e0ad4115916306da09ec004860d26c247e2004c0091ca61494055870f056a03c41b68131045609ec8b183512a8219448c482af04a60ae48788289051601343b6952b02da422424142af8bda00b409881c30772121c9e882af20690ad6055852500121c3c9c086510c1618347298387274a04c48c4955b06a205b4a91943501ea0ee4129848727a20ad29c0c0ab0012394c1a884cf0262548a960c4e909e610da83ac70503392d8e27f84fd16c51cd609893df057d182618f937a815702ac139c7051ca6425a089c22100ee1cd2055ce530012149408980ab033a0d341c3813101d603c432b85ed005a05b483a83fb0a121824301827325820a2c8e852c1857a0ae434292c109ca13a4aae833d04e20882960d287086e54f42d683cb0442471681d816284e70a2413982b9247e1c7c21050758bda00b48d9907505120a2c92381630446147c0df9588a0eb0b1c3f486188157149400481131ca606741a683870155115e27f894a815704c483a955b2a0e195c2f6802d02da548c07a8023015602b496991c5264e4744960833d044213a422b51d1866a0a24a2851c58262548c07a80ab02da04dc32b85ed005a556c06991b32ac241dc8e293d1090e45e41e8833d02aa0abc39a92e3233625843a39573157d044e00486512afa1494004870f070e0d3472991d101e203341ce9381026203c499693a104e2084c0f092d30226058cabb851f250d4e8613d82190662423415e86852aee0e6c1cb952b09054e0609894832076175c2cf85a10b3a54ac13d87f506620ae415b908902d9491e198828926bd474629280090e1e0e1c729955b0262520c8e883b90b8a04c42439523238a1a1407a8397015655c28e8c0091ca6149409894830ca2556c387834d25820cc414693752a0a167c1dc91c5aa56548c24184e52231427e2288a74a0770044145812b2581394eaab800895e3069c0d58252956711748e849c3851a427a4b5c171248d00264e187050a4a00240ce478ba0762f3c3c54009938600244b58523250e2bc48fc496b830a062429189c300120d449438af10cae25ac8e281ab293e094a4b5c523250e03bc0748171034e070c559938b12d64e34a3d4af18dbe194465f81a72389270e0049587138618348fc8351070e2bc4aa28e530456414c9b0c2550b4206e42eb4e53a3f218341fd955b099e563c03c952a95e347e41fd83510a4603cc07480ef030a4a1c21b8af10372172c10c959920d52bc68fc859f0c1a0d449f485d72a5e4e3472949c3ab0e566c0048351184e0e1ca8f80d315e203c4075822b2b2a094c1ce81c325a6270c28f92872a764e349d04af1ab0e566c0048351184e0e1ca8f80d315e2195c2f6860b005a270c28f938100ea01e49b04af1aa3e0d4406986512a8a4fe426785d700ea01e42ce84ad13872bec57889c32a421cbc9ae53818a3e4a1c1a890ab22324b4c9c0559b831e561aacad52f0191560e02683baaa871444293554186a203ac115920f04aa012c064547786a2070c9d492eb057147c635d84b09c7306ac12a41cd8d8a149428581712b3a55240e681f92aa6551c81d878b9a8632546a5878b1a7d07360c2818901de03cc8f88f1f10be2184aa3400980121c140e68e390ca251dc84b553f868a50eaa3bc3fb0a464a1c21b8525238a069cabc953e9c73195c9a285c90dbe0afc71c812d2a81073600481cd28ee1c1484b5477aad225acaa4484f8af218620e6c0090e0a195c2e785c30b921b7c292819d2b3a03cc077954903e604b44b581cd109e5484acf484f909612fc4275345a45a4d14211520b872e16b44078e210aad44b64cf9127a45a420a3c5c05f22591cd61108657236641e2158c5c30b921b7c328937b035a0cc45b740098a4a0ac4004870f069a063c1c395950f16550c39a8657219717b4016478b837e4f9c8dd95510af6449a39ad5532a86195c11092ab04e247dc96983972b490c3e230920a86170d64a3840cb868650ea004c2b10a4a1c3c1a680cb06f207e44d7959d052e56846f98f4f1c6e3d7c01583ed00121ccc39a90650f16432c187830b1ef21b3c16294771ef5390eac18e431c9f28642628a249c8702cc6e08e4f1c8617f41f68a80ab0729d42628a8aa6ff28bc2628a3a85631494158870f069a0e1c0c795952b0617b43288609005a51646138bcf1e3e01dcacd827125a60cf4347828926fe1db42a491f72a7648b415f55a58b5a4c9aad1c4511401560e1fd842527d254aa8f8d2e323e24872a17d42f2b033c7ca2cca01098a2832a17c0772b354cae9958962a26f0554664496b8a464a1caa342b18a4a1c3c1a68387031e0ac432b85ed236644dca2c833105120a349a0935f0d76556c96a919b12d6568489ec74714190ac6292870f031e0e1c1a6913d06620a24a17913d05125674aad92e32412560c158959f2a425602acfceef2b26567aac1d4832b055686228844b18a6130462b559f9ebe3d3c6f98f7907da473aa90c451089629d24b0c9612a42257aacdc1f30a8e) (ReplayFast.packedGroup 6 0x49c45748fd897212fc49248af966e564c1f2887f004e245c47e944f115d4c4e008812d27a94c2e0988ce7163210da975c6570dbe1b742e485c3087647ac087839727ca4df4a3e8323019e4dd40108556a27306a489c523fa6d627aa5b7c52516de1c3a8e8c28904fa0dc46cf9035262a033a8e2c51f250e009c187c127061d468e6f981fd1e393cee80b92589c7315c4ac14b6f832a002259bcdef1e3208047a54afb901e10ea576c0d727590adeaa985d6855f0e5c8ba83cd1e7507c61a886511cbe47ac11b83970b3e1c3c2e486dd0dbe4d1202cc4e909e610f2012c51f095100265b782af00b2002471c8705070e471430e864d0c6618bc3158aed100207c41fd861b083e147c0128131237248b465f402587f6193420f8425009a4c4c315862f02da057401293db077507c6808880123122cdc15b81f10732007421c81f30a3e50ba0f8cb37038a55841a882372312155c14691a303e607c403d82ef0d6a26bc57d95a12701468e8c48f1f23452bb615783510c9a08dc315862f0c6618748c48059072e486478f956b23462bb40968131024e2d941e690ed004e02f412c4aed872e0d4411b862b0c5e05b40ae947700fa2bb4975830f0fd243b4013855702ea4b4a8d1c351046e2cdc4b081c52346428c2ab866306d2441455f51c596de0abc71c91890e0a002421d90fd2432560283ac351046e40640ae4b6f855e0d4402c80090a4a193c328843b185208dc1cb859f033a1c14aa28d2316de175c37593e703724ac459b883d23bd390e272951c855f01642929075055e149400480591c861934315862f0c66193c098816d0e1e0d341c380250a3e1164187815302aa41e478f82212ad6471440093d9094d471630e842b22f2468c4b0850926b610948e8923ea3471d1c8518abf06ca2c82012caed1002404424284830d1a1a148d1839503b6437c2ab87f5004a058a721c13102da10ec61491eb072e01f424284830d161a34342870f069a0e1c72191c50a3e45d41e59167080255ba8e2d17900fa203c11087f52389390e21d83971006454c28f955324f90abe02c852520ea0aba576c07d07a10abe576862f0c6619347218059001214940ce834d070e309c157935b2616147c30d8397079a4cac78392d32316485c0f99580a657108c916822303e63c7c58f932aa61719349ad862f0c66002498594971e0e4b4ca3d918b242e07cca4fcf1f16c951ee00b800d018d4c2e8d2930b285d0abe06682aea8a335f483f5373898a29e2576ce4300b20024292843b15da06741a69373019a0fec8ba9450a6e730a49b983fb210645d4955800d00a256140b6537388760e5cace945122ea0f34200840326e61862a28c80f285f3c7c1108b64a7f316b42ab4aed9c86195a575caed09662baa9f4c35b28e1390e02c80090a4a193c3288c29033a0d343828e4307f64694a97958e9c87567406689af2b42390a5b7c1ad16dd4f962e786dd0dbe4df415853a1809a0ee29c0c36921454d868ba83d0877b10741de4b6f86620a345b75333a0f6129a8f2c20b03fa3cda71cc059212d231611a85ea82bb0d4411b8cbf057a071471c4059918a0164326864f0a460024acd815d0d163a3465f91e50c36200480882b682bb002402c88c52b360d4432682370c5e18cc32785232312057478f93610c3610e4ace839925424cca9b0c8c50c9e0024319862f00b246240ae8f1f2b360d443268237072e406465f81c52667462c7108b64919b3d841ec8f6a918f231c25f88cc918b016400485232b364ccc8c488c496cb2d945a684b3169d2d9625f84b916c94a8634492a0918b505c29191670876231478f89611cce3dcc6f98f1d1eee0fdc1328b1aa6674ccc1a885c30b921b7436f8651087a08dc2769345a6fa348a57fcaff076d4a860e285809a47155c1178d22966f0d44ab243d79bea37bc1eb8df080b30164004959b0d162cdc3278e8d23ca200480892a0966f0164acd8009166d47968bc932ca11314ec1e84b378a461a2c21e8131163313b426f848480b3002402c864d0a4610f4200916708761944acd86190d1215e43728e5322f247924e6c9cd10651cd6677852680b3566c02c85cf2aa6088438285230012195c890861d118a186c21c839920321b9434c81f723ca0d540668b1f0e6a269c420c4bf13511cd6aa783810f2e405c37d45958a224af2135c37304d5156e95e86fd166e0d7c58c4059ab361c1400495550ab6195c890861d0c5e057478f885f0e6a406478f95550d8a148c37280590c3645e48f283550b2a21044af4595ab46428a2adc5230dba193c844843d08760c7c27691e500fa2e0c40141dd9e9e37cc78e8f7b0b2a3de202cd51f12c2399c7b98f751be63c7485183f70ab601641b181dca113172436f864f26f64ccc14682b09ca70ca418f82ba82bb4a6c0f9837302ba479271cc28d231523168358d1f101d0ad6288835d06864292157cb1f135d0736288835d21490026004864d0c6618bc31581cd06a20abc46282b5197e0714a82828d24452316aab82af8012193c0e682af0e0a46248c19580855f561caaa82ae908312fc4b142af8012193c0e6918923063c7c3268351046e1874292819d01d203bc39a90192a8e4ea415747359082232422882738156231211bc1a71c7107360e680090c5618bc319864d0a4a08dc382957a846f08dc21785250e1e)) (q (ReplayFast.packedGroup 6 0x48049134ab798fa2d2c5af8b5d16b22d8c22784b916b6063c22c851118be2ada63eccc518fa33342fb8cf188da3f62662cc7d198a33365a984bf16ed33162fb900a98fb2d2c25f8b5c98bf120426d9450976717345074b6f8a1249a25b2cf0907aa3c12578c50520492bae99186110dda45f2493c511068a149c3eb87d9202e207495e86f30d325112492c2892445248614692a51a4d1e561a285f90f2a51c248bc1b11ddd23f61a08936919b171432b47e386820c143f148cb86825342464c077266922f69b0843a916323341f783e31eb9023602f808c805f00bc49048618db2440a418c4ff26411e2e07593ee84df0a4c13746f98c6a4fc230cc337005a17b419282588ab70da46784435a7063312157c4ff199909ce04d932884d30d8c5d9424b82e64eca0f8c51f22d5077615d815da3720ae202cc34b0de5008e02c864f0c9a1874004802301c203740ae918923063c7c5b787052ad607741ca920d04e507761a8823725b241d20aec00900b2193c0118433086a0374070864d0a4a0574abc8221044644c40df824b032a009c73095870d8a4bac084839d0846142c3c541c782aa45da0aec00900b2193c01180dd01c218bc319918316de3c7c304956b16ca231c710830f02ba071c06082af004d071e00480590c9e008c8c18f1f16de55ac30480dd01c218ac317864d16ca388418788c702ba108c1ca85570762009a0aec7050c9e193430e959d04e618ac31790190aae009c0e3858080470164315862f0c66193c32680090a4a043c0ca815d2af208848c49217044606fc387920b1002404467183bb23be22bc0679079004609a20aec0590c56193c3268b6f03ba0d4411b86191e3e05740f890190ab61b9465f81c50d6107c60f8851f16c9156e02c80090c9e2dbc0ee83510c9a08dc30c8f1f0a22043c0619561032a18cc80c855b0dc90576098868b19ce07c40ae46198c5618bc319929b03e60a2400e91d304d3406435886e483bb0164004810f16de1864327860910c202ec0ee8f1f16ca147c187861b03e20f34463802683bb21845b7800900b2182408786331e0e06340ca862f0c9e18740e981a9253607cc90c9415003a186c80c84e909d61b9434c82e7067e144437c8831106a1dec39681dd06d250ec50b8269145921865b7800900b21824aaa810f0c32065431786330c9e22bc06781f30042008c78f90190a221b942ad941516c9156e34c855b10661ef42938a030886280230cc01500264064a3e460982621a2c9cb93fe85630c7c17742739192232c2218272855f00740f98f1f10c107c61cc934e82fb4dc485440e3a152285a02ccb6f001201641fd811301c6173cabc91cd258e06fc0be80e101ba0424157824b03e10abe0138e61072e47da0f8c0e520d6249ca958e8d0212449a0bec2af0875044e061860d0846095c7fb922c81c701645b78009022619442e185c90dba1b7c0be80e301ca03840f982b10c1207c2158c5c300121724328851f1c424a1c1588323064a0c9c9ba87cf0aae004c1dd8109084507c636f83fb10064c4ca95930b2b1d05f661491eb021e477c67180c10775044e0048b6f0e0a016432b811301ba038407280e3021205f478f956b03e2505498a41f1801203942f683fb16de1c140f8851f1c424a1c21b83cb264e22ec46988c3117a0d2c6b386f483e3002407080e3124905f606985ed07f6517490c92e30dca3a34a9591f7086e0a24a0a8671225a46e4286816d057204dc19f81db2182206c413901b0e5a05f40eed43b15d5076e0ed8c670966317a0edc4b9097e31f2089c05907f62dbc21d8c2923d645d41578ce3293d01665b7811300b2173c8c4405996de002408983510e0a149402c865103e2170c36e86df01ca03840f981db051246ac15e885104b1076e9d480dd01c2038c1a882370212096419890f9057a049c0b28027072e518447e891b11fe513c458405980122dbc38281130cae1814305805901ba038407280e306a2042457881db282a4bac12581dd293d153e0e182b883bb44e455881dc8497049c0a3816c83bb070caa841db8bda00b49718f1f03b647141bb891706a209249698b650d164c2c74685a90d85076e9d481c32aa21a2c55840598bda00b41a8843b00b2043c0c6899f017e02e412581dd2432076c19483771ca60ae436c816505e1076e1cb953125a60f3c0ed41dd80b210ec8e8947882272dbc00481dd0b9e55e48e69217258e195c30c81bf0a9e1004089807f055e0374013830f101d0abe8ba880e8227195c90b86190a9e55e421d900f01ca038406e84e50226009c9c68127028e047a0eec1dd0bda00b45b79569236619440048525055e038406e810925aa147c1879287004e04b40b6932b0a162ac4aa885790c321bb48079345893a10b2995c68b2616129474652d596de00240c681dd0ca246ccab482af01ca03840f98f1f01ba4b5498acb6525d704c4345932d27fe121c0a38e60a5ab3c7c492d31325aa245e9ff8b64855f10ec08782af07a222be00b800d019d0abe21d83970a3e3884187927d055e1a24a3e41dd96de002432b86df0dba17242e192eb01ca03840f981dd0c130a2430487f483bb2dbc00486570b864bac07280e103e603740c686df0dba1724457848d0a3e388494382b106464dd4ab7855703ba217c59b83e510f522be401930b213a2d949899209057e) (q (ReplayFast.packedGroup 6 0x1284085816b032e065424388c7231649f2463c1a7057e2cc443888c705f212fc47648c392321b6c1dd83b90a122c4446191b702d64092461c6dd1ee122fe46088c305ee22fa5a4cf711abe358421f4b3f83f63c92588c6dd07b63df255bc6dd1eb5273e2cb90e2939b26ec1f283db1f9126ee7e883d51fcd25967d18fdb1e0a3b2c79982cb05460c3229bc67f0a6e463248cc3ab0ae21e9636e87a4922b0f547a647a59ece0f947be46219dde3eac2c7c2a71d290eae5408965075617342b8856d0ae6156436d86dd13762994310858f1652273417e8bd68b1f188436e85730ada15c42e683ab12ca29943d28b3905ee3e8c7dc8eff0bee17e42c747a58dba0eac9678a648c431a6436e86db0ab215cc2b685710b9a25941d589bb14ca1acc4e7834506ba2adc5a7891512320c0c95b8fa31f7a3ee477f87970ce617dc2f79017215a1bec3d286210e312ade1d58a6513a31a644bb49cf92ee2faa4ddc9bb14c927367d18fb91dfe17dc2fc803d267126ee9ff89bb140229dc17e89d0937726ec2fc8a1914aa0a248e949bb974e29da4bbc35d0a2a4bc4a9f49658b9229f436e86db0ae617242b885cd12ca27344bb93c91376273c5b884b5156d273e3598b3f1c160f847e491790eda3b2c1658f3292ef273c36d857312ca0afc36e83ed08da25da55bd3ff16d1273e2b985c912ca4ffc54949cd939e1b7436d85710b92273462e89d1a8363ef24e7c6dd0ae22adc7d149cd8ae64ffc4b2c5c9149a17244b28a7c934b14444e692bc92cb1b7436d85730b9215c41d58965134a2c444e886dd0ae615c45a48ab70dba17241d582f90546304435989ce96933e8c1518f0493a3121c4e882f918221acc5a4816b13752d2624383ed02d631ea588c6dd0db615b42b985c90ae226941818c231f463ee463e8b14939f15c42b98f0516ca0fb48db8dde934b17342e48a0a92cb17242e683ab12ca26945a48b690cfa273c59f82f71621273e35984b516e126964d286dd0b920eac4e78c41097e42d462549cf8dba1b6c2e48571075625944e78303156d2c4636e86db1f79273e4e78c4106063e8a4d2c6dd0db615cc2e485710b9a0eac4b289a518822da41818fa30dba2ade1f28fae93a33e7c1f28faa934b19f44e889a4939f19f47cf84b506060be462386b31821269633e8b4916be0e7c7cf84b505ee2dc43598b3e932b0c7c1909179101e0baa4b2c5c915510eae1d585c91552259455b86dd07562a040ca819913aa113c7d74965956e15cc4b283ab150206544ca819913a9265625f84b91396273c9ff86b3132a0be44d24ab78dba0eac54084531f5e15cc1d58a8108a63bbc36e86db0ae615c42e683ab12ca2a04044845303f62c4458a8ab696230d3415d93c9051226eca2183d50eda384255bc3ab14a125ce2898527214235621d5c19512e61b742e483ab16de12fc62f49d19e2a3ef47ed84b503f60e7c1ea8c751e922adc7f749738dba1b6c2b985c90ada15c44b283ab16222dbc5d1897313a24f2433e8bee92e72c4c5cd85fd12e631524e8c6dd0db615cc2e4857112ca0eac5b78ba327922fbc0cc89d10966318c7de86b305f230625d1c9bb08da387c78a82071f792dbe1d589650b9a15c42e485730db61b745d1819516dd31f6a0983e529cd26ee4dd8e0a96df2dbc53e819913a231f4044894698fb31f463d8ddf0d66116424084db0a1212a45d9876d198931f68bc907b18fa31ec6ef8459090214245d98cc59bce07ec7004c7d87da0f847ca82071e0131ee63d8ddf03f6380a63dd4431c16203c1ea8e1096df317434c819913a212e463d86b316dd317e0cc89d0984713b426f848097470eac2e48ba315252c461d589650ae215b42e485730db61b745884bfd8a364a12272c4e50a592ece5d989b3088626f25d9c451089631525b7cc5d138e11445b74ba799e2402a5b7c4ff16de308a4e8c14313a12e8e2b886db02d6121a588cb1316222e8c0cc816b090e544c5d38bef097e2ff25d3cba703623bf478882a51d052e9e5cd84bf174d2e8e1a68e5307152c466fe8f53040e3bca4b9c10d08450eae36e856d1f1a1b7436d85590ae617242b685710b9a25941d58195162625ca4bbc16b1c3d25d682c84cc92e717e40cc8a190bf225dc27f84070d32113c25c84bf12e62c444ba8ba30d662e345b7c36316c7144439a49758a12121c097930f28f6027a4b9c97316de25d24bbc14312ed2d6e2848480962317e40448e0b1bbe380c70f803d08da0a8c0db49bb9e0a081c7d143ab8ae217242b985590db61b7458885f90bee06640ca89bb16b23bbc7e89001162a00f423681b7836e0eaa5acc44f08aa26b258aceef20020a8c7d749bb828626ea588c6dd0ada17240ca81992a223fec22a844f127907ce03881f2961f203c55bc6b30ed925962e685710ada17242b986db0dba2ecc55b90b50dba1b6c2b985c90ada15c42e68bb3156e0de43628b5b16b217e44b284ff162212fc587818f16ba2ad44af944d08aa156c58d4b118d8a0de45ac85f912ca2c44589c34f24cd2c465878b11097214249348b1292cb050c58a896516bb030c12b4b5b8dba1b6c2b985c90ada15c42e68bb3156e2d4c5bb84bf09722da45b78b70956f066463e8ab70a062d6c5a98b6916ee110c25c8b71031e11642888c5f15792d6e55b85f706f21b145acd00b1f723c4c7ec82a3007a) (ReplayFast.packedGroup 6 0x352a02fc3f51a8d016e0d38573176900c6031805b042600c439985ad16ca017c04883ed194102461f7809080bf325c24c8d828063351c02f805b034e00c42be858680632ee402d821303f2069c29785ff0e6616b429a8b650ab2352c32185bb0fda41940188d3e8e67017c6a14031806247822ffc5ff0af2353a2ffc05f00b6069c2c3cd430a6b1bb4375839727f114be5dc805f00b6084c03186ed0dd6069c2c18b650a5e14d46c88dab072e15e42ab453580b6084c5dc858316ca018c0d3852f0b0e017c37684f3067613a427081a71a86356c6a783970af24322297c52f0c86352a297c4f309c217b420f858303f21bb43758d3f081614bc90b89110aad14be27984e10bda107c29785350062102c1d387a920ca1fcc3f685ff1a9616fc39987c78dae35c2399c6750cee1384277848117e9017e031805f19290f8e27f892680bf016c1098d4b00b607e437686eb07c6017c1ca857f21be34ec3e386d7182216fa034c6411aa5017e4c78d3f1aae157c018805f03f21bac2be80690fba1ccc36290650d1e119c48d42e98dd616ac17486c2931f0f8c2c4805f03f230944c78d64984b07e40464c158dd616ac35c4c0d8dd63b0a5d3c3f11939246e2af83ef229d016e031805b04410f6637586b90d7612341628c4080b72ee469d84e9065e0cd427781a70ae62ed402d85c70b8a167417683d9094e0c9c19789130716246c5d38c150d3636e25d3c2ff189236e248dcc1b18ca1a9c6dc49138e1623fe0cc870c91b74be46068bdd05f630da1ecc1a70ae62ed41f08d4280b7069c2b98bb5177234ec02d80630dda1bac5b2855707b235ec0188ba703f21bac46d8c470dba366246dcd251b2e43ac3b5873711b50f66274832f066a13bc61283d912260bb46ad88ff0d4e129c48d4913984a0f6427084ef18961b7436d8481122611b46db4c4b8dd6311e35c81550d75310689189ce984b07e43758d210b2e30946c38c410d721aec24682c5174e45248a1861498831b746c44c259a4207e4875876b0f6e45525dcc06319292ed637686eb072e4bb23e3c3e300be45fa24cc3f51afd0f9e1cb90c883a3167c110409187ce3272034c3ef225d016e19a832f05d6018c0fc84e909de069c110857303a231042c185c70b8a166c2cf84b100b6329c6ba8d3119f61f1c6cb405b80b60cbc19a82eb1a76350c19c832f04f601a46708d2b059e12645da8623184901a6048876b0f6e01a46724bb597721a6c5da4c41834e0cd419782eb00c608842b981d10dda1bac5b28557072e2e9c27484ef072e12c419a832f05d623fc48d8c238d4e35d469882cb19f52e9e5d38c9707c235ea5d3c3d507da32620e8c6ed0dd613a42ce86c3264a155a031c1d100c61b4e1f88d4684bb0fac1f88d7e83b31b2c36b8d7483a3085c6a54063842e352c5d38211042e07e4816832f066a346469d858b22da339436982ed1ab60b34048914903b2018c6a18cbd1a76356c366804504ba34fc2bf84af08660ee460d8d530c463a3460c91f903a1097612e816719951b4e69d86d30fda419485e86ed09e60cec27484e1034e439c6a183970b5243245b285790afa34fc6a38d4f1692355a369c1a70da52e9e108821703f2069c3f58d4b1a3234ec369cba71ab6162c3698d570dda43a436b8d3f0b7e1f442d18c119aa619046a34ba78b161b342df85bd0abe34fc5b28d4722d219046a18b718b4a354a5b2c6ed0dd6069c1ca857f0aad2d262b1846d08160e8a58ac071008a084404f49658af62bc2463c7052925230e22485f7055d0f262cd85a7043901a60348499079120f62cd864f0ba9201e36d910c8f130cc4a6647878c46428a2b4c45501ae15a23a4c35b0a2642922b5c34b0bf20aba2b4c51309fe240a29bc513055d0eae2ec83ab0b3a1752299c2ff06f512861fd9092836f15ac0db4005956e1b6c36e86c5094214cc0028537118e085479f45378d8a1b7436d8ab7094214cc0028fd10dba14cc29b9179139914de36e84a107da15a429b82171bf915a636e86db1f2114de36286dd156e128423681f923c60a8c1868eb8800b07e45b289cd042e08548db9179091a14dc1f28fdb1e0a259476587870596019c3a4800523e914de1f28f328a67128436e8ba70a663df41ed856922f214da2b4cb71042a3cd229bc537042a34cc21f453787e637ac892883c8a6712840fc8ab712321b6c36e853316e2011c10b83bb0a6e2c5480084670d8a0c340b48ed88a6f1b742998b7107b62d22299cba709421b6c36e87890ad214cc6d38d1307e6085c65445338dba14cc1f98f7c8a672e9c21f88c2861b0b2c18687870a6e40b42994789a00236d41f9843f1c3d15a655b86dd174e45e461182cb094207e448c86c5054615a460883bb08ce0c3429bc7890f0e201c816853698473b6467e83f3087e375a608c02923e92e9e1ca8ab712321b6c2ce86dd064e1bac3768db71b52155c1f983db034e06a4a358cab1b32345469a91b722f20a8c3598cff0596239a5d1c0510f4b011c0b644a18dba12843d28051008e4cdc5b8cb7107c20fcc7f34b719c320f6c7084b6f85420a8c7514b659622382c1f28e1896230fcc476c3ed1fa1128625088c791860fcc36e8f7c91871b746fe44a18dba230c25083bf07b626ea250c8c30dba12847e483e51375128646189190b3a175455b86db072e46dc21486ab0d66)))) (q (q (ReplayFast.packedGroup 6 0xdb48294015802a0f6c2c283951ebd00562c286d108e615242a08397072a1b2c7df8f95073200542ea85d12456085c10a86dd1f8a16dc7978fc705460b342d8844f11e2165c4804015872a16141cb84730da21b2c7ca801d002a193c7e18587013e46fc0fc816902d63cbc7628e97073654922c3c3970b0d16161ea83e50b091b461cb839513991b2e1cb83950d963f041f88fbe8d970f7c1ed8fca8b73146c29645b7872e0e5440b8eee836f00f40db45b381ca54322c9c165090d0e6e1ca839b097212d444c91d711190e661cb8399072a0e6c4e6852b0a520fd42c984f68b6323d448285979ca61fd22c2c3971ed111ce2398397072a16122c3c10b1cbd16162c28e0507b6381a2c2c3e507aa3832239c3ed08e506960ca87108347068c0d287168ad30d942b4452f869a231a239c397072a0fcc1f08fbe87b317842f2827e87af11649e99284877f22c41eb438f869617e427f86f4824b120c94e848481233dcc1048f4e80c71784a6c861080bb01745bc8c890b6a31aa02ec05d16ee16c45a8405d8b6616dc634405b807a0ea201bc5a90fa100ae0158d4680631abc253402b806e2d9401585a90b464b02015c02b00b616bc01b8031233a0244746805d03b22d5202ec03700b62d9402e80650b5a4b0202ec05b006e2d9404885a50b4e0172015c02b006e15fc1ca86ed0dd612bc3db806280d3350c2488d5a80c700dc2bf802b095e4b0401b857f005612bc5b285a300b6024402ecd431a7634640928d5a80b7018c02d803716ca00c48ce871f012242349168d430262119c14b832709d20cd427782bd0d16352c2ce85d9094e18342cb8d6f19ae1b3c1c7402b992a00ac01b8b6500ba16b46a1405d805601740318d4280bb00ac6a1803716ca15fc1ca80910dda13cc19d84e909c2069c86485a500d234ec68c805d0fbe356a015c3bf0dda00dc1ca86eb0afe1edc64a83d900b600dc5b28583006202446a7899f196200ac2398b0321a511ce2cd8d53109a4d521ecc05b006203fc399405b80b6325401880370e3e17b419c832704b211cc1ec803716ca00c48ce8053072a13cc274833509de069c21c863700da041c05280f51cc2551c3b7811e88e700c401b871f0bda0ce4193825925820f6601880370e3e5534061908c878b12a435e4125840645a202dc5ed024a00dc5b283c500b6169432b43c5806e2d9440880370afe0e5437581a72316195a092c083006e2d941e2806307b2204409243d98c7e352c2cd8d52878b020c2d78643024b02440188bcf16a500de0928031078a016c01b80831a8e14bc0488d3f0816246a1e2cd4f078a351c018899f1a7e103465843c58a5e02440188b4b024a016c01b81a71a96353c10285790a6a3462035c63f0c0100de01b806b00b6350a035c06b024b00dc6a1406b824a352c64a806b1a9e0e5c37686eb034e15e45b8855680d734fc2c28d470c820244018855f00d616e43f69065223e1efc1ec8745246a0f121ecc0910b0a351c320855f00d616e43f6906508e611b41d1816b07b101ae1cb852f0dd6069c36285870da21b2c6d88db3122201ac2d492be824b0e5c6a380910dda1bac0d3884f192a1f1c6c18dad0b4a155c2be8daf16921eac833816902d633cc66a8d6d054a04923e3cd3f034e249c29a857d1aae069c49385350afa13bc27084811a8e102c32185ed0a5e263c32b87c6931f11b401892190c6631ba493cd47072e024437686eb034e354c2d285570afa34642c58d5716921b4483287ed23b1246e5e78b4a916705a408f484f9a8e18fc30e85ed0a5e024469f865729cd1f1e2368c6e8bff1b443e3406b8dda213a01bcd471a7e14bc1df80310dda13cc37584e9034e17fc01b85730b36155c00a920900d6246c31c8439230603cc6a7832f08163724459491b8c9e3582035c6ed0c96184201bcd3f006200dc205840d00d636ac4cf8cb480d717fc69f8037081a01aa01bcd4b0a5e00dc48880911a9e190c62a40379a9617fc01b806b877e13cc27484390062460c6588d19009601ac0188205192a01b4083809e806f17fc69f806b0c7600dc0188d4b197a460c032cd19040634ea01bc06501f600da488c6ed2351233e8c184389023166c960406b80d634fa3eec64f258101ae0358121012200c49e8846f16991ede86f92c08b2f36ac4088f8a80d700c427084ef00d648d424085968e8b00c46d8899f196d165e2cb806b006248d46d0809108da2d322cbc5970816103401887339962267c6a745ff877e4b022cbc0310a5e02445a543d98062102c20683c599ae267c656406b999e02440188327066a069c9e8806b0afa1fa42dd8cd880d70efc27484ef00d6129c66d8491169d01ae1e2849300d633042cb907b198d0f169e883bf09d213bc5a784a920f6331c1e289cf19aa1edc3f790e8878b1bb4375859d0aae0f6446786db08da3362035c6eb091a124c660907b198e01ac1e291290f6e0b143f786c321d2167466a45878afa161a1c7c4910e8a0e3a2ddcb57169a19f4594458780621bac91a93d10d1d14be01884f309c210844cf841e812314bc0488d4307c20f6c64e452f8a5e01b4274809109e610e2297c031008a027c0488339064e138427783f50e3e4674846922d24e2338c2ec8499893236341ef8d9c89330fc41ed8d9087eb0fd41f283d51b190fd66bd83db1afd0246369806380b6) (ReplayFast.packedGroup 6 0x14c40178cd119da059c64b403d807a34ea02dc6eb09d213bc36287e703b100f62b086eb09d213bc36b8209239e0e9c263808d1b2a0ea401e85610dd641943af805b036a119c14b86950aea364c8f08d8c898f158437584e909de3264652908f222e0a5c3f690650ebe016c8568caf08ce1a5430b85750db2328c2538ca70bfa124463343a98fda43446cb86d90fcd0e9e104920302d6332a0d2c02b1a0d066e0158d071a76005402f880f0b5a01940d480690b5e00ac37684e9065e13bc36b82090336088c3b6921916ae2d5498f86b3156a1b946be892d0d02206c594905f1699066e03482090dae017c0d485350ab2203c0328d6100560ce419381a51a7e00f426381b50ec61d7c84587ed074e16fc203863b1aae15d41d482550d122e74386870b18ea066c06644c780d20824032805f035214d40d28d3f2406203c6b08297075205ac66c43a9807a082436b848d0ab2170430b846707521eac83290870fda131c2df85250c761c2a2e0c6d909de13a465c41a580560c9c270833509de19c415191cf057612045f4847102d63342032c6d300d1017e03481a500be01922ddc5f91a9d162e288881b104a405c3de86ff0c82149a24cc671160d019603485af0056069410f806514010f16020910e856f0adc3ee8d08856f00ac10482031a0506960b482b7005601a42d7821b00ca06946b08327065e0cd417583c50e06126459c8b57169e2d445a18699181a16541a282bb106a2ca43968c0e893306946b08069056e0f14381832f066a0bac01585af04360194193816b057234ec68c8ccb19ca2cc425c858b0ff50f16197833505d600ac2d7821b00ca13a4277825d03b212ac5a78b4116e61a9c1f88da4856f01a40d2863b1ac20de43828169031e00ac2d7821b00ca13a4197833509de0bac12e81d909562d1455f944f1681097627484ef0789069603485af1ac200ac193832f066a019410d816905d609740d28b4f181a0aec62e8b28834b011c197833502d20bac01585af0436019427484ef0932303415b84a900e6027c0cb81a4856f0cd4023832f05d61bac27084ef0d8614ec15b44998b5e00ac193833503b2126415d86e518ba2cca24cc4ef09d212ac0238c550b5e1bb42708335237250fc08f85c1093201cc1e8809f0a962ee48d2425d865e0cd46b0806902d20bac01585af043601942dd8c0d04ba2d3a606c4e909de1b641e2cc0d07892d3e197833505d62ce427484ef0956308c5a745bb865e0cd4034816905d600ac2d7821b00ca0c9c27084ef057612046318b390b7635c469682cb19ed318e12e8068965f1bac27084ef0d22185c2bd8482917f1b6430b910909051f7610481ff1a390fd66ca82a31ad10ade8da83ba80d3352c1fa86eb1ac21f7463e84e109de0adc63d86eb0dda318c36e87dd065e0cd403481a90a960bb42ea8705035234ec42688be80d3005437586ed18c61b743ee8c7d09d213bc5da8557094e168462e8069109a2cba631c0152aa6318a15bcd6109de1bac3ee8c7d09c20adc63dc5710902355c6a38c5d1a7e325423683f317d10ade00a802b0dda1bac15b47dd802a00ac37686eb064e0cd415d89bf0dbe0ade15b8bb50aae16843ee82190bb11f762e287dc856f152c15b4bd989de13a42558335065e0bbc5ec8d3a98bb00ac69d8d070546355a1facd4b1ac200ac3758327065e0cd40b4816b05720fd4020810d237e0bac62e8c7b191231f636f94a698f713bc27484ab00560cd419382b91a760cbc19a82eb17b333946ad82cf092a2f621fac02b066a0c9c15c8d610dda0ce427984e109de094c63e8c75084a31ec8e5848307ea15bc6448b85170e0e7c6c2847119a132260158c8887eb13bc270848300560cd419382b90dd61a541fa8c899912342468782a519850fd65c288d7176a0fd2644d0cd05460a9c6674c7d8ada31a263dc4e109e60ce4193802b04a631d42128a1a98eb00ac6838cb1047e353a637c10b117931ae2d08215285131a6328861298c7171c8ae4c5f805634441508cda98bb1b746244ba7a18e0df202fc05f174d170627084ef0b8131560158339064e094c8af888c8fbb1f742ec4c4b8b3a1ae2624c6eb28ad2c965928b2705fe2cca623c53b0d7131063e4901d05a530de22a90a4984b005412c8255014a4202608c01506e208ac1449039275605d430c949b004e54d4a674bf586620c8c15c4bb9802a02ecab64bb3802a15e42b34b79802a015c1ce4b778cc63e12189c31306fd21fe1848310802b005443f4b718d364af216fc28705bd2d961b5921c96b314448954b4b88aa2d261b3878696070d3ca4949cf8a2215024c7d40b03fa082c7a349019de237d41038f50905720ac48081fb2839249e0b7836928bd246e072827c922308fc7ba488d86722232482d1a31ddd240678b81ff1ea123d61b190a291e339ec96d48b182120e7244cc359070122360158254909f4c347eb4817868a4892408c2f70682508c91747df869a0e2a3e3c4ff068a1d223dbcbb308922d623d1d01b245d1e863d182ea8f0300ac8fe474586e64752399c68b24351b461828677068a20a43c08827062e1e82365d03111b916de38981428b630d14954459786921d0482f458786d60baa2c2c1b9057d152618183108a83112c2934473842e073a1cdc6950dd10e6628d84a8872f3db4776823f1c690e561b690ce803b)) (q (ReplayFast.packedGroup 6 0x17e447943c9915a035c47043c78f2e134c8c742ad8dba174a0e2c1a903561d34325827a82131a640d481ad19be22ac0aa910728962352045c31f05d5015e04d81bb04310026004861900020db49d5822b069a0ccca4d83c707160ab415e82b90372435c02b933b10a2069c6088ae310c2187427584f102e2276c4fe81b3289e04dc2588a06801300041b6822b069a411481a8b4d038a0f245a6836d000208ac1a692d3055a4eac1c58251057e15d41d4810901160f1c8c8800906da0d341c582ad169a094415f822b25a615d40009035079214941d4808b27560f1c06291910e1615d41b6834d0716231c36f861123121514923408b814a094415f857504561784326808b2a4616f21d4c27f075209e21e4cb4d06da000481a834d208a08ac1e481c5a02a0714025861487932d341b6822b069a4b4c00082ad2756094415f857516aa02f4062841d0c0e16f41e384b7267621441d4859b079220ac1df8a0096ab0ab45a68251057e15d45aa836d0c220f640848b73033202125b9c19912892d565a6836d04560d349698001208a0e2c384916305be021487e810912892d36000903906da40d4115834d207a094c0e18b4d0b8203ac69447438eda0072082c1050e86149a5a6c34d0456094c1b68001241e15e496990450a6243f403b801c855b08ac000834d06da0ab49c786190679214603c807f04f10ab61158b4d202a0d341b68001055a0cf4271885109ea107c0e2804902620eea428c36d04562d3480a834d00020ab419e81b9046e304442882790eda47a25a6c0010bda00b481c836d04562d3429d860f10a209e45aa81f5032a2ca25aacb4d0ada2d3e0b59188920324045a7820925952d3e6ec820d1dd12d361b680010bda00b481a834d208a012430a4b45843620ac45d4b4385123044375802b111a0e9c15d4b29802e00340644b0f8e6642349ff4aed8a021e3a56cc35b27362bb255ac4fd08961d22496c4fd06b624862fe87ec919f15bc82b415988c2056425547fb8a3a12ac26e852c8fdf144c57647ed868a4dda127c22b049d1fae1159071049f09e48218bb304a50926124824f06790b3e16782cb1e450b3675b82cd1d551f9e26d949c802b029402480148fbb166c8d847c58bc2169402d476fa16611ec34a4763868a559a3afc7030b9e196a39bc5190da70da480d901726ba1bfc069861d21711ac619a832700560ae434a46818a36435200ac015204d185600a89208bff005469145c1802a4e322dfc0152a8d16f600a95308b130054a8c4583802a1a020abc01502ad159e00a876e8ac30054a464557802a52ba29ac01526f114c600a92a489e7005493e44e9802a462a0f7c01503dd133600a9184898f00549c544b7802a4dba239c01523d910d600a938687eb0054a0143c7802a10d21e0c0151a99015e00a8056875300542b343a7802a12da174c015257d0b7e00a914c83b300548ff419b802a1ac20aec01520e5023600a932680d300549594065802a43b202fc01521bd016e00a8556804f0054013403d808e01cc1e884af0f9e0ee201cc04508e500be02383b6800301a4376805f035200f400081d90bfe00dc02d4001800207e401e805f00d216bc01780390dca2c3c0fc84f309d2233c9604039802a06a437684f30dd613a42bd853521be10da017c06514fd000601e805f0352000429a857b00ca01a42ff802b066a0c9c15d85af005e1b945f88c8909de203c2748165095500be034803d00be06a400085350af617fc0158335064e0aec2bb880f00ca13a4277869922f200bc5f98bf10d6641ac6a0916115b22e146be926f0696206c06990a917ce0eb4a458be924ee2fba017c1a90a6a15ec62e4001802a00f4032805f035201a42d7802b0dda13cc37584e909c213bc02d80011a1616240178039052e02342d585570fa2156464491170fd642f4298861519ba059c648408d89de13cc01584e909c2342c01786eb094e3194372857b0d2a119c3e284cc8073017c00084ef09e600ac27484e11a1600bc034805b007a01942d78327066a00e434c84a718ca2fac0ae86e48073005402f800109de13cc01584e909c2342c017806900b601940d486ed0dd634442d585570ab20f02017c02b091a12442498d1105d23372000c01500d2017c02d803d00ca06a401586ed0dd60c9c274833509de1584000857b2372155c15c85830b5616f425387ed0ebe00bc5948beb036a07a401c8bd70d4e336a017c01500d2158402f805b00ca1bac37681a9007a00042bd8557237216ac017808d09220f02046cd690542334a017cc5f1ae9000600a80690ac2017c02d803d00ca06a40e985af00561bb4375832709d20cd427782bb000215dc2ab85830b5616f425386e50fd631945aa8bf1217a14540f483f50a62306c248836305bd00060158335064e0aec034856100be016c03285af005e35bc6c98db10b12445c15187ed0fd62fc43af90bd0dca06d4298800119ea0f1c24682e8805f01a42b0805f00b6019404683f51912162488b87eb0fde42f439b8531005e0594674402f854600bc67b8167194902360158335064e0aec034805f00b601942d78bf10dca1a64046888d170902360328bf31ac217e45f787030e0a2fb45ee851106ba51cc95e403d80ca017c0348d61033606942b0805b007a35946bd82090b12445c3f687eb0fde1d7c85e87372162) (q (ReplayFast.packedGroup 6 0x247434f90a9113a146c44086cb8e06346a2dec8a7056e21c424c869906ae0d142de83808d7f1a641ab8345034e4ffc369886f112a0bdc1be85bd8f2e405c2ca449987920adc43888a7034e12649ff85bd034e4ffc43782f70352069c77482cd054e059474545bd8da6225427f886f05ee145e1a2925d0de5126628b88a71112140424c451787921b8c44483c90a2e1b4c2de88948a2f229c444850107920adc4388357035a069c15d835110ca1afc44a87030a2d1afe44485bd897e21ea28bc79511390f2615b88711146145c34e83c88a2f0adc2a585550d750f2628b82b710e2228c17f88a706ae069c6b98d75079216f409882bf0ce21afc27f85b08d7f11642a18013112a146c2828483248613da2dec8a3114e150c2aa88890d1e1e8228bc2b710e2228c17f854b0aaa1afc73488908793150c2aa869110de0f247dd42b7914e20dc45185bd10b6145c4488155107621bc3658895035206b4883886918820ada41dc1a9035a069c664831f108d1b2e27f8345060a1b2c41445bd835206b466f4517835206b428b8cdf10b5145e28b848d114e20dc1a2883b0b7920de45381a90c2a22440d68cdf10b6145c1a28837107704dc1ad939b02fd20de0d489d105e11e9e396953e8d3f224446f887106ae1a7c42f82fd29dd1a7e4388357114e222428088df0d3e4924453886529d2016448e8671113a173c38186e88d3f21c44488889114e152c2a1855511461a3c35f82ff0d3e1e8633a8fba8c273c945a38f5a8aa34d74a4092da85a31cdc3cb42b7832e20da132c2651e3908ee28886fe821313fca934021835206b40d39553056e05ac4798169059e008466f87a105e216f418f8699057208ec084835528e21e5c80b8d590b2a23e445a423b90ae210c41d8845068635641c194d280432194451834302d206a40d3802110e20d5c17f8eaf1a9234dc7748f171c660b443cb823b0f190b3e0638874856f1d3415b86dd2aa606a40b482f1059a21c215bc74d2aa607e40b5816901ff06a407f86db1eb63ae47928f931d2212543d340ff834e0afc37181a7156e00144758b6f1df1031e06380ff059e0c7c0d681a705760ae40b282b703520b3436d874d1056217a167c2b701fe031c1b5831f0a9615540d681a70d76507c0d482cc82cf059c166c551059e0b3475742cf85ae0b3c78b45519eb20b3c75b44b781ea10ea15bc0ff018e0dac18f81ad034e0adc46082b902d6554a15bc31f035206b40d382b7057620ac36f83898352069c77c8b3f1eb50ade15b836b120e15542a586bb034e3bdc3678ee8856f0dac48382b703f60e1c7ad42b78aaa0dac2a586bb03523c8c3678f16855f0d2c2fc844f055d03fe063836f10b60adc063836b10de21c40ca816f018e0d5414383890ea60b4c07f88428713031c1aa946d10c90ade063836d10d103fe143816f28da1d4c1698195106d031e063883f01fe150c2aa869110de0f246ab40ff907e031c19385510a860e2c3828613096e0adc3a680ff0712234a25bc5510a86184c2aa8c7d1096317425b8d4e9097317446b483f818e0c9c0d681a7107e212c1c586df0575212e0638327035a069c423c2b90262309a41fc0c7056e16ee3a6885e871316ec46842b78352069c15b8d4a818f031c43241c58dfe18fc29340ff8352069c5a240c7838a031c0d5801b035a0cf4010839c818f0e240e280ff004238ec0d3823f1df100860098021021a031a0e2c0ff038a554c0d481a7107e49e445d483faaa6004c010885f107e211c0ca80c6907f06a40d3823f107d1dde3bb8dd8908f06a40d38e2d1b7607f471441c5835606b41c4833d032a23ba07fc02d208a03fc0e245879dea3c840fe8dfa8793229c33b88a2838b0d340e283890792212c0ca81a7108605a40d88587108e0be477f484b869a07141e481a70352065442181b1107f3764774877784023b7a29bcee91bda07f478b43c9832a21120e2c3c9038a0d3419f85430aaa0e243bb85370d211dde29b809d0eee3e4229bc537013a216229bc74d0b9e1b4c04e818f10a62154425883b089e14da1e4c1a9034e08640e2c195107d03fe01690451252004c01080f7018e06a40d381c52aa603fc7148e2d1c6607ec42f40ffaaa606a40d3885f120a03fc6f68dd903f637820e2c1c501ee004c00d809e838b15442a186130026008407b80c7069a006c2aa81a70e9a071463485cf0d22063c0b580f512560f245038eef169b53ec7a74a07a35e03eca7d8e32925739d4451492987123e32477c01300360084063839c846f06ac0d6834f046e432c19e4823925223bc33b892a8eef215c42c8677108915761dc848286330d3c00981ab034e00842ae8236848b208c41387770e5a091418c837c923b229c2fc886491e70274aa948d58a3a2352369c8a7033221bc369887511e6247447c491f85ee0c4248ec34106b653ac3cc881d113a42d491288808da721d4381834106ba0e043cb8799103a229c47c889d0a324894369888091e721bc47988f98322216a479c70303520d6c28c953f0f2e406c80b94950dfa04dc34c82f110e20bdc16b8f2c8b0f06a40d6858691c3000425048d58e0614b2456c5cf0e9922ae0cc887490c33aa4753485185f20c0c47d461582aa122a16ec4a709521a6409b82dc8b7b152c0d485550d720bc22a2c91d11d619dc48f40878542021c85844b791f2) (ReplayFast.packedGroup 6 0xd7428884ff038a23420e6c3450399150e3fe87ff202e207499f45318bee23ba279c51d23290a9e75e84911d8106d6153880b036913a62ce86dd0ba1039e2ba85e30041004e00980e68327004c0c944cd8026211a00ac0130029131e00987c48933004c608447d802630921fac013177100de009803687cf004c5da43c9802617fa1e0c0130b7d0e260098588864f004c2c1431980260f9a0abc01302ad0bb6009856685d3004c2b042df8026155a167c0130a610ade00984f283df004c27441d9802607ba0d6c013099906ae00984c68353004c1fa41a780260f020cdc01305d1059e00982de82bb004c0ec40ff8026066a063c013268d0236009815c80d3004c046405b802601a2013c0130fa10086009805a8037009c009c2b7059e06540638013059e06a401081a7105603fc0fc854b0a8606ac00d88e906321b4c36f890f02ce20f42ea89090ca2095446c81b11dde110c48583fb18dd059e01081a9034e11f42c382a30eed031e00981a90042069c41580ff0a8615540d682b9057604c436f868e802706a401081a7105607e42a585430bae0c7c19380c7071206a401081a7105603fc2a18013035a1b7436f93ff05da0afc48688fb02ce161c23683bb166d059e0d4816687130c7c19380c7035200840d3882b01fe07e42a181ab035a0c6436e82ed093223ec41e827b1e2e07544714319835200840d3882b03f2152c2a185d6859f03fc16781a90042069c41581f90a96150c0d68875069e0c642e986dd0dbe0aec1c380c7109a31740b48bd881ff0e24010c1a9034e217c10c816b02d222b42dd80ff10be00840d481a7043205ac1e488ad1156150c2aa86911f22241c4118545098a23da456c9111156217c38788ad0e21244642f80210a96150c0d481a7032a554c18c816902d6086ca7e800101fe0e1c0634907834e3d6ca798e90909f0d040e6426d844e09b21f7cfd7109e3fe41f78e1891f307ec7a348f39f6e3cb40ff8efe91df140c3f648eb931e502c77382051e1d239e28d86ca91bf14442b548ab856e22aa46bc51315b11d3680b901b0a321d340bf456b88aa15aa468c4ff0fd91e2680d9017292a1d369538d5888fb06a40d3853687bb06f48b043b38e3e013e0278486867311f41d993508233046431986050a3e1d3419c80e507b90ce622c827d06721db4460928486731acc1b8913504fe1e2419183370672237a302c4590a3e0f2c01843dd91a604649b386330a3e0f7435988d1033a1c1467c43dd8e9a234c08c93670c66116428f9135094e52f446083dd0c0a235c9af83310646237e11994c508e6160c2e486e491af0cbc19c935e91a7141446a48d188b21db401893408e9b4d9c31981a9270609f41b680e5034e4ffc369819c84eb078c078827c8233173c89085cf023218cc355874d04ea1164614932309e518161b6819c84eb173c319865b0e061c1407293ca8233173c319851f226a234437686f90c0a100411985ed005a1b9c3728e8d0e0a43ec1a9843d03c209d408c833c91a322b422c851f094e0f2c2e785830dc923063b6933281db196c2f0865c81cf03b4073802702ae42da45dc5cf0f030884022821a85c301c4022857d0f01018617282e10679002e0888061001522d614792e4914f00e46c58573034e46dc2cf85d50bae38842ff48a38a760ee244ec7cf101d20263f98808912b014c40191c90f9e48b2448c6ad05220bba446c45b0941222648c94b0878f1b8c00286e8874f093412382e6867f0d6ca3883c70f29064e0b980690c31062e0c68371263208ac13c81eb11220e9c0c58619067a0d3c67589ff03260dc498c822b04f207ac4488ceb067e22245be888d032e2dea446d34b16ea12e45ab488986e24c64115827903d622446f28888867f08ac67589da832708ac675819313b60dc498c822b04f207ac44883a70316186419e833f20e2223467589fb060a20fc46e47eb84ae14368ce842283270dc498c822b04f207ac44883a70316186419e834f19d627fa0c5c37120e218cc1b89319045609e40f58891074e01a40b9833d067e02fc05c80c319d61fac4ed819302ae062c2868a0f1406282c4618a088fd7283c5058a03244a39ac40d409181223bba1d3c8570dda0dc4838822b04f21bac02f856d064e1fac1d3810d179d0e9e1b886eb10ae41c41158279074e4c644468ceb18ba27ea448c37106420a3c14880690fd522361a88b4291131e5ca9f48818d6652f243dc9111c6d1e6e1a0879a8a6b0dc429a46b18dd61ac2124c02b049121c62888b708f130ca43c4486f86e2543a434c02b227510c601584308b7314142dc48658a0a204a42dc64b1901056629081588feb0dac3fa48598a0a49a2403c56f100d10d61958434807315cc01c4857864e223242ac60724e51e4e1a3942a863708fc3c94317862e0c6a3cdc2f70f3514d69c1853489e7147c279485395622bfa2ffc4e90bfd21462b6944690970d2c9e64435867210d2423c7cf23d205d40b983cd1772009c1d790ba908b114422a8b529087147ca45483f9cd61e5a41dc0c327e520de34e8b80846f0a1c56440c7846e031a3d0d02b25bd1afe28883d28d3f0d0461b45bd8046021224cc85111d20bf447343c9835a069c1a882b8856f16f444a83c90da6229c15b887109321afc444850106ae0d140d681a72a4e1fb41c086710f320aec40e835110ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac7fc4beb805651225eec35d04d30d9c1344bd983561184216802497af182c16f84ab08be066c34a85c30dc12f3e22f84aa977b48dc3724bb9a63621525adc459064e21741d68b5a976f01946864bb588a255625d9c6b30cd52ebe22f866e974f390c0124b9d82aa484a5c2c3cd09592e060dc809526092d560a98b5496eb066c1e485c925412dce60084bf17e52dbea8f8bc3175e2efc5b78bbc96e308ac1294b6fa0be41844e74b6788b214246714b558292006a5a9c25304ae15b4929495b85ee256a5a3c59b04412d0ea1b91de803300641e84b378f16006a57fc1ad04fd281e288858a8c8b173c7c743c38b9e1b9c32286e921e60f0ca124809901e10da084c109153d15063f7901b0fae144c27e8540821304240cc8808931f14fc8d643ab8dc60f1c1d586e891df13dc3368464911f0ebc243480982122024535888f068a06441ae88ef13d9223e12f8191111e27b42f88a8492870d6c298480994d604244a18191131e28d2084c10906f22022084ca99033a29ac0848943140e505c57f4a0794d6220c54d410995322024503894302122bfe27f8a1f15fe0ad2084c943166e08e41a2810911a20e043cf87bd0f2e405c2b1863b146a223c28885ff0dfa1bfc33086270c4a0c543004b3786b228d2503c94309fe281a404cb3714d62a645a1894310122bfc31d825f031e14444f68a1f111e17ca404cb4312860024404844b04560d3c542860d0aae09540628633168b4484819801c90130d3c4638009031e13fc4f6906d10112d0e54c89431686144454d856b143d2d0e27f818f1536242c4f64b3f89fe149c83090a8966f2cdc5354a5b94b62a7259bca991286063c27f89ed146a144c3f7901b0fae149c57fc45114f11fa61a88171051205341b9826b25720f043f44ac9841a5222503ca0715352ade0dc821f0dbe0afa397c5130e5e1fba503ca99169628d22fdc7031aed17c628c835b0a62140c1a287ed2a4e0e042fd85f10f2e405c95e92db0b1a19843fcc6290ff214e23f9c6eb21290c563f9853880170c540054723862a1c8a29cc3150a711eb618a87ac8e330c5438c471b862a1c6a4e8c22d02ad263e62089ec925742bc955908492530d3c16c46f78a0219f437b490da3d611740d64793903a53a486184d50f25241e27e82b49187173c7464809920e2a723f2c349118519fe30088090cfd17ce18a834b06d213fc29390a30fae1f6480b881d1ab2016437a86610b1a158c2f987e491af0d1446b490b88aa156a483c829149122a61b4816f05a6035c113926f0d324fb23e2d1fb1bf91b4e0cd87c48c8b173c36986e68b170d741c2912a838b07143e445438a86162c32248a586b2429244fc79710360dfc36a9532912f0da40b7901b202e2d9c3c641c98392495c1d9489385121c82445c34524b60e0c2994819862a14641b4834107021e5c80b86ff0dfa163408488d1038a19cc33d881891070714a9f47838656379216cc70525f907563c1877906ae075416c487d83724b1a43bc5d3004121ce80d87972acd21ae2bd83b490bb1abc3558020907302c42f691a48f8708c40ab478f88b22eda3c3c35d28e644aa2e9c45f26f9136636386f2871b14244834315871a0c5444b4393813653c404a801a872312547e3431591520e4c449850f0722217418a889f09b2115429387d7202e2d646a8886b273a21ca1c9c39110ba0c5444f84d908aa4d9c0c7886b10ee0d643c34391862a227c26c845507260e440b785130f86149a26cc8391216174c449851109b1174e2888315113e0e4c1c8818d10ba05bc1b4878f105a1f6437f912b10d624346bc8882862b21f400084b9097e224c445851f08b2144418a8839031a21746be84cd0fae220c2218526862b229443e84b9112612fc445811910d60d9c288845908a224a42e9831502de21740c790a510ed24a61b38511105a1d4c37e87ef0d322e0c42e48a5914a131443e491d8f6e149a488d31122e9243e1e6802489b30e4c1c8816f24c20da426c490d8c3a03944e9490b831a2172454c4ff11512426250845d0355213638881428f4f01cc84484ae871b213443e87a7110614741c685070002242448384c3111524261c684bd1125241e1fd920708b205d40b988fb02a60f3494248fb811a006c1d7848291df1cdc91e48b1800213363e784cd01c222c21c6c38d114a1c0c85a88ee89b3136447bc4951ab123be3d38882871b064444f838d11de54fc45448ef8f2e1cdc42e48e9877221623d3c19107260e44454850310ba05bc28c87a68e831d04854485f876e0ed40069088871b0e3445444138f2e26c21c6c85f068a0e341c8887d110648942fb84450825238e1ad87ec8eb7137401244d982de0e4c1c884d90eb605fa46cc34511b922b62fb87ec915719d4a934875892a25da42fc50311051e9e3d384d8909b066443b48478a424a12411c34d21c1202e2d4803c8fff06f42e582228fd30a243f480ff24391f461ae822706862e9a100cfb71c3a08047a347c584560c8414782552086012c00d477798b231da369c1b9284917fe28189ce8ba70e441c9878e8b7f01e440145bb9ca633222c4cbfb180e31fc33e8c8a8b0707ec78e4567808e15c48e587cf077515861ae834509fe0dfc36786d524c616522abc60d20b9155627e89ce8a9737f41008f248a8b12542488ebc838b1e7c3de8797202e) (ReplayFast.packedGroup 6 0x25fe27f8a7291b7031458e4735a9661abc5ad46d1875e0fbe062842284d315cc2e841b58a4a067436883ef000205c43e781b5282e116413489a7191e55845da8735098a29c2368c51f07de09a40a79285079a0f2c22c8b83036a14943878adf0a4a09a438783ef12fe06d41ae86d10bda236c262894891b726dc46d91448da3147c0a79285079611645c186bb0a7e4d5c22b8171000219642158433240e034418f832b04b249042438121129213144db86d1131925fe1f7897f03692b7e68f86b501d210cc1e4819b011a194c9fb94b692ff11645c18699000205c43e7941712fd26ae7be8e6f01fa37f24d3c9ab098a269a3f5c5cb0cad0fbe84b8269135e09a40da8617282e149438783ef17be2994228900087df55541f787eb17d213045f847eb868255549bf835907021e6440e87eb132312fc420d05f15011fae54b88291529184e02590f084d3184c30281b508b209a484b8b830f671aac44483c88c2714940ce8975036a09a43f59555282e184c30e87b314ca11448518367097e2efa3d9d5550a220d7485186ff08a21ecc41a46138c1a147c8b388550ca603bc2e4885d0c251fae42087eb130729a44bec4bf14c921060a78d55036a24f442085c9000a26423f5c1b504d2053c6aa85112a3e505c3f589830a4e1f5c80b85950d322e0c373845f0b920f22134c269212d254e225872e91fb24fc497893d08861e3c83f426992a605c400087cf036a254c22c931f0c0a046428f814f15be2e0c94286990d5641ac1e4931d162223f44c5897d132e25742888269050e0be494148fd86ba256c28892bd106a1cb447e837e962355844bf8bb50a222c424bfd5610a224af441988350f7a1cb44c1852692a714940ce895312eb24f425f894092a706d44a9814f12fe0f3430986b30d32505caaa851112ea29942288b118a4e09a467746138c1a053c8898bf30c26309a4bac1b512a6144456f9555162211444ba4b1186ba18341fd8adf206e2c4434c8385870a4af2588c14f17062fcc372845f2a06107a4bfc60d0a3e186c01280ef01d21184389801a92a706d456f897f108324f442089531279272ea9f894a92a7254c25f844307c6272a4bfc1b515be053c6aa94172aaa14444bf8bb516de149c1b387d72146405c30e86fd0d322e0c22f819b0cad25fe3f59417130625fa56fc14f1aaa1b742e489919706117c1e449838a4a112c3bb87c9178925feaaa897587c6213c5b947eb8a2255543cf87bd0a4e273c84f4713818a53743f54565a036405c9ae93e125b506d60da897f0e26149428f8001071a06740a79285079a0f2c22c8b830d324d9c3db956112ea131455389830aca03a4219808d1ffa26447fc83eb07ee18f47e88e191ff626ce023907693232e2c8258486930714fc2a6913f0ba218447fe8ff90c7a3fea4bfc1b516d214940ce800108b2147c0b887cf0f6e053c5c19367250a1a6448c956112eb1edc39a4919800a3fe41f583f71fa23864444880a91d726444a441b58a4a06740da893d11d6113c4a348eb836a24f49b384570f6b12fc4e38b49130515664bf8b491365106e2288c58836b14940ce8c070a3e06d4254845f09e213bc26e84ad0ab2303c3da841b17b11ed628f8bd31a3e412220dcc070a3e06d4254845f095a303c39e85a328c10fbe2288adf098a12fc4278bfe836b14940ce83cd079615646038c0f16d24d9c0da8c2702b21a6420d853f0f9617441dd87b502d60fba20dcc0f079a06d461381590d32147c1fd8001183611849b383cb16d21564603860f0d761ed41478451023e05ac32f8e1908362c4232fc423245a095a2b2cd1f0d7506d69b3817100020f2c2ac8c07181e2da428f80c518461a6424d83b10a7e197c35a85d120d606d420a87b508a22fb47e841b58052185c211922d008e014447587b508a23fec7508eef2002131425f856503691ed64ba8bbb106a2b7c3d9c72d206e0e021d8c0c50796183c1d887b48ab3301c60785250ab2067428f84a909e213bc26e94df1aaa1cf45ec94108e7b13743078613818a46922acc525033a14946078b69180e309400083cd1aaa0fec28f848d26ce309c0ac8c1b0d661aac87f8c5508363174058860f0d321b1420380d30866215401089190ab215f4309808302021cf480b897508a23b6479f93a71f5e3f447fc80670f6525d62888bbb0df9184e1f788eb043e184c59c45598ab216040de954b07de3d9c7c8846d12e931760ac86ab26ce55540688c2906aa18748858695078e428c62cc45514f931566aa83cd184e0564355860f084640bc1dd89190dd1309e0d58b1c984b35540628c230d56183c1d8819d0f6b1ed406843b18c1e0314219842310aa0ec401047b5863e1ed2611c0c50a3e2fcc255845f0c1e469260dc17328e930465f984ab261e117c3074c0f96d23df4606c44b08aa2a22603c52527251c4e292871297f7131425f8a94976f1edc7be4b698a4a1c4239ac51117761cd258ecbb7017a006a452c34111492626117825892b726244ad895893130c0c17e89889207144c4814ab9963a2ae45b6856916d12f960b0815b00352f8e0dc901497bf2f7c5f18c510cfa310a5efd11b17ca19d45ef49b9852a151c0fa49ad86ba1f5c93d87e092a726e425f89ac929f253c25f895297e7137490845eb8bd60082307c60f0c0e00825dbcbb700352b26564820097db)) (q (ReplayFast.packedGroup 6 0x78c140824f018a02f458e8b550eca092c0b6860f162a4582127c22b16e2093c68681bb0496006a140c22b19d60e541b6800900021c141a784170aba173484d828122c115767c790ef01920cf400f923727ad105e1b6822b069e41742bc828187b218420bcc03700020d3c2ae828102f201b40c7950721b2133c07a86c10af240f4129860702ea085c108885d0c2a1b9491b8387067905e6140855d0136025458e81790dba444a0bccbb30502026c2ae8095163a00dc0c7870502d60524230811f051e05cc00086c5091a147c1fd9113071a51fc20b86990db230a430e817908aa1144579944b179105e6aaa8ad111ea05e47288e771cf20fac2af905a91eb55542c988f5159905e60bc90a295a33b54763846d15a12ece140816b0502026c2ae8095163a05242308037069e047c198829304b22dde6aa860e9313095c129860f06622eba140c55d006e0004382828101a6063caad851f071a13ac36e85cd0b8e2e141dd8c110cdf04dc20d95552ae6277c2c9d555169227c2275c18f2ab6541c1a791890446088409a807704e205b45bc8387177a0cf2140c55d006e1c141a784eb0dba0a0406280bd16aa12b488983cd16390a062e385cd0dba1b7c4c4885507f6444c010828108be19bc1488b1d178a015a275c001069e462411182211f1e06f42c980bd048e2d540b683870eca2c7409a81e700fe4a1425684eb17d91d960b987648b27088c0de822123120004382834f1b1e0e1c3e78b770a3e41ac5fd8bd30d5e26222aec0370e0a0d3c2ae85cd0b26085c5d99509184b495412b4bb38aba164c10b85cd006e1c141a7809b184a43d255bc5e322e9164e2ae85cd0dba1b7c292803700020d3c0c78bb3274a556c28f8d8f07720e1c62f8ab70b2644d255bd55b2a0e142c09a8ab702d9317e0dc938520792ade28f955b02aa0594a1a8b55178a2adc2018c5d97fe13da5d9c55d0dba1b7c58f8c5d08b22ecc0b68bf3009247242404bb398ba2c7c2ae85cd0dbe00040b28bb32482121a62ec525006e1c1458f855d0dba1b7c000850b176605b4988804922ae007c28f843d026a018c65d4bb3806e0e1c58f8b29069e05540b28bc5156e086402b8b79048e03245ff80a922b1157601b870500020d3c0c7855d274a541c6c78bb321b240f412982590af20844308861518b3153414a838725712ece6c7818f2a0e3e3c1a79189044209c403b838718b20cf22aec0371f1e31745d9816b02d2157435986d927be50922aec4590dca2fcc343855c976700dc1c3803718ba02541a7816b02d22ecc0dc93b505720a2462a4bb3806e1c1462e834f02d23e3c04a800118c643bca6d801f045a0cf45d986e518be15d48264c6398c614ec0de857928a60cc49a44c6398be21741178c4c98bf1b9498886950a8e44fc45e4c5d9f1e00041a791890446088458f825126d22ca412380c9070e0cf400f8c59977a05b409a888118ab41ac87f84ac977b05540fb8bbc873743cc1cd4c4d8af20964612c0630c22153415b4b5fa63618e255ec6e30dce15bc6124aad955a2d2455e4ad196be06cc5684b858d8201d45c24c258a3e1b9c25383cb0ba915e612c857904a5308e93c94c91e3d303e37186e7262242cca5a4c078fe6183a4c4d13f0c72183c4c44bff89de313419e4bfb8dca15f45ef4b778a3e1acc3728bdf0d2a0f345bb8be911212fc622f8c4d257200825e6c45508962f325f6c85d0cd64ae25f4c15b00ca01825efd3af0dc92f1683586dd0b42528c2564b5f8a22149c3eb901b0fde2d2457e480b88aa112c5af42c18b964c720dac34914e5057e1fb83eb1c0d00de16081b50a4a00dc292819d036a0b040af81b510160b025dfc44916910b061608982977718748514bb98cb619642e1819a939f1374914416182c2056c58e473d8a3e0f240f783cb23290ec69e18e2107621abc1e443b18dc61b9c34485c307910b0616089cf0a4a06d401b89af0a4a06d40ce89cf1772053c18785211c421abc1d884a90e7a06aca0843b1879a0ec46134bb98a4a06740a781b5061e2e0c256845f079a0f2c39e8c26939f14940ce89cf036a202c0af4bb586a248ea4e7c9cf058226ba4cdc9990886266a429c3b50af6214a4e7c1b50a4a06744e7814f176917ae32885c30bd52ed67108d5507922dd43448852939f14940ce93670582115c3db87b50ab10b060da8525139e00dc160484788b2129c03e9134806f142422c803703390b06292819d036a273c5da815f82be11641a88131029e2e0c42385a90d764d5c14682c0806f05c42908bb908b204c40a78b8320de1b2401b8846976b14940ce89cf036a202e0b8845906a204c4399814f21f22e0c9e0884702da0cd44054b73897e2bca0afcd1f07820d44144837302be4b942a781d88d7f115435f4b6f95560bfc53149cf8a4a06744e787e10e5a1f5c80b8b6f16e62ed4a0b953f14792ed63e484bf15012dce5b9851122564d9c5c5c4bf145d2dce25f8a7c96df1f843968b6f1526505c54b87c914652dbe3eb90170a2244ac9b38a32939f55544e74b6997f629dc2608a7e96b72aac2628a80939f14940ce89cf16232a0425f8a96939f2d6c4e78b1096b70d1429081b50a220d742938c3708a22ce49e38a2f0f922c1c3cb830f0ce2405c9d486ff0356502259cca7d097e2a4a588ca75097e2a0a56fc459263d269e4f584bf13cd) (q (ReplayFast.packedGroup 6 0x9be0aa809b04dd1d960b085808cbf0cc411782ef0d6a00822c0c2f105de0a3c0f38b1c83a341ac0e8426985e20bbc109926a84a3207445f424796520884123854720f1091e1c3834f1f1e088c8c490ef0192091c00f9500809300dc1c38015069e13d4024860d29ba197c05e8b5504a209a4137c095157109a6292860d29ba197c05e8b55002a1ffc0b685bd0e7a185c09a86b504dd094630694dd017a2d54128809502d62c7462a92e505820a4c39e4251a9ba02f45aa816d0eca52840dc9189256232fc83588cf0959012601b84f5070e005429282690f96012402094db21de0004919822d0152208c30b9175116a193432781bd0b010126024865104a2088a3e5c269165213d429287cb008205a4a6d800118aa02a416088b58a3e45d4018845f03dd1f2e01b826909ea0e1c3e58b2918aa05b402b92b122211f2e0008037069e14940a48b290a3e16f43e590ef00ca2ffc01847cb9f1e015c8358e5e84d300dc27a8387069e2c7c0b4816b04d250441e582eb0422095c326819b0d6a2442175c2c105d60a441e44269963e026c04a8d8f18aa0b04a0883cb04d20f24326865112224ed410d87cb0cd609223b2c0c5163a315410c802b048e1d920adc15b116909a612b8259037206f4198806517e2047a0e8c1d104d12ae60b588b5163915f628f843b087245cc200857c89eb0054292870a87df47ac1e683cb20d62ae428f843d080613d442885d1056e086c1f782490526006a55cc3cd0796147c55c825704b212940dd833129860192567c387069e45045648ab900824da40b480c921ea12ac11681b917fd2ae66c78ab89593178431c4ab984ae09640dc81bb037a01945f8930084d30884134821880930d3c0aa816d0092455c87a801f037204d2479c221043215cc8e048bfa4fe29fa337c06508f9184e20194da8afb168c31c44c7917e121216fc46100ca2ffa018c50b019243bc8c04015806e0d3c0189493002905e682e861304a900560188037069e4bf400a81790b9e503c2e185c907160cac194818f0a3e0ec41e486ab08be2ebc255921502d2183455c8b1f1efa308c4b04179806200dc00a86e70dd243cc16f86af162615f41e44115a996096200ac031006e0d3c1c5832f0a3e00541c68bb6802b00c401b834f07160cac08a801511e61b9c37490f30d5e183c5898259242a48b40259235017a0c3c8ef8b55003613740b680730049005608a8031006e0d3c1c5832b065205e42638e21037240f480a82b9002a2dda263c03700620d3c0c781792a0e034c1c5832b022a408c28f92fd159204d42e685c72a460eec36084cf2106183c26e86ab0cde12aa0bcc037069e00c408a851f25fa274c30d910b227e131c58981b9159200e44d54115806200dc1a7838b065e0cb419583290a4a063c97e87b70a1605e4a0788f3022905e628f8179274a556ca83857904b2094c81e81350736018c01c952322324d140b64179989a2b3c71081b9202a474c0bc4acf9652147c56485c720f2015c064840309ee10e424e915b181d2b2637386e9073615f4a124ab9a74a556c94749f98dd6183c42b48f990ba0c9c371446d91f211b4237816b1d3923e67e7816b08e23a6247ac4dd234923ce1d5856f0db6175455e883d8796166c2769466901713c45f8463791e618dc10182091dcd08061008ac91c06081479647439dde1d0c10481fb1e6d1d0e7d381ff1e5104567d78f3f022a080c7fc463791f23c3a31ad2191e3d181e37a83491499105e03b806d04410fbe0dd821a872b08ac1a7928d20b90a060c78036822b202c14040918a76479a018c037069e0454048836d07de0e5420b80308abf13c45ff441784561acc0aa911302da06b402494ec806300dc08a80910e0a0d3c1b683ef072a157c20b851f0836537c30382772682519c27680308c0f00744828f1f0ae60b3a2afc4330e85105e01b870500020454048834f06da0fbc1ca8845031e0db4004822b069e147c20b801d26be1db429d86af0c0a16845ef44178a3e034c11584330c6e18d4a6f80210af2105c0b692850eca45ba20bd56b026e55cc4ed43ef84564cec04f804528790e561ca836d163e0fbc35981c702aa444ca00816d009242621f7c39506da08ac694876d082d024608a80370e0a0244069818f2ab651542af841b282a503c1f78f1f120a2d5412785730806487ca33455f908a55ac556855d86d2240a1f7cf1f120a1b742b9921f0959024601b8705022a063c04883ef049e274a1f7c0370e0a04540c78091282a503c00083ef108a0b1c78f43ef806e1c1408a818f01225054a0780010a3e0e344e982c72aaa187478f8ab9097e0fba048c091049e1b743db8281282a503c257c43b1222167c0b485d50ae62412048c7b705025054a078f1f01220114aa6809f082f054ca0843ef959e428a163c51f071a274c30d910b227e01cc25784c707de027a140d561155a1cbc4fc424fa21620f20bcc063056d04560008037069e05e4115836d049e04548278281018a02f45aa81ad08c2147c12584ab059e215442e4281869e413c82e8b710c0e06ec42e9113035904561b6800904561c141a78115165243c40088f8f00ae11f42e681e10bda1844016854d052a0b1a08ac36d04560d3c82e8d8f16e215e4308833d0a9a1784602801d052a0454108814902d9093e1b6822b00020d3c87e83950b4e) (ReplayFast.packedGroup 6 0x2de481e8547052a0e1c1244049809200dc018828121b201b4360903d069e133c4288037069e176c5bc84cf2a0e31643084049843208840dc81bd050200c428f955b006e0d3c2748b850c32012425684a7070e01d416f4049aa0e0d3c03c84cf070e0122018c03100ca01c6038816918a901962be80370f6e14940188281002a0f2c22b85110ab2149c3eb870b070e05a404d851f069e019410b800521ea2b24488406584364ed40de892f101635f2018c0370a4a147c018906b23d22004808843b26364392018c3870002147c1a78219044206f40dd81b9211a13a412886df0b8e15f440583cd09560594243911316aa019401892d684a323cc36940498c6a092200ac049002a2c0c01b4015858200dc00a8483002a0b0435d8049006e0944306851f0c36553458942518d760b0400a8001058d005616086bb0092005401b834f0502106c306858f0cba133c72b862f25fa01e403a85d70a3e14fc2b8904904a2477a20dc58f002a0b042ec8037069e012497e92e31efa080442242c18d76012401b82c11cae0fec1a7838b065a147c1978d1706aa063c3bb80d325fa005420d95551206164c3b442c18d7600dc024834f0eee063ca83955b25fa44c43dc860d05821cf4337845f0f97054c48747b98d7600dc02483fb069e0e2c196851f065e345c1aa841b0f711dde35d803700920d3c1c583290656408c3bb47b9aaaa2eea3bbc51f0c3626ac1e6816902d64b9458e4769aa86240c3eb8ad71e762b32369c1d108751b363db8f3f1db23fe49d387691d411aee02495211ef919ae32d8659087615b41e585d687af0f5c25641b7882206da333c5cb004117862f0859b0f71176e85586c104a5163e02489aa845f08bc9c844f586d61fca1cac2a30b1d012601b834f009208ac004839509ea155c30680c504aa2d1435d80488adf07ac2b78b79067910be6fc90fc872b00dc024836d045600541a785250b7a0e540aa87f3082e1b340bc819b0e150e5601b80490b7a005429286cd02f213d432680eb8c16007403b817900120db4115834f01d6000419e8667072a142c0468d6b090d0e561a7800904560db45ff851f085a13dc217801d072a43c4008866b094d0e5607880eb0a3e00241b6822b069e094c2ed81ad072a2d5412581e523e11b3601b804921fa1aee31984f48c6b493414a441783da105a2edc011037626e20bcc22b069e05e22dec02d1b1e161e2f693688adf0a440f686d285c7147c25684a9174e0b8c2d584f11ea912261b0890285d70cc408f806484a31374258404985d6114429280370092094424180150e1616f428f834f031e556c500848912023c7c945958a8913194432794c704ae4d8c87a42eb8a4a00dc02482510906005438585bd0a3e063c17595932432460c03b9118874f14fc2ed4251809209440b5803702d2063c00a834f28224864039954d013e010412b825317ea0e9c30686511056258417543a78bb220aca2c42eb8a2255ac17585270fb220741d392e916461cbc56043a7962e1cbc55742518a4a18d42de80010092005458f84890896114412883a70c9e397c2cf94c913a648642eb877717ce315c2b786770b0d0e9e28f8ae31e3e240490c940f202205541d384b084a32584ab58b1b16ae274c1b382510a2218748f744898c6a01247a784892b261f2c90c8e5f1ee5122658f86350092005435d864f1cbe167c614917523d6454c2eb90dd0ade12245b446bb809255ac7a780150d763dca31ac049002a176428f8635002a01242ec8f731e9e0a043e5956b155a0bac36689728c6b1edc42286350c351f2e1068df28d770a0436b82ea8907063ca2a42eb96421cbc55f424789fe28f2056c1bb2879012601b8015069e14941c38049015a01b40c781692a0e436436080011b1e40f41298211048e0bc435b82eb0e15091e5ff8246882f1adc17840ad809200dc1c38015069e14940568459031e1c2c3ff85bd082e055445a44178a3e541caad845900020e349d283b91b1e091c0b294350f96121a056c049006e00541a78525015a063c28f870b0c1a133c03c84170c9e46521ebc45f0d7502b60248037070e00541a78525031e4e946c7870b0ffe02b40aa8483082e088485584cf03d22152056c0370a4a0d3c00a83870092063c9d28d8f0e1616f4285851f2ab600041eb8b55286a02b462e48558fe6066a241c6510b8a197c12c43ef97ea40f21ebc7ff2a0e16f41238bf117fe171420b90aa848f147c255890f0cd6316a024c00107ae091c024809b012a2c740b987ce87af091c024803707ae13d41a7816908b20e1c04d816b07de136c09243ef813644d435a86b703360bac10890f487af091c024801507de116404d809502d205ac62a82c10772120c24383d717e616a49ab47cb965e48e21f7c037002a01241f782468c27011c021848287df147c1f7458180de01cc94243ef82d244d48a083ef0c2645d21f7c387069e15f403983cb159e0fba123c049006e0e1c00a834f0a4a091c3e5870b0c1a1ffca6e81610b021ad435b865f0042096442a80bd0c9e05b48a3808c917f147c1c647cb8a4a005402482470e161f2c22c8b1f017a2d5445ec16d121e0232123c049002a1494123870b0ffe055422c88b58a3e009425583cb0d6a0f22123c4f5006e1f2c0008b1f048e2ca4064864f0b8a02a445e47cb801a06ec11195910431)))) (q (q (ReplayFast.packedGroup 6 0x14641ad869d05fe49bc95e80d3105e20d413e87850e5a074c18982da8eef1724305865c8edf2ac484e865c8ed3136c26f92c882fb0d0c0be4765a4321cf6069945a8d77140c35d470185ee0a1c3e846e197a226c236dcfcb07da384a369c8970f2d1b3606e801a8d770d64490463986a218e2354cbcd130119be27f94e88c6b411c1c742b38462006a07fc35102e20dcc14492af29320aec95c91d3056603fc31a466b8eb220cc380465f86620c8c15e463983722dc231ac9d1217d18c6115886e8bb728fc5148c0513f5004e0f088bb002633ac3e18ba88ac342a44a541a983520cec13844d9868a0d742b0889f0f32405c40e84d90b2909a613485328b7b0d5c1ad8ae08b27113c618458f8686286a2c3c4a50dc115f62258b3e8adf18c48a5455d8df200822adc37121c1156606d80df003503ae01580ea8aaf28548548a628a974fa450944eb81ca18cca3c44e981ca18cc33544cf8892112c4c244af83de196224cc443089625ba245c443089626da241ce2110a62ee43178b7488631a34243442fa78607ba20dc4190cad10167bb826584ca399a1e1c935016628421d8ca89089e29d20eac2fd03a90e3630587ea85670acc5f5438b825e223a170c36b1045084610882e086df1bac446435f80562252043c6d7010d0cb600a810885cf08ac67542e38db6233a16fc0f70b790b7610b88a6858f0d8c16e42c186be20da15bc57b0edd09161a1824485030d6c9dc40878412021a138c351093109be06991eb1af907c631786af079607c2134c38324b109461a28a8c849f20b43a98d5925b65254024935c845f13f4518420f86b2083a10ac5f711a1013e05f8257211a013a107c5fd11a1038e0718a72839b0d0c86241b580b640f2078c4ff039901d67108689004100de20288c48063553c0da8696803b4dd40104015806e0d3c018836d071600dc0188525002a007403a40eb845615ba00ec34f0456183412a8557018a1c14319842f035a007432b80f102e610c203ac037006200541b6822b069e01d407581550fe6105c0bcc19b02f218cc87e40eb806e0054018852500ea1c1431990fd01d605e200ac015006e115c018818f125e251c49e844f0ab50746108816c80eb00b42c386188063005401b818f0a2200c428f845700020e3447e4063a0d6018c0124031802a26bc0e88075076200c20e8c015135e00dc0188075069e4bf41e1940f006e0d3c1c5832b002a147c49e83c7097e48544b1821517ad05862cf84a680eb00dc00a80310e0a26ba024c1370c3a1a640698910808701140218bf5232100c603a80310a3e012490c940f02aa4a12024c16100ea00c40e880490a3e00041c6820e83a3058428f801500ea116422b80310c0a2af444488f90dda10041c681d0842b05a407341d187561edc6d38559123211ec4dd4161806200dc1a7838703a20584a0741d18a4a1c2c03a8605006e01240c7851f00620d3c000838d03a21edc36e824f26a6211c26784ae8093005422b80310091083e2ec87b71ff23cfc1018fae83a30054498882b1e3e01142c0809e82c30554a07921905c6517425640e78a963d6a056d415281d01d600a8457128e24f422787b480e313f45df404992be259c4ab8039889e2d22018c0370062063c82a8355002a00e406984570091018e835957e807300e401b8031069e0e2c195902306de0cb400a80010a3e0fec3e78439079a2c7403a9112807300dc1a7803125fa07e4246803900c6026c04a807102d205ac1c5832906564b9400d941125ae02a41e59175221617443664063807200dc1a7803125fa0e2c19681d10a3e1b4c4009011221644fc5af931b00be2d1a01cc037069e00c497e81f9091a0e2c194832b00c602b404a807102d205ac6aa92e500364b5c05491750c7208bc0dc80390d99018e00a87b7006e00c41a7838b2abe156419592fd00c618146268b2920f2086484688ed1c31018e00a955f0f69012649e8947125e113c4814031806e00c4069801508ae063c49e8947125e113c2ae4031806200dc292804900c609bc1a7836b03d2039c359870a81cf1d9406281bb044648ac4c44063809200c4835806323ba51ba031c0490a4a018c5e2870a80c701240188223231206f401b8387069e41ac28f8bd30b4e41e44059516809300c4024826f043208840de81bb09d2058417840498a3e00c401b834f070e018c02483cb17a6168c10740498a4a00dc018834f070e018c02481b9037a147c00080151016063c1c68169095601d634c8457127a24bc1b48b63097e113c4e340498a3e086c03a834f24561c2c36e8989018a025402440638a3e088403180758796166c5e94063844208640de84e9037206ec28f880b0956129c03e8049a2262c72018c281009200dc1a780310a4a0004031807704e2176c5bc82e70422084c38594bd09d501260248037069e00c4292806303d2084410a807501ce45d420194db1849039e11790e480eb14fc88591750806536c12b80e70e161acc3724063806214940aa848b0e1501262928031006e0d3c1b5804900ca13a40aa826900c62442032c5cd0e15012600087b7006201240f381e9006e0d3c1b58281002a088c0de81bb16f22fa432f84f5056e187428884570a4e1f5c80b92db125d01260188219044206f427486a880630a0401b834f0062541c024807704e2133c36085db20f2) (ReplayFast.packedGroup 6 0x25ec516835b12c64ffc399868b0e3e263446181f7212d263638883c716fe1e545e44989918607de42a809d03ee4cb24bdc0ff13bd25ce3598155282a02742e78e55258d259ea278a2a92c72e2c519495f8a26284451c856b1269255e07f909691cb05542d6c6b705e216b4256487186861d223c1c32927890f061b4878281ff0f0407f818f145919b651c8a1111be28f22f4c5472959169e33682948783063c1e080ff148101ee5288a130ad62932030c17100f63c6c2d390e520f217a4030478184361e04a85483b94d212cc535447988f2128235fc1c12ac50f060c680ff031e0f022ffc4b309762a521e0c3c1127629c42ff8a671076005435f483b942e4b9c53945ff878229c42ff801514e21afe25d8a6a8bff24ec50b8a7307f6148c1b3817109fe1afc1a58a6f098229a49d187ad0c5e29ac3fb9291075e20b49449412878324ec539883b002a0d443f48a6b14a6354441987bd10e20f042ff8a6690e329ac2928711079e21c21e0c3c110e312cc534483b86ce144450b822725ce299c4728a53107621c453548e586ce0a24135874519be034c34c81d30dfa40a4133483b89fe1a9c41d8b6290e305c43d689829077114453247f98d3629823fbc1ab1e35154e30e85528d7f17e435f47cf8c5e465231ac947129624cc31a8b588f5b00043e740ff831a03fa352c0c30c1a510441d469786a20f3a08dcab30256046c364462f8c5e0fec1b781ef00d20eb4a094629868650e207fc62901fe198451e40ff81fe18a451d466189fe1362314c0ff0c52198233fc4bb129119864a5845709b22522314c0ff0c520cb433f835909761984853467f89762aaa314c0ff0c5213fc07884d90cc3114453f462986b2553c1c08797202e18a40848871155518a6291814f06b2553c1c0879f0f7a1e5c80b85110b2a1a6489a95550a4e114454045df8d4e2d8a2c6cd51142903fe07f858d0bbe0cb449b8a2908aa0d648538a508bbf03fc2c68a2906f21a5c503458d8b1a0cb400a83510fd2143c31d83790a4a1c441ae83cf2aaa177c1a28c370d49177e4a584550a4e1f5c7428a3c8b1b16344418a3c8b1b553c50345638f2e405c5ac42c986ba19fa07fc0ff126a28f41ae851109fe549c468953f01e2158c3cb8451202e1bfc2ca85df0b1a198431487f711ca1eb207fc2c9065a03fc3fc832d097226323fcc6c504720d64528867f89fe429c22584b30cfd0f3e34590f9124a1ba4371828d295503fe1e782c91296115c1ac832d2a4e25dc25c86710d4e03fc4cc467f868a143c1c0952711a219fc3cb43cf85920cb4287823906b21b141e787f915510f3e287823906b21b141e787f989fe1f24853952711a21e5c22584b30cff405c2b189770dfe1a8433f43cf8ff22c3c1e747f987820f3e2598a968783148c0b8813127fe4e8c34585090f8212141b793c10056309c4849011079e0f22164c2c9126e0b241e046a587021e5c25990171aa226721e0c9331296083c49f894b06b2115ca93867112f60e043cb90170a46144437f85950c3a1a6478d91950dca0f04aa482dd057d0b261648a5101e2114452142c986f2149435287111aba3d6caa788990f2e405c1ac85950d321d141648bad09fe52fca9342c9844e1e341648a5e8d4b1a9408487f90a220d64aa79561113242943cb844b202e35442ca86990e8a295a3fcc6a50a220d64aa788990f2e405c6a886ff0b2a12cc30e86990e8a285444c82270f2e1de41ac8523232a459c06980ef04ce200c0e98e8d28d22962352c51106b214840a7954f11321e5c80b86ff0b2a187434c8b83226a2fcc2779555214a5484710814f02e2355478d806907822f6494f91a48aa7034c78d437b8a220d5c1a284ff228a0dec28b85530ac61e5c2ef90170b2a198435287f88a1b030c306850d1075072e11c8f8d03965452490d3b11bc9246e14383470f32246c3bf82a891f7142447d491b8f2e1e643c6881d290919560e58dd10ca908161028e5892333fdc1b7860e91fb263c232431b869250c214dc14729ad0a6611385f905360a6418d924491e70dc46f248ed8606282214dd2d10536447412142098412377478682051dc9233e3c9879880ef01dc21d46db802200340b1433d86a60cf2104c20903fe082c6f442099e8607f470d42038db6080c10481fb1e81080e78582031dc51b6e7d88efd03fe3caa0afc8cf02be1b6a467c3e507e20fcc70448cd9c260f7c70648c580a20ee245dc5891f7922d6116801a8963147c5aa84b0915f0f240f788cc81030c3c040809300b5020605c830f16aa503c040805a914f0274a604783a0361e0c3a6935d03ce034c1fa8d0d0035225e319891a912b22bc067808d27b9022e190808a851f0a3c09492988eab04fc3aa922e90731b4c1854241a56a20e4120477d8efa4452447c22706164d6495a488da9aa469a437c7e315310ea61948331051a0ea241fc09d0b9e4cba209c83f06fd0b0617b828706820b042094855813a4732428c0e1003521163b68e430a3e23045d3483786ba53ba411d09b1ca506d618781b48f070cc43c1480b8b9a06f4111480195760bf457247eb8b124bda3e9c093003506d611581b48103038404047d1824e04b400d41b5970206d21f7c1b907dd08b611692c48f87008420087d28f73188c47841158b86066c08a443d8b7e10f23dac505090919ae335922e8627)) (q (ReplayFast.packedGroup 6 0x46ec02a81870d1656720c3c14b1a8208cc066878b05da46eca0281bf17ea4d9c07983750e3e2bec141414ba80a052c32f94868297063c6a0816904fa052ca02936701e6149411982010c12142c34486830d620b3c0c3840100420acc401843a85671b9c2d4843a84fb14940118710840308cc0668d4126ce50143c5816905da080415f83b30d9908069b3940501e60dd436684fb04022fd497082828403063c9b386cd09f604242878d41029603cc292870f04fa1db4401820112c21afa13ece430bba5572119c18f06ea05c429282b301e63504a0293c70e2208cc9fa86d3059e1a0c87982bf0cbe46ec4348278846735040a58145278e50140798375290e09f41988323046208cc5fa865f29363984a1f842285670acc9b394050d7a1b4c38f82bf03820b3c4e186cc8e3f4d9c27d86cc8da7148c9cf43d989fe2aaa159c37507b203cc6a081450296521c19182b287b30dd40798d4126ce50149e3814502960f6413e8d29001e0cc41918bf529361c7c9df88fb0d991afeab586bf0a4d1b362ff81088d7f1f8439689fd13fe27dc1b1947088833ae424a8f9286f754fc1bd8d450f2d093e127838e875f0fec0d683cb0a3e0b3c2204133a89e296205dc23101b60ffc05d80ae81330fd400d83af0266026402a46a5953e48bc53144e78eda2122217c3f50845030627384db018210ba316ced909263f9a2b7c0992ae915861988323137e4dea159cd2904fa0cc4a4c427d856634a202fc34d0ade09f4034855704f209fc316805f0d1a0704a5c455786621afc21a427d869a193c92f827d066208cc2d089bf004113ee3468685059d061e0b88186825704ac00d43d787ae12a2266c34d29250f661ec943e886f08ac1a88884885f043c023842084772bf41c78ac682ff0d641858875276d02060408049032a0422024c081085e065407f86a9086e005427e8953126613f44a983650a26133480d9017030205fc6ac80490475133640d8560886f065400a8436849f20741274437925e277497389f4885f02040ca84cd0d5210dc04080ff085e558449f95210e5d10be19d8015085e2da2266c081032a10dc35484cd2ac213ec4de87b7169113ee606872e899b1aa421b833b2aaa2ce400a84cd0c6913064a584cd1551122e1fd851f232a22e41e58069234910de04086a901fe10da234d221004110de21b819508d1120e04b87d280732c3401c8af488d327a400a8469085f1c149e18b671c42147c21781ef2ab650cc8ca83bb079601a4211446996ce13ec4a78b4b16e62bf221bc9e9067648fa204c94d13e108562e786e8810303fc0408a6b042a27b454f87c7088629e210ac081086e2a12040c437042a1aa407f84c10d4a120c36680812a9e122c4b98b0f049e1b4c40e954f0a2605bc27e8557143a289c4d686f5280e149c204846915d91b4e11386bb06161b4c531448b89fa254c49984fd0d76122c15a46cd841e02060408014841f083c4fa46a5890613f44f28953127619bc040c87d161e25cc18780808cdf093c40e80e28907299c18789e90d9a25cc587866f10fa02062418023012e024c04088b48cdf09442b1ca1b14ae089c41c44c18ac61a9435482150a4a1304387873109fa0d945558d670cde17b432c861d2146110c53f473189fa13645ad44c18ac61a943548365086e0944260878f2479130639884c1097e315a398cc71098a314a366c513002a163c56c893e8d4b10dc533852514ca1c3c2218f7c8ac703fc21b886713ea2be426c89f2841f083c4ee4437842a158c352810907f61cc434585090f82046c6738ce309e218bc21b916700f21b32398ca8f097e29e2352c5630d4a0ec454f84d915391a965358563842a1a94354873106ca259c28f895f0ac6553c2b2923c92cf0854352898312bf388445887ad0c0a00544af4957814a006a398c0ff13da03fc3988b6712ad257e034935a92af03fc4d3473193da1a9619d8b688b2713fc4fa45638d4a0cb210ac215153608545358883153d0ec627f8a9e842b08541d88563161e2ce22b1c0ff0d520ec453789f107f6144c1ac85630f2e406c80b818101a61cc48ba45638f922aa21d8c2150d5203fc2c9856312ae2c3c1d8895f089209421d8d5610e9211241d8495faa3e2d224abc35912bd158e2b1851316ce255c25f90370b15255e53b844f0f8e2a5a2b1c5630f9227d24a6c9dd071e27d227dc4ff09f62c022c9c6a9129a30fc2c98b48929b1aa44ab88b1188a25f401c8c328f7317e41a587b8899b11543974215842a4dcc54e42158d5225344ab8963042a2aa43308aa6842b0d942668967098a2d6c10a8a7492cf2a2c10a8aaa899b00042668b6892c729c42628a648b2711242c9494d81fe1aa44ab89e5129a27c219dc7ad067622fa4a6c359129a257e4f4821513e925361ac89f313ea13fc3ca88d1115627742f68ff713d5219e07f89e48d5328a40e1d37f01fe070c0ca89df0d520cb41a684b3131e259a399c28921f11aa651e86a90e66277a3c1c34d0f0643e2399c513032a18ec49a8a1110ce17cc2288a2e8d5328f4399819512bd133e26786a88e6728f45618ad50a2215ac0ca894c885f388421789d283874dfc4b183511716070c4c78a2a83874dfc4b1897b17160b144b38a35146604c49ff873316ce4f040e183b8931f0a2487c8a32931b12cc1964963947a13fc9bf80ff0a4a) (q (ReplayFast.packedGroup 6 0x61e97d893082a33544529413f9aa228fa08dcd510706247a082c2f7060a298206fcaa908aa252a067c4510886254205dc04d18c100e635387f8803f00e40678297003e03fc2c9409993ca1e1c4f84039827e033c14b8099003e020407f8039020a04ca01cc297003e02040e180ff019e02ec06f84b901321494388811b0d161b8c34c8ae912ee00e209fc297003e03fc06f9096826712cc4f540df832a037a08dc48d09661314580823b0bf2188c1b3834b0a85037e14b801f0176033c04c80810a1e03fc06f87830045037e14b801f010212cc06780ff13d502ee06782970175033e14b801f0102033c25c907c819f033c14b801f0386020428780df09722a040bf8a64820b262430440df819e0a5c04c801f0102070c1a680df05120dac87c84b3032a2a5c4a0834b1151037e04c8297003e020425980df0f0604ca06fc297003e0204259834d019e02640e1813327fe43e40d78285032a089c1b2816f09820d2c38b878d0ea61dcc917924b10962682067c0cf052e007c0e18099010203fc29280df097212cc082811b143904165ca8b9f038a2e6a06fc289052e026400f8081069a43e408240cf81320a5c00f808101fe149406f80cf099a046e30488c303ee0672067c0df052e026400f80810386149438884cd019e1a2c304815120c61b8a06fc297003e026404080df0f06133206fc297003e02040e18195019f513c4b6944d172102ee00f80ff13b9026614b801f0466020202fc7e10e5a0c2c4f2405586164d64314401f80aa061c098801f01761a2c67386091632017c0ca80db13ca27742c989f513c60d5c3ca92c913e1017e02a81870176017c00f81090132182429788c30d3227944bb89f4813301540c380bb00be0424287801f013102ee00f8282815f164c26c89f481332774011c9f513e215ac497401f830e015401180990d161824161815102d2036c057805f02c6007c08d80cf268502be098868b0cbe037c0f1929504f20ca487c4099830e008c098823106b6026406d80af017613fc1009526813308c404c826904fe2a745308a0d05fa04fa134c09904f608c40c3813108b209a427f827f14c2283417e8517125a19c43648a8a84ff08c413d866104d30d0c555826914c50266118827b030e008c04c827f0ac22a7213fc187004608c413d809901760d0c1ad889f2036404c09b815081772aac25d8a9e81330d0c1ad8513061e054409b815320260a043a9901b103a2dbc44f90a9151602ec04c427b8462289415984d9144d02be17680ae82a3027499640af861e04c4144837102a205545ce8417273205b435a868d021a025c08584350042006c13f85e7015d08c60118213832a258a06dc28903c253c40a894f90036036c1188cea8047149402a8187004618240ce93ff038204c4345865f05860d341b690f9051a0a2c27d405f96ce2c3a011c0550a4a067402f81090046084c27f8893289e298a109c48906da0d3402f81091c9e008c0c381310976155c40d8aab00b20d2c33886f527fa0af432f85ed03820a340b38657042609ea02fc0550a4a067401182ed030e11642448131069a0db4a49867f09f213fc1ec9561090a298c34e868524de034c02f467f830e1164727813116b619fc40d80590ce24ff424386c9211919fe3c781868aaf04c41b6834d202e406c646855103ca155a2eed5611239155e2ab86850cbd158625c8a7e89f70b3c57f44cd8966513c5c644c595fa12cc5824469a89e294a176c37105d9061e1bd8055134e2c445b481870a5e55541a584c514d229dc25c8a8f1c420ecc52c937102fa016437a8469150513161a5818716d2555425984bf098a29e471083b314aa4dc40be80590dea29d4234c6710bda44842e785c90b8615840b38468898b14bc53241879622061caaa84cd032a13141ad8795167113362898947055e24f2262c83b049e29ba0c3c18716d1122602a85250e1613340ce4187830e0dee50e8323897e28620c3c187064614bc58885130ad62ce2191c51301ee555412f8323091215ac1bd8a93076612cc0844489955229cc22a82b486f7144c2b58a6f11360dec52f432381ee097c31d8489021212cc54b888714d20dec9f48a5906461e5a244d555098a29cc1a18ab509111316289857d130612269f487970a3e0ad4228856514e90c8e14488f2830f01544ee832300aa061c29789f511be27c20c3c0f7030d0ece3598b9c8647015491f42ed83c244da082c4b31439008e011810513b209f626289b6820b2da4098802304fa04249cc867100aa0414497845700b21e3c40d427d804619fa082c02312f213144b7402396d204c401181050506144c0c3834d04fa4e64a478671066a0bb40848b5b09fe15f402c88250f7a149c22888bf14e90bb625d83d91556016440d87a314c10a0e02a89f3098a279a082cb690262008c0418283030e0d341b6827d20764e64a47833106660acc27d82ed021211643d6851f019a16043c5801b0c26137c94b80d3020a131422884891725041615985131732112c08242ed89762892159c4ff144d0a0e02a8acb098a2b1213ec34d00460a24a484233897212ec53f42018ce24e6209fc50f027e0a0425d958c8047149402a880d030e0db464981870a4a01544068022830f149402a819c829726fc2eb40238046524a02ac18d273a08cc066814b1a8250143c5816905da) (ReplayFast.packedGroup 6 0x144c2b5872f0be505fe25984bb18e1051e9b8905e81c719f4583405f8c5e243445c405580aa001c84b405580be038c0a3800700be279400f8a41142e0d1c02a80d326ba1d4c3ac8775103a20cc96d861d01ca28b40bf89ff12fe29cc41486f520be29c42f68a69027648120bfc227068e06c4a1c8243016217b49028a7320be29a20a3c00700be279450b805514de034c9ae87570ef603941368a2c8133051c147405f800e14940ce817f000e02644f4805501ca017a04cc007212e02640bfc51300aa034c1ad818120361e5c00f94eb0a95026602a8099000e039411d89a681331444003805513ba026407289de80ab001c2928055033904fe143831d245d015602a813f01c70614533817f01c6054440d417f8cde29aa09fc13f00aa0cec53584b914c9017e10789de80ab07dc100817f027e017c13d84fd04fe0a0c1a0828b061601543a487970466110c146c78f14f10a2e141834109fa09f450c4055868213f43a4844300aa06bc0d892c714010a0e27e801f1486284c221887084ff13f43548a2f068209f6221874884f7163c1ae8a1b1462158c1858797202e165496d86990c3a52f421d880f0e99017e100800702fe09ec57c89e713ba277c221805f2a8509ee00389e88483558454684d9151508060fb817f027e149444b8633087647ac614880f023245d420188950e1e048c2744187830e1aa20bfc13f040209ec19d851306ba142400f803104fa090425c8a1902fe2a02120c16f003e2a7c1d88a1f1492359c113830b0de61e5c3cc878d0eea0a74120427d945e12e451a427b840207dc09f823b8a12001c00f89e113ba277c1a0822706161e5c3cc90170eea0cec2ca824113da1a6c0d781b113e64b1c4ed420183ee225c319884315f507de10081f7142e29bc2898a73055e2992100c18503ef04fc0fb823b040228e4511830b0f2e09e680d9013202e1e3c2ca84951535080611d81f7040204fa065c17501950806289801f0402284c50883410b1508069f487970686144c100858b0f1e28d2100d3e90f2e406c8099017040109a63c78796847708ec0fb801f149a226c12f8819155108ee12f81f7027e007c11d8a1310c62064513423ba7d21e5c3cc901b202e2074809838f0f1e165424a8a9e840312542ca41f786ba001c00f89e106820e043cc881d0811061e51a87e3147504fe09f818714d1076609d8122830f12fc09f8a64830b001c4f24151a036405c47b9494828b0c0ca7f405580aa103c447413f86f604fc1ad8513028a4fa43cb901b202e404c2ca86ff026e125434c861d12222a3a0a2c13f028a12cc1ad851327d21e5c3cc901b202e2074809905f026e165437f86990c3a244454f4145803e291c25f8a42827f001c4d3413ba58e173c20d4123813a043a08bc13502e6045a081c4951d6503ce84889488197142427b83ff11f5001e0c780cb000e06340fb81090a42053c89a936701fe03cca9095610d32144429389a516c61f641b38bdd103a2f0c35992e914e103ce06581f7000e06340848521029e44d4ab0936701fe1a6407981030d6626d449d84d904f9040e2888bdd13361bf441a872d123e24ea079c0cb03ee001c0c681090a42053c89a86992ac2269449d40cb800e06340fb81710f5a0422030c50902e214840a78459095244d439a86ed07fa456a003c00700c2032c079844b143503ce0c6849912e1032e0c7800700c254840c68007127e24ec4a590a91036405c6a88939273a1aec49a406180c2001c50d84fd031e007c509884f142d01860c780070a1e0184ab080cb0afa0ad453340cb856a29ca003c00701e6032c2288a18819708040788a26800f063c07980070206032c2288a6508a2143c246835d023651c43cb90170b2a1bfc34c861d14aa0534178852307f62022081c1f70a1e040c27f82b50a4e1f5c3ec9017103a054402c814d06e619c4147838b03b1040e25c8a8081e7001c065818f031a115c0fb81711276046c49c894b029a0a3c291862f0fee2c1c338838a81974f1c07f4061803e063428784570a4e1f8439687d7202e018449d80cb134a0c2c2a4814d0d32061c49a406188ae0ad44c54007831e01840038c0d01e62a24511890714dd03ce0038061181a063c287818d003e03cc6bc80710fae1f6c3f090170e7e1cb4065826b273a034c1e1810281e7286c5228a67068e046c2c58a57273a28c2030c007031a007c0c78457126e251c49f893b0892213a003c18f000e143c0c6801f0a4a00c4388806101e629bc52f8aa9029a21d475c40f381e6285c2b58a7281e7162c441866d01cf4e745314061927218d49ce8934800f001c00f818f027e12ec08d8a7080773b5c2498fe4800f0b1420381f708ce05c400f8525031e148c1fd813f01e61c441a98d610972051423d84791ece3a441d2803b0f561ebc83387390246001c09d8eb9030a05a40308dfd01ce461a0a2cd6102e2148c1b7848d07163e44484814508824fec36185a917a505160b28f5b054a3a42079c1710a460dbc0c7837501e63504a028145052a1c441a9823b0d0e0b3c8b3423b890e322437483ab075a171c2394231875a0e2209fc2c5142604fc520836328e508060c78a1683ef07dc0c68a1d1282063c5348a7708a2555415a41f783ee063c4c141f783ee03fc1ae834107021e6440e899083ef063425993670211032e2c680cb02a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa44c287e5130101c649f8071048109e649a89d700e22702136c9e512761504533426584c6042425985271352112c61c4263802a0152129c22b069e417430c8c0684832a244a38a390a8227c211dc32d00a9084e2d082f0841f173c9dd40398072296a0eccd8123be106484141c584c6071209fc16f027d071614383610ea9070e19082b0830f061c51641b5a036405c3c4935d0eca4b6a0c0c3692036405c3c4818125b6203c39e413b81ca08ac97f863303b102be17b8b4080930654057818d13ca0da428880550092083c532811314ce110c293890321461f5c069861d087647ac09d889704ca28b209dd4011afa203a057c055009202bc08995610172070c1158633112e039497f843b06520dc403f880f09d606d409180bf0276016c5aa8a7f25ca12fc0948a948387084c1ad80550092044c057818d0476070c02a8049022609041298345206e294422181c5161e4ef454b42538e92110c5218081161e090e2598a7684830154024811306820904121809d258e173c42a87ff211a074c0af8a2f1ace53a4a0385ed0ce222bc37286990d5a1e6c52a4243868209042898749088628bc5008d670606076c82f82810f2e29dc43a828c848309f4540423b822629fc54584430e9208b61a28aaa842701540248113031a084c4fa41d986e213ac96381b903b1084e0c689e713d2110c07840af815e1b1410940af80920154057820f82265582057c05500920634057820f045a097c1158633112e039497f843b06e2203c27581f9036a0c4c2ed422d831a02bc10784bb09b20204528420f86b61b14465822d041e1e5a116c4bb26e5083e3c78b6883b70d0495d41c5961e214a0e1c25114ea27a41c084b9097e1e5c542878f150501260ca8048815702e44284049809229bc292871114ca113c7be4049815606344f880491552070c51c8d6720be2a4c13c87970f91070e27f8513068201540e18527038a2a242218a7c838b015411580c301ca043c04e8093012e05ac0b48b1d1672117408f8099065250b20e1c7d7135a1d4452f40ab80aa012405581c32ac2030c30c955509fe1eb454084b90761070e0e1844f11062a020e1c3410e9102ae0c6820e809302ac52681c5010201240e141c581562aa427f81c509b22a9a0e2c0ab00aa29340d48a5f045a2aa41a284ff0a4a1c44a2793711536501c0da86710755070e55484ff00aa0d44292871109b22a9c25983cf152502ae1168513038613f42248d790fb2207440b8a5101562d2435440ab8a2635e43ec881d102e1f5c27e844900aa405c80d8ae701a602ac3a885510c3a1a940da88448387070c4418a50838708b40e186a9009201541a8835b0a4a1c440e28131079e09040618ff707de17b44688a0f15560c243d041c5838a076a0e1c24300aa070c11583510482030c82185790c32094c015855b01ca08ec1d4810f059e024c0b58169116e2c72121c5250e22015412188831519090e0d4822b06a2030c11d8579207a0b3c34183aa8477039411580c3207a51e2116c18d13e2083e44189f48197032c47d420186e24bd205ac5c90169016629180588393143434941c3817e10da024c48d0091008e11c802281030a5c040411d823a169a0aec297038502e605c822c819f011c817847500e6031c2bd84a1077102de0b88bd8816b193c2f5407b8a0222aa02cc1711211000e05b8003016901560118055000e016410780cf02ba2774289807b144e007c50989330692112c29387d9103a20a43798a250ce21c140c2c3c71431033e0038023003e2774289815d019e289a0aec02300b2286a067ca130fca288a03dc4fd14350166100820f04da008c25c8a188047083c01185130402033c0c2893d0afa29d402c8a7f097609b202cc18500aa080406780230a26083c49e857d14ea13fc03d801f0e0a07242e786e721e61ba487d88890ce216ac02c80691036057480d87ef145d07263828a4314020724a8a4185819e13fc10780230a260804003801f047603b43ec881d04f6114412188291142061213dc9371052252211dc0cf09fe01ec10780230a2601541008705078e19c402c88250f7a03b62938451088612e4136893e819f2a045ad801f00aa080403d8705078e033c2e786e721f616ac0768326819f294450792572a2901ee10780230a2601ec11d80cf00f5037e43d8eee80f701541008023041e01ec00f8a51068e252c55480010a26513451e836d2586298c5c7944f0fae042445f85dc80f7083c011851300f6037c11dca7d0ad624f206fc07b019f13fc10780230a260abc4a3889b047501ee03d820f0402007c50780df0392245a03dc20f00f6008e00389e7003e001c10789e10046164c4fa8829019e2092011c00713e6001c4f3800700aa083c01185930e0a0f1c33880cf104a01644fa40cf8402001c2c987bd0a22149c06784b904db0cec084420184da080450e426d86460806100820f000e25044f59555152e221c0c2845114ed01ee289801f00f5008e10780070a22008a127cb4b13bd08065b48007097e12cc02a820f003e0804382810913ce093c136901b202e52546ac81370d321b8c37385c90d2a19948cc426d90362102127c01f1485080625f84b30212279c1008a7c8487294449b8a4310da278411dc451030901ee03d8936841f065402a4201849e2a02099c13313d907de24a926e830b) (ReplayFast.packedGroup 6 0x206a09cc00314f500260018197154200240cb813902a2065c099815d022607240a2415d80062a1a0a8c003258e2a1c284811303b105160018a09028a288209ec0031812021411b8c2a809f06d43cb40098006101c0cb813914962a645528aa10682140c0c6811b13de297409e8a370d76359c51086f329d219c42f6800301722a6408d8a5d027a28dc04c85150302013c3cb801b03b60024504413d80060d741a0883f11da104a09cc003032e04cc551800310dd04ce0018a4a81ff000c5c48bab20be2e92076c0ed1b463ecc367900481db19c43638da30daa3ed2073c003172e313c61d92e7178103660018617117503567a88f4b07d6000c7a88f4b1d161efc23784c880ef41ac03b9078811f023c5b686771659023e33a86791669021600194e2803f000c4c9801f13a901ae00187ea80ab0d5c02a40598a3a13da02ac34906fa16c426a891a809317f405982452151008e0018084803f417c4e24015837a0e6a004c09503ce4732001c0030046007c02a94170046007c076850f04720a5c02c835d011e13fc26c8345001230dc16440098a4a008c00f80030012023c388805909fe1364024801501da0d444a483cf00d5023e011801f00920054076800300120d4429284b309761c4454b83cf1555016606a84ff0046007c001822b0092005402a8375011e03b40048a5314de016449d40d58046007c001800914e5023e1a887e912d605343a28c15199101560118049003e000c00490968047012406a800300aa03b40478023069e231c25d8a4e8047023c49b80d501da008c31d8a4114a212ec16440d5811e036402a8003031e035427f8937149a242c4f040d981aa023c526888314810356528808f809203b425c8055011e000c06a80d9150213fc073834f118e063c49e8a7d1216279a073ca8100aa03b4001893d01ce299408d8a550132183431986d10a69039e27f8a65026629f206cc0ed0972090a06ac0ed0972143c02a808f0006558406a893d01b20d3c463818f181a149c3eb815113d21f944f840d981da12e449e956114ca548442740d581da000c546894b0aaa1f5c80b81511aa2039c4fa408f846603b202cc3630d4e11545b1403f87f64562003c22b06e21fcc0b3822b06e21fcc82981ed01d6066c12a400381da00fc04781390006148c0b880d9000e016406a822f091a04e400180ff145a28c40c38a3d0236112c51589a507c609ac34c85cf119203c2047c0ed01aa023a09cc03f01b2000c06a80ff027228f451c84ff026504e606a8a2c826714441ae869e81db012411d40d981aa012449a40d5807e035407b83670a22000c07f802300aa0cb406c84ff169603b403888a5160e1fb44bb879708a2112c339867b0d46405c37f86250c021fc443c871881db035406c80550006148c0b881331306016427f80ec8267000c07f80f700aa0cb406c84bb14e212cc53484ff169629bc1a48367052e299c225855516c61f6434c86a7103a294c379837304d6053404c88910ce20bbc0d586e506420cc4322811481b303dc02a80150006148c1b3851101fe036453983410b1601c43cb90170dfe18745548f1b232a03bc40191f881e3053417840ed969629ba06cc00301fe29cc038879f0f7a155454640598c1a18bc3688f1b0002016206ac04900aa0cb425c893c807f063c001c049000600fc4ef4003807e000c02a832d002a035425d80d901da03c4099860d13e64814382865d0d2e2c4c6bb94c882670d9c4f289e708a2429a078c36709fe015419684bb13e603c449489e913c6112c2ef40f193d209b422580f081db00fc49740d980aa005409940d593ea00fe02a832d007e12e4517403f807e015419680030972513c54088d7046629544948a64807f00fc02a832d289e115c00a8513127224f407681810fad00fe01f808f047500fe4ba800301aa1fbc3ac88330a260d9437f861d007e0154196860d152e036432c87050bfd036646b8a6881ab263402a408187f6147c00094e5091500fe1318109289e547c28987ef0a8200fc80d805509661e5c3eb8c73183a1f244948264807f15040bf4003807e000c4f8403f807e000c2c9824e80e30d0444c403f925e000e001801f06a20574040836500e203543f78759106612e4a279291007e2a9c87c8289183103564a3807180060574a268081003e0d44038944f097624e4399894880e30204035c4b31281000e0358a390476000c0358071080e091c0118455289e0da4354851302de149c5b189030d3e428c3eb80d50c3e406ca4a84970f761c9c1148a3d145628b41a4836b1241023e2598a3280d7000ca26806b09fe2aa2035c0030fde1d6441992db01ae49bca26875300e21cbc22886250c4e008c02a832d0d422fbc40e8365080e05bc26083490de6181c0d1806a807f12cc5494003926a24dc11d8071080e252c4a384ff09660d241b2851302de44ac31187b9169220b44178833202e06cc478844f092a124c247881d034604f409c81f70bea17bc32187910de603641fc87710ce61ce439d87230f5214e400183a30b3209840eb8717011e0a7c14e803e80e3144c13180710482133c51e84ff0212149c0a887d68483098c3f7854101ae1d4c3ac881d1066090427f856902121cbc5fc892324de4b6c1a480230d421a8c31286f30dea01ae33d831500d509062a0944d18f101c6289827900e2)) (q (ReplayFast.packedGroup 6 0x55ca6b801a825301348e4407b80f627740c8822e80f7218c1178199142e04a4513812d00f617c450d407b845e066450b807b144a27dc168887e825b146403d8a25045e066450b8a2711162854aa7812914220da44498413060a284a094c22f0332285c09689331882289a03dc22f00f61c1c50b835b0e06288caa78a270a620e041688a1a80f708bc03d8a250252285c1ad8813144e13e4a938671030904b60cb822e80f708bc4328129142e0d6c50e807b144d04a60cc822e824f141c5a190ae822751ec8998814821b141c8ef40e586ca035c3be924a81b70e745bc8337064a00b42f69364817f134c94940b9869e4f8a055c229000a04cc18281e6812720c45834077838221da035c27b045e054435d822880c701a4217405b8ae215dc32e40058046076a001c1950452016c002818d00060d7413d81e704aa20c41a28519111609b4031815101b6104a031c519111609b41a28d67059249940fb405b800a063400182c306ba09ec0ae8255106222b40e2813b10fa05440ec87c90f2e06d4a06812c800b0654114827b01720654004806b000a05fc0ca8009000a0d140018831031a02e4061813702aa2d54145828f017e0dfc08787970f32034c80d881d02f6501c1268677049500161a281950012147c055818d017204ec1ae81f1000a1164440807700c6030c072813716aa0a7405f837f021e1e5c069901b02f609f412781d5046d001605581950012000c285805b000a06341ae834501720f240cd85c90cae187404986990db21acc37d88350e5a0ac446e829d00ee202a049c5c922261b94241857b0125016e28f80b90dd61aac22f94df22261f2c241805b0326044a002c0ab00061ddc08680010ede04e41cd850b139a0f1c00283cd0d2a444c03b819308be016c089c42d021d04363bb860511f215341e440e58172027402b8b55018502ae0e28003015605742fb827a8157065400180aa8187116445e40ab84520d7413d88310fd9025e12381bb03ae4e24131405d8bb201747c3409382be04e203bc0b900d7120c04b8b5508c2025c049816b021a4b9417581270642229c12c40038172000c04b848300d60a4c03b8b5502d64b9203bc0b9000601ac0618113012e0274055853f039e01dc049854707a2039203bc483012602742a3853f0baa025c26d9083077602640fa882b03b101ae061806b0c1e318403b406b8172000c241809d012e02ac061853b039e01ac84183bb0252117445981278642518a035c003012e024c1fd80b909ba01ac0939133021630a2093c00309b60396085861a80d70f2c25885a328cd000e05580c3021e0654072813f0a3e000c03b812700d501de06186191232183c03b412787f614ec30286af07961a5403b94670bc21b92035c1130e2a22c4035407781860b9c21140038156030c0ca813f0a3e044c30c836f00061c5403540038156030c0ca810f01ca04fc375861908be00fc27c85470a3e06341148003022602e435584a717e610cc0aa8b5500ee1c4c02b85ed26a63c7c11940e1832a04fa055c0c301560d440de80e100a65192070c1950172030c09380e101ca02ac1a886190b82006c15c818d245a3fdc04c8377049106f605c80c3024e0394189819502260634114800307f6108c21085ed09f21c447b38dfd1efa1fb41f481bc862702e4061810b024d04b69c4826c824f043c0b48483061e54dc55984dd20221e9c84140ab817204b409384830156043a184c34525450bb68cd81d884671fb411942e7a45a2d72164c3512a52249206dc2ff061209b406d81d88587065411442b5a0be07da0e8c1550c2a0ecc0e8941485630a2c127837f123e0ac465d824c8567011c1dd427f8dae09fa0dbc23f036d000e00193948563000c40042af80062132152c0030b110a7e00185b680bb000c02e41438006050a14ec00316610a5600194f6851f000c5ed428d80062ec2145c00326990a0e001930284ff000c268427d80062b4a13dc003154909e600184ca84db000c52e42658006307a131c003182d09860018a9884ab000c4f7424f80062b92126c00315b9092e0018b08848f000c61a424580062fda121c003180509060018be08477000c5d0423780062aea119c00316f508be0018a208453000c53641f780062a420f3c0031545076e001894483b3000c50441d780062d420e4c003179507160018aa0837b000c63641bb80062f1a025c6e50e19001e00382e729e206b2003cc05000e012c0f081bb04ae45ec2b693ea8347185c5d741678c165082003c2e7000e09340f082190193029408394da809718cc602400785ce0294602822b06e2068c003825507ba012c0b380c904961562003c5ed0c1600b400341a3980a0b9c0f0822b01ca0294594928121e2536c23e81bb22f615b410e4017802e100c19c418b8e3a014449541878ada45ea0c0c6eb0dda00820bfc70f00d505be03983d082a3000c51b4145a11a2274916413f80060024536413d8d4e0d9409f81c50cd500260018009032e05146048c8706820d7428a818d1616162c09e8bd5082639ac181879716f651c43188baa828b000c0cb8a4b032e00240c6814500060d741a28a9913de14542c58a3701ca104c73583030f2e062ca388a20828b000c54c89ef10222972004c003032e2a9400181971496000c0cb818d00122a644f78a910a2a204482f8a5d0302) (q (ReplayFast.packedGroup 6 0x29d205cc197027102060c889e680630d740184077877225941db4027a05e15ec013847b07fa0ee200ac081002a063c0ca80ef06da0954115807703f209b41a7944f0a3204cc6e4810905f20a1c3b6855f0a3e0b1a040c0150456063c0ca836b03b60d3c12a8dc903da020405c82df09ea05e205cc1ed04560dac1a780b904a602f40754081831e0054115836b01de0954646881b1b9207ac0f681c5026609ec82f8349244a07dc0ae809904a603140d68b1c802b063c12a80ff002a1c140c7807701de06540ed83690202054406b82d324da1d4c3ac861d103a20cc09981e704f60c1c94888291a72042427c808081ff06540ed81c5289a054203bc1d901fe054408f8015032a076c1c3818f04aa513406b81c524de49b4382860d0d3201dc30e81e7071a22bc34d829125ba042208fc0ff002a06540ed818f01de040612a8151289a0b4c0e287530e0a207409981e7020209ea07fc22b01fe33aca7881e100ae06b207fc18f002a0654077838701fe047c12a822b026609ec1368dc9289e32340f28109103627e445f82b4823f08ac0f38705038a0954099827b02ba323440d94e0820320c441440ef832a001200ac115028604541a792fd04f6063c07b802301fe0954136813303ce0d24463905502a20ca419582d3027a1d4c130877f103a00540fb80ef02010056099834908ce19f437b85ed162606bc15482f903b2173c00a4115832a076a080c6e7298a173c08a40ab84da03fc0ed8023020209ec05586770482222c28a801f048502ae362810104f602ac114888b09a6145a080c18f01ff1b140ed802304aa09b4099807706d21b8414382fb1ab249bc114882f01ae1e140a882db06da08940e983471b9201ea077c6050f6503a65278a950cfa2aaa073c1550d6a0a4489a81a281b304cc1a0822880ef09b434e81e680eb01d403b82ba816f007c0ce408f811e02dc5be40d18a7e311a061cf7f0c7e3e0205bc08f16d619f459940598a0e0fec02c40b383b602cc0ae40b18b3e4c2204bd09d2b2d024e474885900a22bc2042ca41147e29441b1853081071414903406b8b8a199a034c0b300f500c61a18740803f06440428083031e0634018806b0156007c0a7852103b60a7c0b5809300d102160c7818d006201ac055936704d603441aa8085026605440f3826d06822232042c18f0451020e0418084812744d49428487221a10cc38793f6810b053c0b640838312063c018806b26ce020c114813302a209b416081e68107063c114818f006201ac0c680ab01d203bc046812101a64d9c0a7813302a2079c0fb89b1068219e43cb87990ef21dfc18b82aa80d70634002401f831e00c40c681910156053c5d18521003e09ac0688329063e0cbc0359135117e0e9c1dc406ba05e48b415d8068803f063c018818d032202ac0a78ba301d206ac187801f018601a638780d8803f053c5d181ab08c200941e58159061e034c0c78031031a064405593670a4205c4041816b237a4b9412e83210662033c2b3803d045215dc2bf801f0f5a43c412d806b02b9007e1888799103a007c15281390e560fc47d94031831e06440e082af0322053c9b3803106e6347c359941501d203bc2e7812d02722e8c04d815e806306440e0814f1aaa4d9c0c7852100d2018489a86990d56021444483c9004600c4073828307021e5c80b806b048a099411d81c90dfa135c3804085832204e49b3814f00d2000429091350dba1b6422c87cb00c20634042908d17460ee40499425013d024e061801702d90216243816b02bd01a60c881c126ce053c0c7806902722f740498097045202dc058815f01060212058c6dd0ca22fcc8ef408580461b940e7869905d20a3404284230f9202c43cb879d202e1cfc37d8553020102de0c881c10046025c1fd809326ce06340a78521245a2e8c1dd85c90dca02dca12809f279e0f3421c40b782da528462a821f05d9025e0a78097015b1c743d283b6812f0644034850b000207040118139029e063c0b8809709da100c98887cb004a1b74a9c80d102be073c194816b053a047c04d801a812f0644285809326ce063c0e0802317ba00040a78d55031a14840b884f708be025c1e4802103de033401880e707021e6440e80ff015a02d437285e50b9e374414e9330815b053c0b8915b28c1025e0c8850b012600040e080230272053c0c7852102e21724372915b077e10e405b809b053a073a049c069000206440e08023029e063c29081710ce21b645f99311056e509c2ba91df012501a60c881c10046053c6aa818f012e0fec0568671039a43cc1cd80690af6107c27c81d504522c1c04241d58272073e0e78f9707e23e620e7c3eb07ca3e9a0e6c52102e217241718bf3284d02b637186e90d560ba42e484ae812f06440e08023029e35549b3818f02e207342e785c9213a02b414e81810a16024c33886e310ba10048ad8097122a3d2a0e6c191031e1ba433880938452024c13d41c1832206f60c681da816b4c4437280b50dc506ee1ac8227119e07320dac1b51b9a398c0fe8e5c836b06d46e381ff1b8906d6105820483373bbc8f294a91bcd064e0c983f307e20f6c7074193919a0fdc1f08fdc830b15147d2417f8922124c76d417b881e102c7178e2b03f638f20abcf9b1f521034720413f832e251a09dc35d25e502fe33b834511b20a0405f8798825b) (ReplayFast.packedGroup 6 0x1b9440791bf0525004e024826d029a0dcc00a822903b601540e2827b00e209844bb869905de0a14a9f8799103a417c0fb80f10faa05743cb835d052e0d0c11c8b0721861354a36878d02a208f44078013084e2182038c01504522b7c0fb81c901c5018600a822903ce1f8c130801f00c1015600a863b00aa01c414f81da80e301540f380150452063413d8dd304a9018600a819c80ab01840ed8055026e0124136814d002a08a412a811d27d1018600a82290c760124136827b0bf201843598711037605442d981cb03b1018614b80e080ab015400a8229003e3504130815100e21e5c80b941880ab0054834404984f60054114804903ce0bfc02a825506ae0d0c11c853319661e5c3cc81f72036207491790a904c2069c0ae404981ae072400a822900c2015412a83430166388414a804903b602240e293710de619c405a82fd03b2173c04e8855258e04b40a2814e816b14641ab82810276236409b869905aa1e5ca5280b481af02cc00a822900c2015412a8b6702fa0572059c133002a08a4030805504aa0d0c162891f04d2051a030c05504aa513c1304055837a012600a8229004604cc48f879905ee01541438089038a0d5c2cb81f700920a5412a946d1022054408c82608093008c099801504520bdc1ab859703ee01240ae8055026602cc030826080ab0054114805503cd02ce00a811b0451015633b805481130054114808905ee04cc00280150452022417b813305fa07641ab818d04aa02cc0e48794816702740a4932c8113005411483430bf20d5c18481c9106218ec15781db106e035a00ac115002a03dc05982ab00f602240118133068e063c12a80e506da02cc13681c504f617e45c7944f005a206c13090a90dee05743d681f6811301ec01181330e0a060c0ec81b101121f14147418381ca1c1410740e581ca063c12a40e5816609b40a8802302660a1c13d8349002a01ec113892681af22c413040b3832a035c0fc818f04f602cc15481508167063c00281330166071400a807b0bf2095414a8365044e0c6c41692de81af09ec00a807b03b20654002813303620b1c1068d811d5a495c33e848703ed02ce0ca801503b60954059815101ae0392059c0b303ce0014099867704aa4b0c03d8005026607640d8820c81cb01ec0a8822701ca098412a83690a320a5405981e706d6097413e815d034e07dc932881b2036405c3bc878d03063564133828505e909f60a892e70229069e45882cf0f59039605981fd03cd02ce1b5892905b201ec190819503b6063c9a5829504aa02cc1308369034e054492580d701c9069e494807b031e0dac38287df026618cc10782a90caa0b1a072c26103b609ec12e807b02a2089c07293ed0c3a069c4ca827c816702cc06682c8841b0a3c6e891fb24ae4bbc6fd820d1f050b3e865935a848707b40f08dee8483090c119824085931c1471d42c783620a3a137c51b203609bc9ae403b807612542488ecc85870a8474e42c180da04b20acc1ad00b2056427942b1883a0ac215dc63328a90ae672f91da856f05fc6e142b59b82075472642b39c8e07ac72642b18ca2053a156c041279d0aae05581e6828f07dc0a3826c855307649618254854f14741529133238d0a9628e861b2386436a14ec133023609b214cc29903fe073c6f742999be602047af4293852637cc0f68f68852707940ff8df0852337f40ff8f7c851f06946ec81ff1ddd06960d28eed03ca3bba0d2ceef034a34140e7817f1dd610fc778428d82020e62145c1950e29091680490030c8240320c2c2a7092606120c9c24503250a0e2058dbc84fb465c8ca843b28663182132c955045e2bda0ebc2a3149d06ee2fc835d044e06ec3c981d7105a135c895404f809e0c2a131c143046e192212ec34b00f5096e023807684b324ec4a1894a84a7391c2498e26849f392c24a8e24849b011c09283b68497092c0f281e11f9d092e7e281cf1fc5049628281248493073c7ea424781be07941cb42458926124476e42439ec207847b5424183d63d7211dc74302fe073c7b0408187da020211bc5b5010108ce1f5808081130224040422f888e0202112c4c30101082e2298080840b0e8404041ff87e602020fec4bd010107c625a808083db0f8404041eb87be02020f2c3db010107861ea808083ab0fdc040417f87e202020b8c17f02e102fe18280be830314ec0ea403d830200f2083c1070789061e325818683bb15c4159405180a20ee41dd847711c1072e14b81ca83af0d2c14c41d58a8e0eba07fce9b01fe388a0e9c5711189073e1f28080839b4b3411141c98a0207da0a4c137067d032e22c8847226a052406541c18a3e403c1e686f9006e03d20d7c6ab179d068e24984911d6d064e7f68ed1095a125408441898b3a0ab20bcceb1092a3dba0b8cecf092a3faa061c6570186251a0acc463059d04fe09f81c4818744040ac80c282bf12742518414828b00ac0298d9f0289056688086410c863e220a7c15f0101050e2228080827b103c956413987665052096c1930101049e09982290fc6079a090c1571c7a102c71f411f873e020208ed01d2929044e09391a5022642e205dc3b5077602ec68d410189ba139207fc411081e3a62077cc410be103ae08e833c81032a040408a65033204e205cd22d03b9020609c8081017224f46208879027254fc2f887970e6e)))) (q (q (ReplayFast.packedGroup 6 0xa047c5d900c21742043c08704863d72041c28f010614da043c243010237c2041c1fb040e3782038c803001a4722035c28f1056472c03581cf0b063d3a035cf4b009307ec78c40459e9e0a8c7bc401588c20e62002c155010e4c1c03580030a3e055400286b3095613c40e180871746005446a81af0c2a16b40419085008a012484d8b5280931b940a78211009101ae0aa80050d66070c0018087001a003c3e880b680931b94a7a8256808b05540438ba3053205540018005002a23540438ba3210a14f435987fb0106036404d816b008a04e405986df0092013c02a8eef01be11b407f82a1170d01560a18065128d012629e893f1436019406f40058092021c00280470165001600280870092011c020804502d6026c041815500d6194412b805500e100160438049008e000c0209085008a05ac04d808301b2147c0aa852d0ff6001435b808f0bae15b412b8070811f023c0f993bb01c5023e30b80e10c6e023a024c0870006066406c851f02aa025c85a852d1746012204bc08702aa025c04c40c1963e030a056c0ad03fe07547fa40ad9c3605fc70a40978006055405680010a56021c006808301b2008c03580db007e025c14c40ad81b2007c0aa84ed08be02b4011806b0ca251848ba81c10796008405cc571053102b6043815501332e8c0a740878006055404c8101010e49d41e686b328c2504401182c0810f000c04c8101010605540438289015a030430a86b32696070c05b80b902d6053c36f88228183000c47f8100815b021c0aa80ad00060264230801b0202117c26e808311aa00dc08a816b018202dc81781c30936090208ac28901060554096814f0936070c05c40ad8006021c47282890132118400d81010106066406c851f02aa027c09c816d0e1a02b40a780230296518424d81c2815b062c8dc922d015a02942dd90b92916207a083c1d502fe37ca06ecdf503fe3dca043c09909ba020c27784ed0a3e045c06c8155010e071c30a86b302da46fc37280cf0165021e04c84610036000c080845f09da020c06c801f02aa021c011806b21ee45d429a803728aa0a62043c0830c2e026426e84ef09da147c08b84610036000c0aa80dd125602f40528b3d102a126c04380f781da03a2043c617058a05b40d28f831d1e021c7ab40dd81060edc059409982aa243c06e809902ea03c60b9801a81cb3fd41198fce81c7185c07088eb00ca3ebc7508fd104fe3fe2070d00702fe400206ec003216a020c1db8f7d039e3d9a024c049029d0266001851f02aa12ac1cc890f010614ac000803f22b60edc201801b02b605ac14c40838006055404c8459121e000406e801b02ea100c04140dd800614140aa8459025e184c0b640d9832e000a038c1a501b203740e780711c6d037630b8f651e961b540eb40d99ec6073c7ba406b8bb2018406b82130ba100de0118651006e01aa06bc5d900c24142013c14f004e035606a8d9b03aa326a06ac1ff02fe327a060c19702d64abc15f831f162a44da05bc289000202dc0aa931723e6065c0e88b152a360bc205bc0050a3605540988459090a4a1498b80cf23ad02d612b807a816702cc0e782331ee502ce7af817f1ec102ae28a835d0709008e0118061238102260d1817880cb082c1178a8880c301940308f7c80eb2a2c1128a8280cb17342e588ff0b960192038c23f00f5018e7cb80811c01018603085cb00c62a24117813e80c715b42b885cb00c204340e240618006050c1058197127e15c42b6810c80bb146c3b688c10731016e7f881eb1fbd0156a4182bf2a5a175a027c157027a0482024c049213a004a024c505016d004e0098fd103fe382a009c1cf01023862002c005032e004a018ceb502fe3aca011c64f0bb1004e002850502aa141c0568299000a14ac282815509ba136c25586b30a0e02b4144816b2a360c7c89b8b15057e0b8c24680d51d223d9c13f8f86800b00140aa8013002b1acc5f9401380460c3c26f83cd002645d406e84830fa24c5a009c023079a004c0ca870f002a055418784db086600c489a82f10a1648641fa812280630f341e5830f0d6a07bc02d80630a1604c4218402382aa1d6a00ac7690027004c00a809d05210056009828909c6138414586b30e222d943fa834d05c207a403a823517ca5264915856e8027004c09c828a802704e402e4009820e0ac2001c0130012000c03d4013801201ec00a822903b6008c099827b055e00c40098255003e0dcc130812712ee1a64024830303b21914135829b0355012600a80310026095400f826104f608a44bb869901e2005413d82290062004c12a801f04c225dc34c814d003e203c0c24031802a076c157827b00460364099822904da0a74055891f04c2079c3cb801f20360954169814702320542009c015232500260048133000a005413d82292a7e00c4009879880630024099804904da063412a801504f60a24114953f0f2e406c80b8e6b1bca1e249ae92db02a20b94069861d0aca013c8f580c12a6e0f02009caef02b900260098055038a0a5c024826d04720054114800902aa00c4182830303ce076435985cf013a09cc0e64031802a08a414b8013001209ec1ae834306fe00c43cc815d103a417c19d81f6802700540ce806104f6005411481db2a7e1e6440e905f03ee0124136807104c225dc34c87d502ba03c400986710716) (q (ReplayFast.packedGroup 6 0x11420381430bee00bc01b8fcc807b00ac04e894a806f0274015811f128100ae203802f013a026c0fc8045045e00ac10b82df1dde067c7af8205023e00dc11c885704ae32bc94094db019202a40e4875d0ec2028409a9087007a39cc74a816900163afa01ec48d04f21b1436786d50c2e40047ff824b022e456a01bc09d080e08bc06680691c6d00ae203802f0165009e0158017008a009c05d909d21ee045c02691a4804f00f4013859f0056175c0028045006e2f8c958822b20d500de02280270b3e00ac2eb830f000a00f406c8053037e0f9c04783cd01b6006c20180af02da467c01b808d22b500de0c885d3006d02be1e680db0272127427b808d822e004a029c21920d6078c08680cd2aa22cda01ec0270b3e00ac2eb830f002e04e416e809b012a027406d801b080605ac0b482bf05c61a3c5f990b2805702e40b59482804f009c06b80270272129c3868100804f009c002830f002e04e401e859d18920f5c0b481530056021a01ec139094e45cc080864f28cd00ae09c849f05c60afc918815f1cc1009e002813902ca12b42ce83d6802f01140be8027002e193c015803d0296014c34281750ae2116409381390b3e1f0a029c03d0296005c015857102fa049c22c813901b201142638b2f0d22055c4238cb90196039c06d835f239210b40268b1f04ae01ec49b9331020a24ea01ec017005604bc19d91c8805704e40ec814d02ca04c44039134802f005c0ec801d82d6053a00bc017027215ec00e81690b02031c01e401d802e11fc22c81bd027205b4252801d0056014c0658124803b11640de801708fe15ec0138045011a1a145fa83cb03de0072046c459002e11fc0b6813902aa06f411188c12336129409b81270236036459789310196023402680d5085a39941808b2503c227fc05f80ae811b11fc22c8124802f0cec0a5814d08b204e43e5808d0002005c049402788b204e419d80c102d605940979135038216a40008161004e053c04987cb002e02320bac157038216740aa9356818311640d8814b067604e406c8127008a00040b081c3024a06f406a804d08f610b421580c0808b04e409d80e3023201ac022891282bf038c0ba9040827704ec0358045023a03640af81a31562073402a814f220a11b4621413b80d6011406c815f034604ec4a3893f1562050c0e69105029e11b44e441cd82c220f4047413b82be04ec1ad806b008a07340329105151644145558531154d0736048808e837b00940b4812c82c304e404780d702c1068e093845924a1057e0358045027215d40af8725024e11643e5853d249e1844575835102624db4199854e82bf15d403580450272038c1fd833b2a5a415c347845f216632e404780d4827704ec1ae806b008a04742f6813902be1c3408c84f90fd9057e08d89f480d7046c0af89f506d214640af806b008a04742f68aa914e6513451e800514c6082c323861d03461e5c3fe95671a02247c324954f141e29442d7822b037240f49ff83bd0165057e2f6806b02be06f41b48519008a0474537820b0c8e18740d187fd103619242d7823713fe0734534812708b2338c19d8a4129c2299a0e6c11d20be140452086f50dde09743388b4f0b0906f6a9f8797034b405c96d861d0345057e09d811b0bda0d743f685030a0227ac19d89e8810b1614042406b8236047406c85ed00d624fc4a5892f12760d14ab3815b82a21e5a035c94b0a0624bc471893a808b057c0b581cd03b205a408d811d01b217b409c81d50ca2192c08c8191037a13e417182dd057e0014035815b03b601140d241e183c230bc1828c1283c30bec17b8c5083b7076c60582251801076e5208a3f29d20d14413872d0a66293a035cc6b03b219440c882e3037a0b7409c814700d60afc0d2819f03b60116a7d8045039e3d2a0edc959155e2cd459380ef1655076622c81b083ab073405940e581ca05fc12441d1aa9a08ec50641cd82be05a42f680470aee00b4955803d838252ec2d4803c82bf036409c81cd000a457c0ea812d01aa057c09384590002074420a805d211a466c21681d7963e24c20afcab125562e8c000815e83ab04e4328817d028e1dba0e8c221028a088a031c063039e07fc6ff41cd829e194400941cb9cf207546e541c9819a029c80a41c7838e07940e78f5c838f3da40f08f5e838b07140bf81eb1fc107167f481e51fe500562d4952d01d9000e00a8002821b0434001405d80ba000a0e1c25b000507065fe8002837b0a340014125824a000a0ddc24d000506c68eb800283570a9c00141a7854a000a0d1c26f000505660ac8002833b0ae400141138226000a0ccc8e70005065e3da80028203040400140bb8176000a03bc0770005024e0498002832b436c00141918ff6000a02cc0590005063e2fd8002831b13cc001418b902a000a0c2c8d30005060e365800282fb16e4001417990ca000a0aec8d50005056e3af800282af1a0400141518e6e000a0a6c8590005052e5788002829342e400141479a36000a09fd0b5000504f6857800282771f3400141398a36000a099c51d0005049e282800282471c0c00141218e12000a08ec1990005046e0c88002823314b400141178a56000a08ac5290005038e283800281c3000c1fd851d0a0e08c206fcdf703fe3dd2061c3dd0ab901560328055127d02de2b683e68133204c0014097a10a) (ReplayFast.packedGroup 6 0x10404f85cf04810066043812902590026005801b01c600240ae80188013006c07180d928f644cc089813f0012052200cc00b0032006e06c8b2907a2200c29d93a1029e032402081aa8033046c06c800b01c6183405e80c502660264000801902e6006c039807901aa008c8b34019821a0fec099801900be1282005c05d003e002c09c81470242005c00180e3008a469402690f7005f041c06e401f80ba00d41da886b213a007c0058005074e03b200fc01f00ba0244017909d001621ac056959d01d10246090800b002d007e0bc805d10d60ed429d83b7001a48cc84e802f211a002c00280d9003e03cc429816703ea03a41048a0c803f001402e83b500160e9c5589233213a00bc06c801f0ca6064415a861d026e06cc132405d80060a6201ac00b0053047400b400b830a0664005886b213a048c374400b81b2002c0918005023a0114001814f0b9e170c2e4806300523884010862b0cb100a64ad899712ba0be44c5400b8332048c0c28003001608542e7886b029d002e00181990276037c0ae84dd030a048c002805d012204b40a78653211a21ac38e9233076e10cc2c38029001608bc01a81b5140500d607d80fd056d002e777819b056a067c01a81cb01f2028c3ae8dcf00163752048c0030332061484e8298811b103c141405b807a0234071815d00b5023603980031006031c3d382f30dca04cc1fd800108f5016e01e805b023602340c5818d01a6187493689f0811b046c06c820b03160634069861d24da24ba02dc16900060364084803d0076016c2d1818c80b70364084803b00b600f2034c45b0cc6065a02dc0e301b2011c099818b031a0fec03680db279e000408d84f70cd21b0c02d860f0f61016e03683fb01c6109408980bd07261b0201ec0d9008e00bc4d991c9211a0ee458781270a761a1c034816f021205ac0b4848516321ba422e812300aa3bbc01e8a4d00b6442c0d6819480b7016c0e2863d1fba124c769408187f604cc21e818c807b00f43104077a1ee013409e4019827a016402683bb0a7e14ec00c846480eb04cc028406780ce3cc40408de680cf073c0ff8de280a7005432d40438b36023a013c0270922124c764402787223b1200ac01500a615b432881152342184200ac045004e0114407801500ce045c00080d5029e4234558915f08ea10b40878b1f043a466c4984027901e00540338115022e17b4000807313660f4489980912366048ca9685e9005a009c8f5804302164ed49e7402789ee184c0d884030255005603380150a7615dc0a78073004a0f4200ac0d900ea19340918067022e023403989b301ca009c03b954d004a05ac1e88487016200540dc80e8804f0234013880e80ef045c03380750c9a02344d9800300e6048c08b83d1016201dc8f58481002a086c0e840778126542403b40938236086ca2a408d829e4234558907722be4944049800f001a47ac40783d1016201dc08d80f480ef2dc418f905280eb019c03a814f156241dc049800d01220f4203ac07700aa01dc03a800305e501de039810b01220f44308917b156d01d64d980670dca4414012816b0212121c0f88a9480cf04542b686510c22061c2f180450879014e12089b30259013e328864b009754ac04c40498002021c08d804101c6062c8ef806d0d8215b406d8158807f166c0c6403d872a0b0a001c02501b2000c015804702d6070c01bd3cf031500ae0238428804f000c0b4800509cd009600180d9004a01cc04f8041005600dc71e8097007a39c4022804f004e3e5a01ec0d9004a000c015803702d23aec002876d1e4e123408d816b1d2600f416b8fa11aca358ca9c81171f4500f6033954d1df6067c0888073013e010471e802922ca1d2c3a7871b0ed6028c73894550866097c01f8f9c806f00ac06c802500e6000c04f8041005200143b6954d02d605a408d848d006e00f47708ea51c5606840338111059605043a5874f0e361dac0518e5b28aa10cc12f8f03007f16440ef403d81b204740b5816900060014012802b03b255343b6803700922814238846b13fe2c1c50740379cfa3a0474381fb059627f2015c02b039e036401280730006027c02080050eda55340b581d902d2025c0228eef006e39fc74480ff059607ec59d4037839e11bc15080371c6206dc79c403783f62812015c1cf01b200940398003013e01040b581d9012e0114027933d1d29009e07d893e804b05a401284dd000a090404c84ad0b3a04e436e83d6800700ac04a8027013605a40228037004a000c47a801b014a062a01bc02701c604e408c8001012a031c21f80370136047401f80cf0936012a01bc027000a025404d816b0236047409c818300d20114000802b077648b4063902f074e0afc65c846111ea006c05380bd01d60774890837680570114086802782d6026c03b81d9004e00ac01e8074804f00f40b5809b00ee047406c893f006e24fc0ec8005039e009c30b88eb00a63e7a013c045004e2ed4066808c806f05ac0ec8005023a036401b8f9700a72524112899d05fe26a201ec04501b200f4029818f128d02360e7817f1fa6103c7224053807a01140b5809b00ee0764015818f151100f604d816b00ee076401e80050236047453385bd04a20e043cb81a513d100f6029803c807f04e40af80f1007d01a609c812708b205f408e816b1972005c69e84c680a7))) (q (ReplayFast.packedGroup 6 0x27fc0008109289e294ca788721190a0ccc19a803700f609742fc86f10ce20e2c0d680e10712121c030801c8003002c099802b13fe054440d83fb289a28b4071833b000601145348001027a043406f905f183601341dd85f91482060429f807b06a2030a002c0d9001229cc20385030bee006c0848003000a037c00a853d004a04dc0b294950ea61d5c40e87290dde538401a86710109006e0058a730bee140c2268027106a209c4028d590dde006c3244039988228e2017c8732929006e34c85af2889002e08e80d91276046c00480d9128e002c49f83790035005e00b802e8017046c00580d9125d002e00581510f2e00e2005c0d9001500e606c89ca806f04cc19a88ee806b098c4ff402782ee007c39687630a32002422685f707a628b4013834904ba290423481a904e21c346d44027804e4082011c18d07f6038c09f812d010e166c32785710baa38e487b84250bc220840118056804306341fd81330872038c09680870b3615c401a80212342109201ac04d12ad009606c803505223ae401b824100e60024012816b020206c408482f322661b9c0f881fd092a09146414037806a0a4401b8025236d00de06c80350522002401281090c5a015407180490fce046201ac29102d6040409f81ba80672e8c87b40319c2e1244706402d82063dea015c03303f200c4004903f005600b478f4033805a07e401a882b03f20434018813f0b3e19449a94031831a038c0fc8031234a00cc3ee812c806703640fc8031006e025a018c0d9031600c41568086806303640c5804d00624f3c0964031801206342b8859b0ba900b60fc803101c600e4016903f02ba454a016c1f9007200b4018876d24320dc403f813301c60434841856d016e00cc02c811905620624736804505361b7c01e85350716031447e403d90b610cc46d402d805a00c201cc1f90072005c480402b81b200aa01cc031028a00d2018c18b23060632013c107002f00c400b80d90012000c08480b300b607940fe817f1ed60bcc4078169059a0bc40134035821a267c04b403181b2000c08480171ee607ac7b482f302d23dec24a8030802f00d406c811d001207742b8805b002e4144007810902d2022201ac1c7005b000c8db40279346082c6164023901e062c13b818c803f04740048a6f155227c444d80ee8037096449740118012282a007c59f011d003606c81088017047449d400980160034091800900b6003c12082f30dcd003e004800d0246046c06c800b0b9e46dc0ce82bb009500260068009001600440078087030a007c84e400f8246003c14c4011801a048c005812d029e003e09f8099024e217a006c11d001600340078011101e006c8468071043e011c451816e8037003400780110266002c40781f90012038c8d28d2f07f604fc2f686030c1a1944016800104421e0402883190f4e033c14b8467003600e4076816900463d147da9005061a3b6a011c17f1ffe3eb476b8f3d0ece3a7a008c0090022007e07191a5031a193409f401b851204c415e816901150046007801b025a011c008800d0016036400483b90af6059c02e80f280370024007801b211a04f4328813e80370024027824701690046007800d0012004c00d821722e2004200dc2b303ca05fc72440138026391c0f68dc0802707fc0f28dbe8023003c006800b01b204240048219043607740b4816b04a6007c0f2824e801f00340058009038e025c007814f02de151c29d85a50162014c457400f812e203c06c8109236e200c2df800f002603640118b1f04ea10140fe8986801f0364009801501be2c7c49f81ff01190036004800b001e0034008880f0036009c8db859f00c6175c03381ff039e15cc0fd8dda804f036404b880f0212053caa682f30c6e0054101817b03fa30f412880ab0d4e05a41788c208037036400680090016025c007810903fa006a008c00d010e05a4007800b01b2042400881cf004d00460068241001600d2006c00f00160364084803d007e0034008812d008e0ee404f806f01a20102008d08d239645442d08082801b0364005805f23924544008800d174616742d0859b0236058c100955b0339017e06c801b025a011c1dc857b00bb0344076403f807a036401b803e808305fc0b8403f807a00fc096403d81b2002c407915300563c7c06c810903fa283200dc969045e2d82007c01b001e454c06c802b01aa002c01e917901a201d40b6403da2a60364015800b101e1d1cac98a0c801f006c00580d90212003c01e803f807e454201ec00b01b2042400d800f025a00de0238036801f046c005800f025a011c0b483b901a200ea007c0d9001647248a8800f001a2e8c2ce85a10b361b6c10084b68037002c06c81090012006c120808702d200ec01ac59d01a2175a00dc0d9101e006c8db85bf0b3e175c2b9890503ad006e40780d9029e553417987432279006603e88028013006402080d90012006c0d3806d006a032200dc0d90016002401e824102120064020801b205e0eec916853f0a761ae40b4816b03260afc07b403d8032010400480d9007a43dc0248019008203640058b29019206aa01ec0190036002c01e816b003d00f600c8169001203640058089021100d606d81330f9d007e0348c4a8033002c0048019025a006c00f80230101007e004813f0031006e0048123027e03645948019007a) (q (ReplayFast.packedGroup 4 0x1636280008007002400e818c8003046c00780010006559c0ad800480070004001822c800b000c4f98003000a00041ad80130a622aaa009c0031515003e4f98003801e005c36e86df0006004c035801502ca052c03b810c802b01ac8cc94bb0066273a009c005001e005c36e801b001a00b400b800302d20064011800f002e1b7c001816902ca00640cb845d08b60084a91818a800f00ec256800c8007003c00b86dd000a006c003800302d246dc01d800c800f0004002800f002e1b7436f801501be0a6400d908d0ae242740e98eef2742052c5878b4d001a01c4528803100260d142fb8007203e2b6a007c02502d20a42004c009001d0076004804280170024032800a8037082c00540118012035a003c0f90015001600080050012006c003801d151200ac008401d803e002a00dc01b004e002c0048038800f006c003801d06b605443cb947100f500760048aa901b20024003801b02a232143cb8a5f11b2513c17b8109149a000c19d806b0c72462471c810c800f002400d8a89003a009c00480d902660d140038a5f005e513c09b81091aaa06bc001813b10161572013c00915510076005800900f61f54554401b801227c2002c009154d000608e800914de047453889e514e60014533800b01b204cc071944d145a054401583fb1036) (ReplayFast.packedGroup 1 0x170006001400b80110012002c0038001213a05a404340018002003c0fe800c80070014001400f8052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36205 : (runProg 6 (evenMask 217) (s36205,get4 s36205 0) p36205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h88 h92 h100 h103 h104 h108 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R (R Z7816 u64 64) u104 104),(R u1 Z3 1)⟩,⟨Z997,(R (R (R Z5078 u14 14) u78 78) u100 100),Z997,Z997⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5636 u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,(R (R Z6831 u92 92) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z139,(R (R Z4154 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R (R (R Z5155 u14 14) u78 78) u100 100) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2183 u108 108),(R Z5845 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2975,Z7205,Z2975,Z2975⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4496,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1422,(R Z5296 u126 126),Z1422,Z1422⟩,⟨(R u45 Z2335 45),Z6350,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7522,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z748 u16 16),Z4817,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5426,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2574,Z6546,Z2574,Z2574⟩,⟨Z3566,(R (R Z7674 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5097 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1972 u104 104),Z5677,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2792 63),(R (R Z6889 u24 24) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z194,(R (R Z4177 u14 14) u78 78),Z194,Z194⟩,⟨Z1321,(R (R Z5183 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2232,Z6008,Z2232,Z2232⟩,⟨(R u63 Z3011 63),(R (R Z7271 u64 64) u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z459,Z4593,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5337,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6412,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3326,(R (R Z7575 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4845,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1725,Z5476,Z1725,Z1725⟩,⟨(R u113 Z2605 113),(R Z6620 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,(R Z7695 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1116 u24 24),(R (R Z5116 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2029 103),Z5734,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,(R Z6987 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z286,Z4266,Z286,Z286⟩,⟨Z1358,(R Z5206 u126 126),Z1358,Z1358⟩,⟨(R u44 Z2254 44),Z6172,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3050 u127 127),(R Z7351 u92 92),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4761 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5360,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,Z7618,Z3397,Z3397⟩⟩,⟨⟨Z924,(R Z4874 u126 126),Z924,Z924⟩,⟨(R Z1786 u39 39),Z5537,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2654,(R Z6723 u104 104),Z2654,Z2654⟩,⟨Z3677,Z7735,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4128 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,(R (R Z5135 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R Z5774 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7099 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4370,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3099 u108 108),Z7491,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z558,Z4790,Z558,Z558⟩,⟨(R u29 Z1565 29),Z5387,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,(R (R Z7646 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z967,(R (R Z5060 u14 14) u78 78),Z967,Z967⟩,⟨(R u44 Z1827 44),Z5603,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2708 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,(R Z7772 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3845,(R Z7842 u64 64),(R u1 Z11 1)⟩,⟨Z1004,(R (R Z5083 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1927,(R Z5645 u126 126),Z1927,Z1927⟩,⟨Z2772,Z6842,Z2772,Z2772⟩⟩,⟨⟨Z160,(R (R Z4162 u14 14) u78 78),Z160,Z160⟩,⟨(R u93 Z1281 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z5863,Z2187,Z2187⟩,⟨Z2987,(R Z7219 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z381 80),(R Z4514 u100 100),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1431,Z5304,Z1431,Z1431⟩,⟨(R u109 Z2360 109),(R Z6360 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3310,(R Z7538 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u80 Z758 80),Z4826,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1648 80),Z5438,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2578 49),(R Z6568 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3582,(R (R Z7678 u24 24) u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1065,(R (R Z5102 u14 14) u78 78),Z1065,Z1065⟩,⟨(R Z1976 u104 104),Z5699,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6947 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4183 u14 14) u78 78) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1329,(R (R (R Z5188 u14 14) u78 78) u126 126),Z1329,Z1329⟩,⟨(R Z2237 u108 108),(R Z6026 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3023,Z7318,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z489 76),Z4698,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),(R Z5342 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2471 80),(R Z6420 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3335,(R (R Z7580 u92 92) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4852,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5500,Z1736,Z1736⟩,⟨(R u113 Z2615 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3635,(R (R Z7707 u92 92) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5121 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨(R (R Z2866 u24 24) u64 64),Z7003,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4276 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1364,Z5217,Z1364,Z1364⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z6186 u24 24) u88 88),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3056,Z7360,Z3056,Z3056⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4765 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),Z5369,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R Z7631 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z930,Z4886,Z930,Z930⟩,⟨(R Z1791 u39 39),(R Z5547 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2665,(R (R Z6736 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3729,(R Z7740 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4134 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1170 u24 24),(R (R Z5141 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2139 44),(R Z5779 u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2933 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4426,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1406,(R Z5258 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z6252 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4796,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5399,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2531 49),(R Z6500 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z971,(R (R Z5064 u14 14) u78 78),Z971,Z971⟩,⟨Z1831,(R Z5610 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z6815,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3787,Z7783,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z5088 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1943,Z5659,Z1943,Z1943⟩,⟨(R Z2781 u126 126),(R Z6855 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4166 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1293 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2197 44),Z5976,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2994 u126 126),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4556 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z5320,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6396,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7558,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4831,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5450,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),(R Z5708 u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R Z6963 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z247,(R Z4216 u100 100),Z247,Z247⟩,⟨Z1343,Z5196,Z1343,Z1343⟩,⟨Z2241,(R (R Z6056 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3034,(R (R Z7334 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4752 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z6444,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z7589 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z894,(R Z4862 u100 100),Z894,Z894⟩,⟨Z1757,Z5516,Z1757,Z1757⟩,⟨Z2645,Z6680,Z2645,Z2645⟩,⟨Z3642,(R Z7718 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R (R (R Z5125 u14 14) u78 78) u126 126),Z1140,Z1140⟩,⟨Z2048,(R Z5750 u126 126),Z2048,Z2048⟩,⟨Z2877,(R Z7045 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z299 u78 78),Z4298,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1374,Z5228,Z1374,Z1374⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6196,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3066 44),Z7367,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z546 76),Z4775,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1531 93),(R Z5377 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z934,Z4894,Z934,Z934⟩,⟨(R Z1815 u100 100),Z5577,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2675 u100 100),Z6766,(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3739,(R (R Z7747 u64 64) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4142 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5145 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u44 Z2152 44),Z5799,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2946,(R Z7118 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z345 103),Z4452,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1410 u92 92),(R Z5271 u100 100),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6262 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7506 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4804,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z5404,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6524 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z984,(R (R Z5069 u14 14) u78 78),Z984,Z984⟩,⟨(R u44 Z1835 44),(R Z5614 u100 100),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2742,(R (R Z6820 u24 24) u88 88),Z2742,Z2742⟩,⟨Z3810,(R Z7803 u104 104),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5092 u14 14) u78 78) u100 100),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1967,(R Z5668 u100 100),Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R (R Z6862 u64 64) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z179,(R (R Z4172 u14 14) u78 78),Z179,Z179⟩,⟨Z1309,(R (R Z5178 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨Z2999,(R Z7249 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),(R Z4567 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z5329,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6404 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3318,(R (R Z7568 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4839 u100 100),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2600,(R Z6600 u64 64),Z2600,Z2600⟩,⟨Z3615,(R Z7691 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3979 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z5111 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R u103 Z2025 103) u104 104),Z5718,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2835 u127 127),(R (R Z6977 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z276,Z4240,Z276,Z276⟩,⟨(R Z1354 u92 92),Z5201,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2247 44),Z6118,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3046 u127 127),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z525,(R (R Z4756 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1497 93),(R Z5353 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R Z7607 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z920,Z4869,Z920,Z920⟩,⟨(R Z1761 u100 100),Z5529,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2649,(R Z6712 u64 64),Z2649,Z2649⟩,⟨Z3651,(R (R Z7726 u64 64) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4042 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R (R Z5131 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5759 u100 100) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7082,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z314,Z4326,Z314,Z314⟩,⟨Z1381,(R Z5237 u100 100),Z1381,Z1381⟩,⟨(R (R u45 Z2312 45) u61 61),Z6224,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3079,(R (R Z7376 u64 64) u104 104),Z3079,Z3079⟩⟩,⟨⟨Z551,Z4786,Z551,Z551⟩,⟨(R u29 Z1555 29),Z5383,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R Z6486 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3465,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z958,(R Z4901 u126 126),Z958,Z958⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨(R Z2679 u100 100),(R (R Z6794 u24 24) u88 88),(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3759,(R Z7762 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4149 u14 14) u78 78) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5151 u14 14) u78 78) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2172,(R Z5812 u126 126),Z2172,Z2172⟩,⟨Z2962,(R Z7146 u104 104),Z2962,Z2962⟩⟩,⟨⟨Z354,(R Z4462 u126 126),Z354,Z354⟩,⟨Z1415,(R Z5283 u126 126),Z1415,Z1415⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z741,Z4810,Z741,Z741⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3536,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z989,(R (R Z5074 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1894 u39 39),Z5621,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,(R (R Z6825 u24 24) u88 88),Z2749,Z2749⟩,⟨Z3821,(R (R Z7807 u64 64) u104 104),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R (R Z7817 u64 64) u104 104),(R u1 Z4 1)⟩,⟨Z998,(R (R Z5079 u14 14) u78 78),Z998,Z998⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5638,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,(R (R Z6838 u64 64) u92 92),Z2763,Z2763⟩⟩,⟨⟨Z141,(R (R Z4155 u14 14) u78 78),Z141,Z141⟩,⟨Z1200,(R (R Z5158 u14 14) u78 78),Z1200,Z1200⟩,⟨(R Z2184 u108 108),Z5847,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2976,Z7210,Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4498,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1424,Z5298,Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z6352,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3307,Z7527,Z3307,Z3307⟩⟩,⟨⟨Z750,Z4819,Z750,Z750⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5432,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,⟨Z3572,(R (R Z7675 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5098 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1973 u104 104),Z5689,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2796 63),(R Z6909 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4178 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R (R Z5184 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2233,Z6012,Z2233,Z2233⟩,⟨(R u63 Z3016 63),(R Z7291 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4605,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R Z5338 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6414,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3327,(R (R Z7576 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4846,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,Z5488,Z1733,Z1733⟩,⟨(R u113 Z2612 113),(R Z6622 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,(R (R Z7696 u64 64) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5117 u14 14) u78 78) u100 100),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2041,Z5735,Z2041,Z2041⟩,⟨Z2852,(R Z6993 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z289,Z4270,Z289,Z289⟩,⟨(R Z1359 u92 92),Z5208,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2256 44),Z6180,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3051 u127 127),(R (R Z7352 u64 64) u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4762 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),(R Z5363 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,Z7620,Z3399,Z3399⟩⟩,⟨⟨Z926,Z4883,Z926,Z926⟩,⟨(R Z1787 u39 39),(R Z5540 u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,Z6725,Z2659,Z2659⟩,⟨Z3689,Z7737,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4129 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R (R (R Z5136 u14 14) u78 78) u126 126),Z1161,Z1161⟩,⟨(R u109 Z2128 109),(R Z5775 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7101,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4378,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1401,Z5252,Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7496,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z564,Z4792,Z564,Z564⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5388 u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2527 49),(R Z6494 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,(R (R Z7647 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z968,(R (R Z5061 u14 14) u78 78),Z968,Z968⟩,⟨Z1828,Z5605,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6808,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,(R Z7773 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R Z7847 u64 64),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5084 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1936,(R Z5650 u126 126),Z1936,Z1936⟩,⟨Z2773,(R Z6847 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z164,(R (R Z4163 u14 14) u78 78),Z164,Z164⟩,⟨(R u93 Z1286 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R Z5866 u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2988,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z384 80),Z4518,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1434 u12 12),(R Z5305 u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6366,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R (R Z3311 u126 126) u127 127),Z7552,(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z776,Z4827,Z776,Z776⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5441 u126 126),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2579 49),(R Z6570 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3585,(R (R Z7680 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),(R Z5700 u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),Z6949,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R (R (R Z5190 u14 14) u78 78) u126 126),Z1330,Z1330⟩,⟨(R Z2238 u108 108),(R Z6028 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3028,(R (R Z7320 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z495,(R Z4702 u126 126),Z495,Z495⟩,⟨(R u93 Z1490 93),Z5343,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2477 80),Z6436,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,(R Z7583 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4856,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R Z5501 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3637,(R (R Z7709 u92 92) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4010 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z5122 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2045,Z5743,Z2045,Z2045⟩,⟨Z2867,Z7007,Z2867,Z2867⟩⟩,⟨⟨Z296,Z4280,Z296,Z296⟩,⟨Z1368,Z5219,Z1368,Z1368⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z6188 u24 24) u88 88),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3060 44),(R Z7361 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4766 u14 14) u78 78) u126 126),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1509 29),(R Z5373 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z931,(R Z4887 u126 126),Z931,Z931⟩,⟨(R u103 Z1808 103),Z5554,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R Z6740 u104 104),Z2667,Z2667⟩,⟨Z3730,(R Z7742 u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4135 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1171 u24 24),(R (R Z5142 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2149 44),(R Z5780 u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2934 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4430 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1407 u92 92),Z5261,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),Z6254,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7502 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4797 u126 126),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1580 93),Z5400,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R (R Z6502 u92 92) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R (R Z7654 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z979,(R (R Z5066 u14 14) u78 78),Z979,Z979⟩,⟨(R u44 Z1832 44),(R Z5611 u100 100),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2731,(R Z6817 u64 64),Z2731,Z2731⟩,⟨Z3793,Z7785,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z5089 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1945,(R Z5661 u126 126),Z1945,Z1945⟩,⟨(R Z2782 u126 126),(R Z6857 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4167 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1299 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2198 44),(R (R Z5982 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2995 u126 126),(R Z7238 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4564 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),Z5321,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R Z6398 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3315 u127 127),(R Z7560 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z812 80),Z4833,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6584,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),(R Z5710 u100 100),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z263,Z4220,Z263,Z263⟩,⟨Z1350,Z5197,Z1350,Z1350⟩,⟨(R u44 Z2243 44),(R Z6058 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3035,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3035,Z3035⟩⟩,⟨⟨Z505,(R (R Z4753 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1494 93),Z5349,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),(R Z6446 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3352,(R Z7596 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z906,(R Z4864 u100 100),Z906,Z906⟩,⟨Z1758,Z5521,Z1758,Z1758⟩,⟨Z2646,Z6704,Z2646,Z2646⟩,⟨Z3644,(R Z7720 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R (R Z5127 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2049,(R Z5754 u100 100),Z2049,Z2049⟩,⟨(R Z2887 u104 104),(R (R Z7056 u24 24) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z300,(R Z4306 u126 126),Z300,Z300⟩,⟨Z1375,Z5230,Z1375,Z1375⟩,⟨(R u45 Z2297 45),Z6200,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3067,(R Z7371 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z547 76),Z4777,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z5378 u100 100),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2518 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z936,Z4895,Z936,Z936⟩,⟨Z1819,Z5578,Z1819,Z1819⟩,⟨Z2676,Z6770,Z2676,Z2676⟩,⟨Z3741,Z7754,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4143 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R (R (R Z5146 u14 14) u78 78) u126 126),Z1190,Z1190⟩,⟨Z2156,(R Z5800 u126 126),Z2156,Z2156⟩,⟨Z2953,(R (R Z7120 u92 92) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u103 Z346 103),Z4454,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1411 u92 92),(R Z5273 u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z6272,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4806,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5405,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R Z6526 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3527,Z3527⟩⟩,⟨⟨Z985,(R (R Z5070 u14 14) u78 78),Z985,Z985⟩,⟨(R u44 Z1836 44),(R (R Z5615 u100 100) u126 126),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2743,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2743,Z2743⟩,⟨Z3813,(R Z7804 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5093 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1968,(R Z5669 u100 100),Z1968,Z1968⟩,⟨(R Z2786 u126 126),Z6871,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4173 u14 14) u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1311,(R (R Z5179 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2229,(R Z5998 u104 104),Z2229,Z2229⟩,⟨(R u63 Z3005 63),(R Z7267 u104 104),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4568 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R Z5330 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z6406 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R (R Z7569 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z823 80),Z4840,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5469 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6606 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R Z7692 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R (R Z5112 u14 14) u78 78),Z1101,Z1101⟩,⟨(R (R u103 Z2026 103) u104 104),Z5720,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2840,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z277,Z4254,Z277,Z277⟩,⟨(R Z1355 u92 92),Z5203,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2248 44),(R (R Z6122 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3047 u127 127),(R Z7343 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z528,(R (R Z4757 u14 14) u78 78),Z528,Z528⟩,⟨(R u93 Z1498 93),Z5354,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3380,(R Z7609 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z921,Z4871,Z921,Z921⟩,⟨(R Z1762 u100 100),(R Z5532 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,(R (R Z6719 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3665,(R Z7730 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4122 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z5132 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R Z5768 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7085,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z329,Z4334,Z329,Z329⟩,⟨Z1382,Z5238,Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3080,Z7386,Z3080,Z3080⟩⟩,⟨⟨Z554,Z4787,Z554,Z554⟩,⟨(R u29 Z1556 29),Z5384,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z959,(R (R Z5057 u14 14) u78 78),Z959,Z959⟩,⟨(R u44 Z1823 44),Z5593,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2680 u100 100),Z6796,(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3761,(R Z7767 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4150 u14 14) u78 78) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5152 u14 14) u78 78) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2179,Z5839,Z2179,Z2179⟩,⟨Z2964,(R Z7171 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z357,Z4470,Z357,Z357⟩,⟨Z1417,Z5292,Z1417,Z1417⟩,⟨(R u45 Z2330 45),Z6288,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7512 u92 92),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4811 u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5410 u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),Z6536,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z991,(R (R Z5075 u14 14) u78 78),Z991,Z991⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5633,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2751,(R (R Z6826 u24 24) u88 88),Z2751,Z2751⟩,⟨Z3823,(R (R Z7811 u64 64) u104 104),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,Z7840,(R u1 Z5 1)⟩,⟨Z999,(R (R Z5081 u14 14) u78 78),Z999,Z999⟩,⟨(R u109 Z1917 109),Z5643,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,Z6839,Z2764,Z2764⟩⟩,⟨⟨Z147,(R (R Z4156 u14 14) u78 78),Z147,Z147⟩,⟨Z1254,(R (R Z5159 u14 14) u78 78),Z1254,Z1254⟩,⟨(R Z2185 u108 108),Z5854,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2982,(R (R Z7215 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4500,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1426,Z5299,Z1426,Z1426⟩,⟨(R u109 Z2356 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3308,(R Z7530 u64 64),Z3308,Z3308⟩⟩,⟨⟨(R u80 Z755 80),Z4822,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5433 u100 100),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,(R (R Z7676 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5099 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1974 u104 104),Z5694,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2802 63),Z6923,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4179 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,(R (R (R Z5185 u14 14) u78 78) u126 126),Z1323,Z1323⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨(R u63 Z3017 63),Z7310,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4652,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z5340,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩,⟨Z3328,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4847 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,Z5489,Z1734,Z1734⟩,⟨(R u113 Z2613 113),(R Z6624 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R Z7703 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),(R (R Z5118 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2042,(R Z5736 u126 126),Z2042,Z2042⟩,⟨(R (R Z2862 u24 24) u64 64),Z6995,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z292,Z4272,Z292,Z292⟩,⟨Z1360,(R Z5212 u100 100),Z1360,Z1360⟩,⟨(R u44 Z2259 44),Z6182,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3052,Z7353,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4763 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1504 29),Z5367,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,Z7621,Z3413,Z3413⟩⟩,⟨⟨Z927,Z4884,Z927,Z927⟩,⟨(R Z1788 u39 39),(R Z5542 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2661,Z6734,Z2661,Z2661⟩,⟨Z3690,Z7738,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4130 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R (R (R Z5138 u14 14) u78 78) u100 100),Z1167,Z1167⟩,⟨Z2133,(R Z5776 u100 100),Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4381 u100 100),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7498,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4794,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1567 29),Z5397,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z6496 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7649 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z969,(R (R Z5062 u14 14) u78 78),Z969,Z969⟩,⟨(R u44 Z1829 44),(R Z5606 u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2714 113),Z6809,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3767,(R Z7774 u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R Z7851 u64 64),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z5085 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1937,(R Z5653 u100 100),Z1937,Z1937⟩,⟨Z2776,(R Z6848 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4164 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1287 93),(R (R (R Z5163 u14 14) u78 78) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R Z5922 u104 104),Z2189,Z2189⟩,⟨Z2992,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z390 80),Z4526,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1437 u12 12),(R Z5308 u126 126),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨(R (R Z3312 u126 126) u127 127),Z7554,(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4828 u100 100),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5447,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6572 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3589,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),Z5702,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,(R (R Z6959 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z233 65),Z4202,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5194,Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z6036,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3029,Z7323,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z499 76),(R Z4704 u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1491 93),Z5345,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6440,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3339,(R (R Z7587 u64 64) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4859 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R Z5504 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R (R Z7710 u92 92) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,(R (R Z5123 u14 14) u78 78),Z1138,Z1138⟩,⟨Z2046,Z5744,Z2046,Z2046⟩,⟨Z2868,(R Z7010 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z297 u78 78),Z4286,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1369,Z5223,Z1369,Z1369⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6190 u92 92),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3061,(R Z7362 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z544 76),Z4770,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1527 93),(R Z5375 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z932,Z4891,Z932,Z932⟩,⟨(R u103 Z1809 103),Z5555,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2669,Z6742,Z2669,Z2669⟩,⟨Z3733,(R Z7743 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4137 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),(R (R Z5143 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2150 44),(R (R Z5781 u100 100) u126 126),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2939 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,Z4442,Z343,Z343⟩,⟨(R Z1408 u92 92),Z5262,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z6256,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7503 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4801,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1581 93),(R Z5401 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z6512 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R (R Z7655 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z980,(R (R Z5067 u14 14) u78 78),Z980,Z980⟩,⟨(R u44 Z1833 44),(R Z5612 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2734,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2734,Z2734⟩,⟨Z3794,Z7794,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z5090 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1956,(R Z5666 u100 100),Z1956,Z1956⟩,⟨Z2783,(R Z6860 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4170 u14 14) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1304,(R (R Z5175 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u44 Z2199 44),(R (R Z5984 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2997 u126 126),(R (R Z7240 u92 92) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4565 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5322,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6400 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3316 u126 126),(R Z7565 u64 64),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4836 u126 126),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5454 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,(R Z7688 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2023 103),(R Z5712 u100 100),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),(R (R Z6973 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z271 u14 14),Z4234,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1351,(R Z5198 u100 100),Z1351,Z1351⟩,⟨(R u44 Z2244 44),Z6080,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3041,(R (R Z7337 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4754 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1495 93),(R Z5350 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2495 49),(R Z6448 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3355,(R Z7604 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z907,(R Z4865 u100 100),Z907,Z907⟩,⟨(R Z1759 u100 100),Z5526,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2647,(R Z6706 u64 64),Z2647,Z2647⟩,⟨Z3647,(R Z7721 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,⟨(R Z1143 u88 88),(R (R (R Z5128 u14 14) u78 78) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2050,(R Z5757 u100 100),Z2050,Z2050⟩,⟨(R Z2888 u88 88),Z7059,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z302,Z4314,Z302,Z302⟩,⟨Z1376,Z5231,Z1376,Z1376⟩,⟨(R u45 Z2301 45),Z6212,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u44 Z3068 44),(R Z7374 u104 104),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z548 76),Z4781,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1553,(R Z5379 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z941,(R Z4896 u126 126),Z941,Z941⟩,⟨(R u44 Z1820 44),(R Z5579 u126 126),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2677 u100 100),(R Z6771 u104 104),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3756,Z7756,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4146 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1191,Z1191⟩,⟨Z2170,Z5803,Z2170,Z2170⟩,⟨Z2958,(R (R Z7127 u64 64) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z347,Z4456,Z347,Z347⟩,⟨Z1412,(R (R Z5275 u100 100) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z6276,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7509 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4807,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5406 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R Z6528 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z986,(R (R (R Z5071 u14 14) u78 78) u126 126),Z986,Z986⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨Z2745,(R (R Z6823 u24 24) u88 88),Z2745,Z2745⟩,⟨Z3818,(R Z7805 u104 104),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),(R (R Z5095 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1969,Z5673,Z1969,Z1969⟩,⟨Z2787,(R Z6873 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4174 u14 14) u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1316,(R (R Z5180 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2230,(R Z6000 u104 104),Z2230,Z2230⟩,⟨(R u63 Z3006 63),(R Z7269 u104 104),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4578 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5333,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6408 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3320,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4842,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1712,(R Z5470 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z6608 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,(R Z7693 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R (R (R Z5113 u14 14) u78 78) u126 126),Z1102,Z1102⟩,⟨(R (R u103 Z2027 103) u104 104),Z5722,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2841,(R Z6982 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z283,Z4258,Z283,Z283⟩,⟨(R Z1356 u92 92),Z5204,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2250 44),(R (R Z6124 u24 24) u88 88),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3048 u127 127),(R Z7344 u92 92),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z530,(R (R (R Z4758 u14 14) u78 78) u100 100),Z530,Z530⟩,⟨(R u93 Z1499 93),Z5358,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R Z7610 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z922,Z4872,Z922,Z922⟩,⟨Z1763,Z5533,Z1763,Z1763⟩,⟨Z2652,Z6721,Z2652,Z2652⟩,⟨Z3668,(R (R Z7731 u64 64) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4123 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z5133 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5770 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7089,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z330 103),Z4336,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1383,Z5242,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,Z7395,Z3083,Z3083⟩⟩,⟨⟨Z555,Z4788,Z555,Z555⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5385,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R (R Z7643 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z960,(R (R Z5058 u14 14) u78 78),Z960,Z960⟩,⟨Z1825,(R Z5598 u100 100),Z1825,Z1825⟩,⟨Z2681,Z6803,Z2681,Z2681⟩,⟨Z3762,(R Z7770 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4151 u14 14) u78 78) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5153 u14 14) u78 78) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2180,(R Z5841 u126 126),Z2180,Z2180⟩,⟨Z2965,Z7178,Z2965,Z2965⟩⟩,⟨⟨Z360,(R Z4474 u100 100),Z360,Z360⟩,⟨Z1418,Z5294,Z1418,Z1418⟩,⟨(R u45 Z2331 45),(R Z6290 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7517 u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4815,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5415 u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6538 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3542,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z992,(R (R Z5076 u14 14) u78 78),Z992,Z992⟩,⟨(R u109 Z1905 109),Z5634,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2754,Z2754⟩,⟨Z3826,(R (R Z7814 u64 64) u104 104),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R Z7841 u64 64),(R u1 Z9 1)⟩,⟨Z1003,(R (R Z5082 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1924,Z5644,Z1924,Z1924⟩,⟨Z2770,(R Z6840 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z148,(R (R Z4161 u14 14) u78 78),Z148,Z148⟩,⟨(R u29 Z1255 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),(R Z5855 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2986,Z7217,Z2986,Z2986⟩⟩,⟨⟨Z380,Z4502,Z380,Z380⟩,⟨Z1428,Z5300,Z1428,Z1428⟩,⟨(R u109 Z2357 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3309,Z7537,Z3309,Z3309⟩⟩,⟨⟨(R u80 Z757 80),Z4823,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1642 80),Z5436,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2577 49),Z6564,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3581,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5100 u14 14) u78 78) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨(R u63 Z2805 63),(R Z6924 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4182 u14 14) u78 78) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R (R Z5187 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2236 u108 108),Z6024,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3018 63),Z7311,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4680,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z5341,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6418 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3329,(R Z7578 u92 92),Z3329,Z3329⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4849 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5490,Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,(R (R Z7706 u92 92) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5120 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2043,Z5739,Z2043,Z2043⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7001 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4274 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1362,Z5215,Z1362,Z1362⟩,⟨(R u44 Z2263 44),Z6184,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3055 44),(R Z7354 u104 104),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4764 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1505 29),Z5368,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R Z7622 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z929,Z4885,Z929,Z929⟩,⟨Z1789,(R Z5546 u100 100),Z1789,Z1789⟩,⟨Z2663,Z6735,Z2663,Z2663⟩,⟨Z3726,Z7739,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4133 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),(R (R Z5139 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2136,(R (R Z5777 u100 100) u126 126),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,Z4422,Z340,Z340⟩,⟨Z1404,Z5255,Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z6250 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7500 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4795,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5398,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),(R Z6498 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z970,(R (R (R Z5063 u14 14) u78 78) u100 100),Z970,Z970⟩,⟨Z1830,(R Z5608 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R Z6810 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3769,(R (R Z7775 u64 64) u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5086 u14 14) u78 78) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨Z2779,Z6850,Z2779,Z2779⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4165 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2193 44),Z5930,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z2993 u126 126),(R (R Z7235 u24 24) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4534,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1439 u12 12),(R Z5317 u100 100),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7556 u64 64),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4829,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5449,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),(R Z5705 u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),Z6961,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z244,(R Z4214 u100 100),Z244,Z244⟩,⟨Z1342,Z5195,Z1342,Z1342⟩,⟨(R Z2240 u108 108),(R (R Z6054 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3033,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4751 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),Z5346,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,Z7588,Z3341,Z3341⟩⟩,⟨⟨Z883,(R Z4861 u100 100),Z883,Z883⟩,⟨Z1756,Z5510,Z1756,Z1756⟩,⟨Z2628,Z6664,Z2628,Z2628⟩,⟨Z3641,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R (R Z5124 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2047,(R Z5745 u126 126),Z2047,Z2047⟩,⟨Z2871,(R Z7011 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u78 78),Z4288,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1370,(R Z5225 u100 100),Z1370,Z1370⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6192 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z7364,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4774 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1528 93),(R Z5376 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3428,(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z933,(R Z4892 u126 126),Z933,Z933⟩,⟨(R u103 Z1810 103),Z5572,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2672,(R Z6756 u104 104),Z2672,Z2672⟩,⟨Z3735,(R Z7745 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4138 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1173 u24 24),(R (R Z5144 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2151 44),Z5798,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2942,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z344 103),Z4450,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1409 u92 92),Z5265,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z6258,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7504 u24 24) u88 88) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4803 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z5403,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R Z6516 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R (R Z7658 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z983,(R (R Z5068 u14 14) u78 78),Z983,Z983⟩,⟨Z1834,(R Z5613 u100 100),Z1834,Z1834⟩,⟨Z2736,(R (R Z6819 u24 24) u88 88),Z2736,Z2736⟩,⟨Z3799,(R Z7795 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R (R Z5091 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1957,(R Z5667 u100 100),Z1957,Z1957⟩,⟨(R Z2784 u126 126),(R Z6861 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4171 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1307,(R (R (R Z5176 u14 14) u78 78) u126 126),Z1307,Z1307⟩,⟨Z2205,Z5992,Z2205,Z2205⟩,⟨(R Z2998 u126 126),Z7248,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4566 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z5327,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4838,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R (R Z7689 u92 92) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,(R (R Z5110 u14 14) u78 78),Z1091,Z1091⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5714 u100 100),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z273 u14 14),Z4236,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1353,Z5199,Z1353,Z1353⟩,⟨(R u44 Z2245 44),Z6092,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3045,(R (R Z7341 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z512,(R (R Z4755 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1496 93),Z5352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z6449 u24 24) u88 88) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,(R Z7606 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z908,(R (R Z4866 u100 100) u126 126),Z908,Z908⟩,⟨(R Z1760 u100 100),Z5527,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2648,(R Z6708 u64 64),Z2648,Z2648⟩,⟨Z3649,(R (R Z7722 u64 64) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,⟨(R Z1144 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2053 u39 39),(R Z5758 u100 100),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7066,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z308,Z4318,Z308,Z308⟩,⟨Z1380,Z5232,Z1380,Z1380⟩,⟨(R u45 Z2305 45),Z6216,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u44 Z3072 44),(R Z7375 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z550,Z4785,Z550,Z550⟩,⟨(R u29 Z1554 29),(R (R Z5380 u100 100) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z943,(R Z4899 u126 126),Z943,Z943⟩,⟨Z1821,(R Z5588 u100 100),Z1821,Z1821⟩,⟨(R Z2678 u100 100),(R Z6778 u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3758,(R Z7758 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4147 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1193,Z1193⟩,⟨Z2171,(R Z5809 u126 126),Z2171,Z2171⟩,⟨Z2959,(R Z7129 u104 104),Z2959,Z2959⟩⟩,⟨⟨Z353,Z4458,Z353,Z353⟩,⟨Z1414,Z5282,Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z6284,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u61 61),(R (R Z7510 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z724,Z4808,Z724,Z724⟩,⟨(R Z1604 u127 127),Z5408,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2554 113),(R (R Z6529 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z988,(R (R Z5073 u14 14) u78 78),Z988,Z988⟩,⟨(R u44 Z1838 44),Z5620,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2748,(R (R Z6824 u24 24) u88 88),Z2748,Z2748⟩,⟨Z3820,(R Z7806 u104 104),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R (R Z5096 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1971 u104 104),Z5675,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2789 63),(R Z6882 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4175 u14 14) u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1317,(R (R (R Z5181 u14 14) u78 78) u126 126),Z1317,Z1317⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨Z3009,(R Z7270 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z455,(R (R Z4582 u100 100) u126 126),Z455,Z455⟩,⟨(R u93 Z1484 93),Z5335,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6410,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3324,(R (R Z7572 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4843,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z5471 u100 100) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z6618 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,(R Z7694 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z61,Z3986,Z61,Z61⟩,⟨Z1114,(R (R Z5115 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5723 u126 126),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2843,(R (R Z6984 u92 92) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z285,Z4262,Z285,Z285⟩,⟨(R Z1357 u92 92),Z5205,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2253 44),(R Z6126 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3049,(R (R Z7345 u92 92) u104 104),Z3049,Z3049⟩⟩,⟨⟨Z531,(R (R Z4759 u14 14) u78 78),Z531,Z531⟩,⟨Z1500,Z5359,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R (R Z7611 u64 64) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z923,Z4873,Z923,Z923⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2653,Z6722,Z2653,Z2653⟩,⟨Z3670,(R Z7733 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4126 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z5134 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R (R Z5772 u100 100) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R (R Z7095 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z332,(R Z4362 u126 126),Z332,Z332⟩,⟨Z1386,Z5247,Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6242,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3089,(R (R Z7489 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z557,(R Z4789 u100 100),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z962,(R (R Z5059 u14 14) u78 78),Z962,Z962⟩,⟨(R u44 Z1826 44),Z5601,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z7771 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5154 u14 14) u78 78) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2182,Z5844,Z2182,Z2182⟩,⟨Z2970,(R Z7180 u104 104),Z2970,Z2970⟩⟩,⟨⟨Z366,(R Z4476 u100 100),Z366,Z366⟩,⟨Z1420,Z5295,Z1420,Z1420⟩,⟨(R u45 Z2332 45),(R Z6292 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7521 u64 64) u92 92),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4816 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5421 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6540 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,(R (R Z7673 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z993,(R (R Z5077 u14 14) u78 78),Z993,Z993⟩,⟨(R u109 Z1906 109),Z5635,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2755,(R Z6829 u92 92),Z2755,Z2755⟩,⟨Z3827,(R Z7815 u104 104),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36205 ok36205)
