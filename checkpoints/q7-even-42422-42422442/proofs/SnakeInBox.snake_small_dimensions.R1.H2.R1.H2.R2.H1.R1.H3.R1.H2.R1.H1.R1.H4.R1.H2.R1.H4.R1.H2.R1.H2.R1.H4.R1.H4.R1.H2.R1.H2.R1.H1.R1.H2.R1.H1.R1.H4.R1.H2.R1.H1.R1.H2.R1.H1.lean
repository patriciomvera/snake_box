import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29392 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 8781695115361749106744) (lf 155653)) (node (lf 3154468875) (lf 7895981168451274506268) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 9298113875234985246772) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823949) (lf 1044909887320129544) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 109961364447366) (lf 954870333990141982) (lf 17181802604) (lf 109961364447366)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 8265096220299510841420) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 6125057699778824273932) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840616371656237074) (lf 1008911876090257472) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107974297) (lf 954862082686615592) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 1130512367651176462) (lf 1728667) (lf 1728667)) (node (lf 141304224686273) (lf 129751902421006) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999903581552459926) (lf 8855148807692109463576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 123156845821996) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 13154607172) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 7305793448880598712356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 878287699444989976) (lf 8560226106682844512324) (lf 1597587)) (node (lf 15906218155) (lf 7896017197248293535772) (lf 15906218155) (lf 15906218155)) (node (lf 1044949476249747592) (lf 112162400469046) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584210991) (lf 9002758780282980319240) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 548904) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675319574692) (lf 7822230222052832739358) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8929188018558074372242) (lf 138554572243056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041811574325428) (lf 9076626823570268815372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782161559) (lf 1008918473160097859) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 1135017065582231592) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 138004547862548) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 1044926379994693652) (lf 3514795) (lf 3514795))) (node (node (lf 532505) (lf 8264952076524132401176) (lf 532505) (lf 532505)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 140754334302278) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 1153056755543883812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 882795696314450053) (lf 864780749122306076) (lf 8560226107782356140102) (lf 882795696314450053)) (node (lf 11745452175) (lf 9298023790048298139676) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 8265042170506912530496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792527921232) (lf 1153029265873731592) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 109961766567966) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617996332616565440534) (lf 1130512367248523272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913385) (lf 8707908114877520871436) (lf 7986913385) (lf 7986913385))) (node (node (lf 13745439023113) (lf 963886879429279828) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 1135030259721961512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1130534359360454692) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 16509747220) (lf 3473695) (lf 3473695))) (node (node (lf 810742502000967812) (lf 138548666662936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 8855401021365870575662) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584161865) (lf 16846340214) (lf 7584161865) (lf 7584161865)) (node (lf 3359067) (lf 127554489745446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 89620801191966) (lf 8707908152260916215888) (lf 11208417415)) (node (lf 16107700396) (lf 8265105201110486532124) (lf 16107700396) (lf 16107700396)) (node (lf 8707854109071898132676) (lf 8265060189303468556360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145169) (lf 8707908112678497615880) (lf 16175145169) (lf 16175145169))) (node (node (lf 663561) (lf 1008905279020490804) (lf 663561) (lf 663561)) (node (lf 31339772813337) (lf 8855401012569777553438) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 1130517865075179532) (lf 761883) (lf 761883)) (node (lf 1711436585126035516) (lf 9076536752677232869390) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1286299) (lf 7526974227183351070744) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 7379562415175108132908) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 1153056754604359702) (lf 3375405) (lf 3375405))) (node (node (lf 8486322024707295297670) (lf 8855148809891132719132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 8265042163909842763828) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 630578715964833800) (lf 15906726059) (lf 15906726059)) (node (lf 3178857) (lf 7674737348549831868472) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1153051259327840312) (lf 1106053)) (node (lf 15772000427) (lf 6715398554930970476572) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 9298167918430513791028) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 82472499068936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 1080971123556745246) (lf 17181884534) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 8855211861385427648542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 8855401037858544992332) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 9076536751577721241612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447000599) (lf 918844288233209928) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897460) (lf 963870381587218472) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 141304157569216) (lf 17181032462) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 253981) (lf 1008889885857480728) (lf 253981) (lf 253981)) (node (lf 12819292319) (lf 8265105209906579554348) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 1130534361507938372) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 864774695835664408) (lf 129755526299716) (lf 4630585349)) (node (lf 15906218125) (lf 7084369465202851627036) (lf 15906218125) (lf 15906218125)) (node (lf 15772246155) (lf 117659958689846) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 101164197019656) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093893) (lf 131954482479144) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 7084369466302363254814) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879316) (lf 8855446079352376918102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974935) (lf 108861046964236) (lf 974935) (lf 974935))) (node (node (lf 100615985488007) (lf 1135019269370642508) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 1080976068271767592) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1130517865746268182) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 1098979471933243412) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 105563317338136) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1130533262801600592) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 8560118003799113007142) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 918820090991370268) (lf 129755660517446) (lf 4764803079)) (node (lf 16040583343) (lf 7896125283639350624284) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 8855355995265201438784) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363561) (lf 1153030365385375752) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95668115988618) (lf 11678277678) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015642742935) (lf 8265060166213724373022) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 206716105818216) (lf 8781713105571002810380) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1677893641) (lf 1135023667417153620) (lf 1677893641) (lf 1677893641)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 1130511269750145062) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 140753461166100) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 9298167903037351002136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 7527091336166825705524) (lf 125907840311429) (lf 125907840311429)) (node (lf 108807456308923179341512744) (lf 1130537662458789992) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490139) (lf 8707908129171172032550) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751537159) (lf 810737553727979550) (lf 9076870055333542608976) (lf 2751537159)) (node (lf 12282405043) (lf 9298239962830412316700) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 138551887888456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1153055654153191432) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 810742494416699432) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765570287955020955674) (lf 1130531059214909452) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224719037) (lf 1153012773601722382) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 8265006130714777223212) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1130512370469748792) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 91270471270436) (lf 3506477) (lf 3506477))) (node (node (lf 31338833174537) (lf 864776894657396764) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 7822338320538517733428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930667) (lf 7231754255613330292744) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309933) (lf 8781541992974418231352) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1153055657374416952) (lf 1597573)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7822284278442500816950) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298240007368016167116) (lf 90169080578056) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 94568939094056) (lf 1153055660595642472) (lf 13624500363)) (node (lf 134702591025331) (lf 95668115193886) (lf 134702591025331) (lf 134702591025331)) (node (lf 1080987069898653896) (lf 123159530176596) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104664461493) (lf 8707610877302113878028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87421443301523) (lf 1080973874818842696) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 918839882200645672) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 140747891392526) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 9076870019049658892302) (lf 3162371) (lf 3162371))) (node (node (lf 4362330137) (lf 7822194189957278826520) (lf 4362330137) (lf 4362330137)) (node (lf 12953575609) (lf 98967723868206) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 1130517868967493702) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 711654507528044572) (lf 17181474884) (lf 4630683653)) (node (lf 61026049810471) (lf 7896026204447548293148) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 8265096208204882935862) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407344877742) (lf 9002839845076273135624) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918820095354028164) (lf 864785690951942188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855654) (lf 8855256897381701435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960574963908) (lf 137997836255240) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986667575) (lf 9002947933666353479692) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 16107044904) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 747687708499165220) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 13288128532) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 9298059816646293913624) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 140754334384208) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 9076626837863919976486) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 17181491270) (lf 4765048839)) (node (lf 12953444525) (lf 116558702215196) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 123158187999296) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 9076734907762302648328) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 122893) (lf 1080971124630487086) (lf 122893) (lf 122893)) (node (lf 9076653869361651925158) (lf 117658348077086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 140754333794312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 206715971502136) (lf 1153052355886694412) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 101715094462601) (lf 1135039055815114819) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 7822230229749414133804) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 1130517866820010022) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 108861718052886) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 6641539521041959993372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 7527136372163099492404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957033582820) (lf 140754334613612) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440993) (lf 1153051258119880742) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 878307491057238046) (lf 1153056758496673872) (lf 40134926082057)) (node (lf 16308953267) (lf 10603528222) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 8855446071655795523656) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 8707502790911056789516) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 918839882200670272) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543157) (lf 1008900880973791272) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130538755796418572) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 1153029266276384782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120956816408716) (lf 6346391613663047041048) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592287) (lf 8265042159511796252716) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 1153012775078117412) (lf 3391797) (lf 3391797))) (node (node (lf 57728185999397) (lf 963856087935942684) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 9298077846437966217268) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722466349) (lf 8707493781512778776584) (lf 62129722466349) (lf 62129722466349)) (node (lf 3441009) (lf 9002947957855609290808) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 8560181070686570725444) (lf 1597575)) (node (lf 11068532857727317475340) (lf 7084360458003596869660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747652) (lf 9298023804341949300790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298226494919463764140) (lf 6789149491433807593480) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167620109) (lf 109964249595944) (lf 1153056760912593012) (lf 5167620109)) (node (lf 846777897163571364) (lf 9297942726354516951070) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 7674674273965792755724) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615985504407) (lf 954875276826345507) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 918844280247222312) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 138001863180308) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 10066509844) (lf 3326211) (lf 3326211))) (node (node (lf 4362313753) (lf 6715425574329711493144) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 100067235512366) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 1130533262130511942) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1153049058962374692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 774704902311346204) (lf 1153051260133146692) (lf 13221568645)) (node (lf 11142328842320922066958) (lf 105563585773596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 8855446061760190873654) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 7674728314962298044424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453707908) (lf 11543273516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730988573316399126) (lf 7822284265248361283614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134155184283844) (lf 747682759421771784) (lf 134155184283844) (lf 134155184283844)) (node (lf 135805928128694) (lf 129751768203276) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7896026205551489900678) (lf 16107724912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 1080980466318344232) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1044925283906158628) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 1107999865461932052) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 116558433779736) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 7896161322331974303790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 16846258284) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 8560172046994641551398) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 1080949679992627228) (lf 129756331606096) (lf 13355786375)) (node (lf 12886327468) (lf 138548935098396) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629957) (lf 9298113881832055013440) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 130851011411976) (lf 17248952557) (lf 17248952557))) (node (node (lf 663567) (lf 13087703092) (lf 663567) (lf 663567)) (node (lf 9076653868811560468630) (lf 7896161313535881281566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 6125057700878335901710) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640520) (lf 6346382606463792283672) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 127553416003606) (lf 3326247) (lf 3326247))) (node (node (lf 819750800901554310) (lf 86871887822876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47833655336967) (lf 8855301945472603127860) (lf 47833655336967) (lf 47833655336967)) (node (lf 131957033566408) (lf 140753863868443) (lf 131957033566408) (lf 131957033566408)) (node (lf 3162467) (lf 7305793459875714990136) (lf 3162467) (lf 3162467)))) (node (node (node (lf 83572078723204) (lf 10940039198) (lf 135255500439656) (lf 83572078723204)) (node (lf 31339638579237) (lf 1080950779504033822) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 123158993305676) (lf 6510223433) (lf 6510223433)) (node (lf 8389566579) (lf 1044912086343385100) (lf 8389566579) (lf 8389566579))) (node (node (lf 29139004465157) (lf 954868685058244672) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543129) (lf 1008901980485435432) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 210014640521278) (lf 8781587005880947834894) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2080563215) (lf 7526983234382605828120) (lf 2080563215) (lf 2080563215)) (node (lf 516151) (lf 8265060173910305767468) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1130537659237564472) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 8707691955289546227748) (lf 3408183) (lf 3408183))) (node (node (lf 10920940896786378440740) (lf 6420241642551826022428) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 131953475846196) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639757) (lf 9076437670186895654920) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375481) (lf 129754720993336) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 9003056044246666379320) (lf 155655)) (node (lf 7181033515) (lf 8264916049926136627228) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 8265105214304626065460) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091597) (lf 1062924286098046984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 109961364447364) (lf 963859941058854942) (lf 135255903092846) (lf 109961364447364)) (node (lf 64325255864341) (lf 94568603549726) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 8855392030659290234956) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564533) (lf 6789140486433576091660) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840616371656237060) (lf 1080969474624847936) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115288719513) (lf 1008905279020367912) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1130517865209397262) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 130851414065166) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999903581552459918) (lf 9297870665461944008728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 138550008840236) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 16845930564) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 107763145932836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 734173610880778264) (lf 8707800059272789360708) (lf 7158066364012550996100)) (node (lf 12684992677) (lf 8264952078723155656732) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249731208) (lf 7896125297933001785398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192090799) (lf 1153012773199069192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093899) (lf 1597480) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098981675520925860) (lf 7896017198347805163550) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1153022669072302092) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1080976068271767619) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 13690830888) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 138005084798996) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 936849882931986452) (lf 3547567) (lf 3547567))) (node (node (lf 794649) (lf 7084369463003828371480) (lf 794649) (lf 794649)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 16846028880) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 7305739406784581795878) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 864776894858919964) (lf 8707800060372300988486) (lf 1006706695)) (node (lf 12819226791) (lf 109961632350236) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939107644646129676) (lf 112163071557696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192107241) (lf 7674737322161552801800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206178758790) (lf 810743601377476654) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 112160789856286) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 1130517864806744072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913337) (lf 8781695091172493295628) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301653) (lf 1008922871206674499) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 1135039055815114792) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1098968476816801819) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 2097172) (lf 3490079) (lf 3490079))) (node (node (lf 1026919682631049378) (lf 8265096191712208519192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 9298167915131978907694) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161833) (lf 2097403) (lf 7584161833) (lf 7584161833)) (node (lf 3391835) (lf 129753513033766) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 774708756708950046) (lf 1153049061915164752) (lf 13355901063)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 117661166649416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248952529) (lf 9003056017858387312648) (lf 17248952529) (lf 17248952529))) (node (node (lf 1225023080049508360) (lf 1135006073083625524) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655861) (lf 8855446048566051340318) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 10403020812) (lf 778315) (lf 778315)) (node (lf 14020088509751603462204) (lf 1153011674090078222) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302683) (lf 85772107743256) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1107976778201088038) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 6789149506826970382372) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174565) (lf 9297870667660967264284) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 8855337974269622157364) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 6051162634893771505672) (lf 15772246187) (lf 15772246187)) (node (lf 3211625) (lf 108863999754296) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 9076870042139403075640) (lf 1138821)) (node (lf 11745452171) (lf 7084333436405832597532) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 9298239976024551850036) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 8781325793804024987656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 1134996726899245086) (lf 9076870068527682142312) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 9297933719155262193694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 8855446073854818779212) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104664576181) (lf 1153011673955860492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717040857240) (lf 1008906378532012072) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321749) (lf 1130533258372415502) (lf 6510321749) (lf 6510321749)) (node (lf 141304157438144) (lf 8707908115977032499214) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 4362330141) (lf 6641602569237720039448) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 8855446056262632734764) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130537660042870852) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 129753378816036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 10201096216) (lf 130855037943876) (lf 1409392645)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 123157516910646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913796782) (lf 8560117987306438590472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835717) (lf 138551552344104) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258023) (lf 100066161770526) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 9298167937122211463254) (lf 134704470319301) (lf 134704470319301)) (node (lf 974903) (lf 114358605185036) (lf 974903) (lf 974903))) (node (node (lf 118208171532423) (lf 14227767363) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 1135019264605519912) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 10403102742) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 1107986671322202132) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 8265006119719660945432) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 112161863598126) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1130534362313244752) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 8707691956389057855526) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543626759) (lf 918841536836894748) (lf 130855172161606) (lf 1543626759)) (node (lf 16040452239) (lf 8265060165114212745244) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 9298077853035035983936) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194345) (lf 114358336749576) (lf 16175194345) (lf 16175194345))) (node (node (lf 95668115988614) (lf 11677491246) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802505322663) (lf 8855355976573503766558) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1130531058946473992) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825528) (lf 9003074034455920082956) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825410069) (lf 1080981565829988419) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 891803996086911014) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227941) (lf 140753998102548) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 711654505716105244) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7896026217641687826484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 1130538761970434152) (lf 132506789404873) (lf 132506789404873)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751668233) (lf 810734798842003486) (lf 1153052360450097232) (lf 2751668233)) (node (lf 12148170899) (lf 810734797835272222) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 8265096218100487585864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 1153056753664835592) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 900814488306286632) (lf 3825655849) (lf 3825655849)) (node (lf 1827037) (lf 1130533258238197772) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 101164599672846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946329101) (lf 8855139800492854706200) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130517868027969592) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 8560036937906308562980) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999399) (lf 918820090991149084) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 7896125296833490157620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478765) (lf 7305541231908302716936) (lf 68726792478765) (lf 68726792478765)) (node (lf 3285391) (lf 1153030368606601272) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1153056756886061112) (lf 1138823)) (node (lf 59926403964965) (lf 8855220867485170778140) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7896071254737473241142) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368016167084) (lf 8560027915313891016712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 107213926793256) (lf 1153056760107286632) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 7822203200455068467230) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 9002758782482003574796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615582834835) (lf 1135017070347386952) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 12885426216) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 140754333843470) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1153052356020912142) (lf 3187075) (lf 3187075))) (node (node (lf 532511) (lf 8264916047727113371672) (lf 532511) (lf 532511)) (node (lf 141300197744825) (lf 7896017207143898185774) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 13288824902) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 8781695104366632828964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 878288799225069596) (lf 8707908145663846449220) (lf 4630814725)) (node (lf 61026049777679) (lf 8264961085922410414108) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9298113876334496874550) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 9076626821371245559816) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 900827139401121836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 9297978755151535980574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184283858) (lf 738675560167014408) (lf 134155184283858) (lf 134155184283858)) (node (lf 135805189939383) (lf 9076734909961325903884) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 16912449576) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 13959299092) (lf 3277079) (lf 3277079))) (node (node (lf 1400995) (lf 112160387203096) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 123156980039726) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 15570526312) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 1153022670817132582) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 954848888547205148) (lf 9076843028238220197958) (lf 9597689991)) (node (lf 16174669997) (lf 117658213859356) (lf 16174669997) (lf 16174669997)) (node (lf 114912724033677) (lf 131954281152576) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 1153035862943596552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435940877) (lf 864790095440904244) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1130481581190922252) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 1153055654421626892) (lf 2072827) (lf 2072827))) (node (node (lf 101165338640520) (lf 1135039060579942512) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 11141341222) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 114359276273686) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952352403462) (lf 6715326497336932417564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 105565196386356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461640) (lf 1108016360619688046) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473761) (lf 9076870032243798425638) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79791760605869319544422404) (lf 918823944785068062) (lf 129757942218856) (lf 79791760605869319544422404)) (node (lf 16308920467) (lf 954849988058611742) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 9298167929425630068808) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 1152999579327774732) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 1080958476085461032) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 140754333827084) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 108861181181966) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120958896808090) (lf 6420178589958019465240) (lf 120958896808090) (lf 120958896808090)) (node (lf 532543) (lf 112161729380396) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 7305739405685070168100) (lf 3424565) (lf 3424565))) (node (node (lf 57727112224777) (lf 1008892084880736284) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 116560312827956) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 1152998479547695112) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457393) (lf 9076734934150581715000) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 9002902928456405270596) (lf 1204363)) (node (lf 11068532865973856059404) (lf 7527082315773431414812) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 936859236700815496) (lf 109963377180726) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007367613317292) (lf 91268592222216) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167751181) (lf 112155286634531) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759972) (lf 7084360459103108497438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513849524) (lf 101164465455116) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171548823) (lf 954875276826345539) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 13422362664) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 138001997414420) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 747687700647411732) (lf 3416479) (lf 3416479))) (node (node (lf 532509) (lf 7084360455804573614104) (lf 532509) (lf 532509)) (node (lf 17248559293) (lf 7896026214343152943150) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 1130534361642156102) (lf 7449944167) (lf 7449944167)) (node (lf 3162439) (lf 1153051257985663012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 783715955829489692) (lf 1153055658179723332) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 7822284264148849655836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 9298167919530025418806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 107761266884616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 8265006123018195828766) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 134149814779916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 16912769148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 1135023662652096552) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 1130531060825522212) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 15570108436) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414891845003001860) (lf 117657945423896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 15973179502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 108862791794726) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 1080971123422527516) (lf 134154378182736) (lf 10134610055)) (node (lf 16107552940) (lf 8265096193911231774748) (lf 16107552940) (lf 16107552940)) (node (lf 121509793800333) (lf 9298167925027583557696) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177937) (lf 134149546344456) (lf 16175177937) (lf 16175177937))) (node (node (lf 106505) (lf 954862087988478004) (lf 106505) (lf 106505)) (node (lf 1515577) (lf 8265096195010743402526) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 828747552983023628) (lf 778333) (lf 778333)) (node (lf 1711436585663037532) (lf 6789140487533087719438) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12349284488) (lf 6420169582758764707864) (lf 12349284488) (lf 12349284488)) (node (lf 12953559197) (lf 7527091331768779194412) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1130533259983028262) (lf 1892581) (lf 1892581)) (node (lf 3375401) (lf 129752439291926) (lf 3375401) (lf 3375401))) (node (node (lf 1035927981531652258) (lf 7822131141761518780444) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 9298023803242437673012) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 140754334679156) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 107764488110136) (lf 3195235) (lf 3195235)))) (node (node (node (lf 900803497552822404) (lf 10603749406) (lf 17181769832) (lf 900803497552822404)) (node (lf 31339638579221) (lf 1134993975837786142) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965257) (lf 131955086458956) (lf 7583965257) (lf 7583965257)) (node (lf 7852679253) (lf 1062926485121302540) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 954868679756505152) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 819754091852234792) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 828747553117241358) (lf 1826971) (lf 1826971)) (node (lf 210014103650366) (lf 9076734911060837531662) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 140754334187576) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9002839860469435924516) (lf 3424567) (lf 3424567))) (node (node (lf 10920940896786378424328) (lf 6715389547731715719196) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 138550545711156) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 1152999579059339272) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408249) (lf 134152767569976) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 9076843020541638803512) (lf 155659)) (node (lf 11745468587) (lf 8855211860285916020764) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 8855401024664405458996) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091565) (lf 1098953083653881864) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 135256305746036) (lf 1006739467)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 9298113888429124780108) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 1080969471201927232) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 1135006070465789992) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 10403037198) (lf 1663131) (lf 1663131)) (node (lf 141303419248833) (lf 134149948997646) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8191210140077751713934) (lf 810731499300388888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7896161321232462676012) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (node (lf 3440955) (lf 108862657576996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 878288798956634136) (lf 1153035866970128452) (lf 1089541)) (node (lf 11611185293) (lf 8855247889082935050268) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 8265060179407863906358) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 7305739390291907379208) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835723) (lf 116561319460904) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 8264952079822667284510) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 974963) (lf 107761535320076) (lf 974963) (lf 974963))) (node (node (lf 118208171532435) (lf 1080976073842098252) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 954875276826345512) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 17181925396) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 12348489748) (lf 3383707) (lf 3383707))) (node (node (lf 794689) (lf 100065759117336) (lf 794689) (lf 794689)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1044949473161969744) (lf 6912794663) (lf 6912794663)) (node (lf 3375437) (lf 7674674288259443916838) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543577607) (lf 878307490923020316) (lf 1153035867104346182) (lf 1543577607)) (node (lf 11745419407) (lf 112160655638556) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114897932) (lf 7822338327135587500096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363565) (lf 108860778528776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86871016292486) (lf 819750800632234030) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418983) (lf 7822338308443889827870) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 10402988040) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 9076842996352382992396) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910025) (lf 1080980466318344259) (lf 1677910025) (lf 1677910025)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 140754334023716) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 1099005860212703252) (lf 3178785) (lf 3178785))) (node (node (lf 1026915284114751620) (lf 8265105198911463276568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 9298239972726016966702) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 1130533264412213352) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440987) (lf 135251071254566) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13356032135) (lf 878296495940796446) (lf 9003074071839315427408) (lf 13356032135)) (node (lf 3691421747) (lf 8855446047466539712540) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 123158724870216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 1153049057083326472) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 1135014320561684532) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9298167906335885885470) (lf 35737953558569) (lf 35737953558569)) (node (lf 778267) (lf 16845471756) (lf 778267) (lf 778267)) (node (lf 141304224719085) (lf 6789149494732342476814) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 7822122132363240767512) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 140754334040102) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 7231871364596804927524) (lf 3440941) (lf 3440941))) (node (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 9298059832039456702516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 6124949611188743929864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 8560181064089500958776) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1153052358839484472) (lf 1204357)) (node (lf 15772016811) (lf 7527055294175667142684) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 7527136373262611120182) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 6125057697579801018376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 1134993975838007326) (lf 1153052362060709992) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 6715398556030482104350) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430988) (lf 9298167931624653324364) (lf 131956429430988) (lf 131956429430988)) (node (lf 134706483601589) (lf 6789149493632830849036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832446984199) (lf 13423370312) (lf 47832446984199) (lf 47832446984199)) (node (lf 105565532897432) (lf 1080963973643681832) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 1157563658807279808) (lf 8781695092272004923406) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6509813789) (lf 7379472332187444281368) (lf 6509813789) (lf 6509813789)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 135250937036836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 134153572876356) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 131957436268718) (lf 8707691939896383438856) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112711552966797) (lf 783720904101576748) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 7896026205547059920926) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 9298240000213807661152) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 8560226075896518934540) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 14362001448) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 16845553686) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 13153894420) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 9298023787849274884120) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1130537660848177232) (lf 15638257831) (lf 15638257831)) (node (lf 3244369) (lf 8781478932684030279718) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 134153707094086) (lf 4764852231)) (node (lf 96218744414351) (lf 8855355975473992138780) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952559) (lf 8560226073697495678984) (lf 17248952559) (lf 17248952559))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 9298077834343338311710) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716105818168) (lf 1153051256375050252) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 31337759285257) (lf 1135024762163740739) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 7379508371979579588652) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 1130512369261789222) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260709) (lf 8781478923887937257494) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 6346391615862070296604) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 8264961099116549947444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789388489) (lf 140754334580840) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375457) (lf 9003056034351061729318) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899151881) (lf 864780749256523806) (lf 9076897076931306881104) (lf 4899151881)) (node (lf 16308936883) (lf 819741997224230942) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 9298113886230101524552) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 6124958620587021942796) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 918828887084204072) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 1130534357749841932) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 1153022669206519822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 9297861658262689251352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 9298023798844391161900) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 16845832248) (lf 1990891) (lf 1990891)) (node (lf 3408175) (lf 8707610890496253411364) (lf 3408175) (lf 3408175))) (node (node (lf 57727112241161) (lf 10469310492) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 8265060178308352278580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 7674476113383164837896) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375473) (lf 114361557975096) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 7674737355146901635140) (lf 1204359)) (node (lf 11068316684945203691532) (lf 9297942725255005323292) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 8265006136212335362102) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 9002749773083725561864) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 95668450738216) (lf 1153055660864077932) (lf 1155085)) (node (lf 103916265447589) (lf 7895990176750040891422) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 9076545758776975998988) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118207768879251) (lf 13690830915) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 1008911876090232872) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 137999849668628) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 1153056754067488782) (lf 3195139) (lf 3195139))) (node (node (lf 794655) (lf 95667712540696) (lf 794655) (lf 794655)) (node (lf 17248559295) (lf 8264952088618760306734) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 16845946950) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 9003056033251550101540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 89620666974236) (lf 9076843027138708570180) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 9297978754052024352796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 8265105215404137693238) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 1153022668803866632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828892453707914) (lf 918841537910636588) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104703966975552176150) (lf 7527136360068471586846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134154714497220) (lf 1130493675550572552) (lf 134154714497220) (lf 134154714497220)) (node (lf 135805928259798) (lf 1153035863212032012) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7896026205551489900690) (lf 16107462768) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 963886874261880872) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 828752501791981604) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 1044949469739221012) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 8265060162915189489688) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 131953073193006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 16846225512) (lf 16577781959) (lf 16577781959)) (node (lf 3473749) (lf 7305793449980110340134) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10134560903) (lf 963856087936163868) (lf 1153049061244076102) (lf 10134560903)) (node (lf 16174817455) (lf 123155772080156) (lf 16174817455) (lf 16174817455)) (node (lf 130306960662733) (lf 138551351017536) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177961) (lf 127552476479496) (lf 16175177961) (lf 16175177961))) (node (node (lf 122889) (lf 864790088998453300) (lf 122889) (lf 122889)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 137998104690700) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 1153056753933271052) (lf 2056435) (lf 2056435))) (node (node (lf 10268885128) (lf 5829873772398985314328) (lf 10268885128) (lf 10268885128)) (node (lf 8389107741) (lf 8855247897879028072492) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668560) (lf 16845684774) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 8560226081394077073430) (lf 3260711) (lf 3260711))) (node (node (lf 100617059360903) (lf 7084261378811794538524) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 1130538762373087342) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490145) (lf 9076897053841562697766) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187370119) (lf 918821190502998046) (lf 130857453863016) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 963857187447570462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 116561923440716) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 828739301008375820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 1135001672419213352) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 738675560569667598) (lf 1827027) (lf 1827027)) (node (lf 210014640652382) (lf 114358739402766) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 990895282651873420) (lf 6641539518842936737816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 7822338316140471222316) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1071957876786708536) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 101166076067876) (lf 3522869) (lf 3522869))) (node (node (lf 57728185999369) (lf 1080949679992406044) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 117659824472116) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016382146554406048989228) (lf 6789041405042750504968) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3482023) (lf 1153035866164822072) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1153030369411907652) (lf 1335435)) (node (lf 11068532865973856010252) (lf 98966515908636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 7896107283534492270646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 112163272884264) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925874) (lf 7527082316872943042590) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134419) (lf 131956428636256) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 8560117989505461846028) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834823) (lf 954875284275494988) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 954873077803057192) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 138002668584980) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 11006148628) (lf 3449251) (lf 3449251))) (node (node (lf 794653) (lf 7379508360984463310872) (lf 794653) (lf 794653)) (node (lf 17248559289) (lf 8264961095818015064110) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 1130537660177088582) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 9076897052742051069988) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 1153056757691367492) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 8265006121918684200988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344237589254090412032012) (lf 7527172407557188288576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657386792662171728) (lf 8560172030501967134728) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3154370575) (lf 1008900880973979692) (lf 3154370575) (lf 3154370575)) (node (lf 101717107859607) (lf 8855301933377975222302) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 828747552714588168) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805122822326) (lf 135249326424076) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 1080981565829988392) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 1130533259848810532) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 15838576660) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 9298113871936450363438) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 16846274670) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 8560226090190170095654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 1134992876326379548) (lf 135253889826896) (lf 11208351879)) (node (lf 131954281660588) (lf 8855392004271011168284) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886822541) (lf 9298239982621621616704) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314385) (lf 135249057988616) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435924489) (lf 954870335466537012) (lf 5435924489) (lf 5435924489)) (node (lf 35737953558581) (lf 8855392005370522796062) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1130511268005314572) (lf 761939) (lf 761939)) (node (lf 1711436585663037500) (lf 90169483231246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 237595) (lf 6715317487938654404632) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 7896026213243641315372) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 135249997512726) (lf 3424553) (lf 3424553))) (node (node (lf 1035923583015338118) (lf 7895918118056491204636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 7527172400960118521908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 140753998102555) (lf 16040960235) (lf 16040960235)) (node (lf 3309923) (lf 9076680890955053170744) (lf 3309923) (lf 3309923)))) (node (node (node (lf 109960357789828) (lf 13087522846) (lf 134156257230956) (lf 109960357789828)) (node (lf 64324987412501) (lf 6641602572536254922782) (lf 64324987412501) (lf 64324987412501)) (node (lf 7584096337) (lf 138552156323916) (lf 7584096337) (lf 7584096337)) (node (lf 7852679221) (lf 1098955282677137420) (lf 7852679221) (lf 7852679221))) (node (node (lf 83417800140907063963435012) (lf 963875879145463872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94298575369917379513745432) (lf 918833285130780712) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728715) (lf 1130504671069667342) (lf 1728715) (lf 1728715)) (node (lf 1720439936224313406) (lf 1153035863346249742) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 855771350710796430) (lf 7822131139562495524888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 116559775957036) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149)) (node (lf 3473719) (lf 9076626836764408348708) (lf 3473719) (lf 3473719))) (node (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 7896161325630509187124) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 828737101985120264) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424633) (lf 135252279214136) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 1153049060304551992) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 9297933718055750565916) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 8855446060660679245876) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057627309) (lf 6789077433839769534472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 1080950779504255006) (lf 17181868148) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 8264916051025648255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 8265105227498765598796) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329169461) (lf 9002749775282748817420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836387863) (lf 1135012667535679552) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845495992472) (lf 918834384642424872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569248) (lf 135249460641806) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2080612377) (lf 10200875032) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 8265096202707324796972) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645)) (node (lf 3473723) (lf 114360215797796) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 127556503011396) (lf 1409359877)) (node (lf 15906218149) (lf 9297969746852769595420) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 116560447045686) (lf 13758980235) (lf 13758980235)) (node (lf 131957436268774) (lf 7674674271766769500168) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95118293049477) (lf 123158389325864) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 9297969747952281223198) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 9298239993616737894484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896983) (lf 8560172032700990390284) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782145171) (lf 1135019264605519939) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 1008918473160097832) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 1062950674377408532) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207314882584) (lf 8264961083723387158552) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 101166210285606) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 900827138327379996) (lf 127556637229126) (lf 2617319431)) (node (lf 16040452263) (lf 7822338307344378200092) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194349) (lf 8560181037701221892104) (lf 16175194349) (lf 16175194349))) (node (node (lf 95667109314694) (lf 864786796906020910) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 7896125284738862252062) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 16845438984) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597305) (lf 1153049057351761932) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410071) (lf 1135023665269669972) (lf 3825410071) (lf 3825410071)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 828753601303609382) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 1108013059601661972) (lf 3178789) (lf 3178789))) (node (node (lf 1026919682161262724) (lf 8855446045267516456984) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047028777) (lf 1130534363923857512) (lf 7047028777) (lf 7047028777)) (node (lf 3473755) (lf 17181229094) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 783715955963707422) (lf 1153051260938453072) (lf 1122313)) (node (lf 7717953587) (lf 9298167905236374257692) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132620) (lf 131954818023496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 9076870015751124008968) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 864791188510081078) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 9298239963929923944478) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1044920335097200652) (lf 680011) (lf 680011)) (node (lf 141304224719069) (lf 9002758783581515202574) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269899) (lf 7895909108658213191704) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1130511270958104632) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 7305658340891777351716) (lf 3457325) (lf 3457325))) (node (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 112162266251316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 6789032397843495747592) (lf 1941613) (lf 1941613)) (node (lf 3244397) (lf 8707755016679445807160) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 9076897063737167347768) (lf 1335429)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 105565330604086) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 6789140484234552836104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 1135014319085289502) (lf 9076897090125446414440) (lf 13624270987)) (node (lf 101716973740197) (lf 7527055295275178770462) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430984) (lf 117661971955796) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104664461525) (lf 7674593209172499939340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84023517546404981246148614) (lf 954873085252239432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532881048) (lf 1135007169977434152) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 1130534357884059662) (lf 8389402717) (lf 8389402717)) (node (lf 141303352131776) (lf 1153051256509267982) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 253977) (lf 94568200896536) (lf 253977) (lf 253977)) (node (lf 1441187619047702584) (lf 7084360467899201519662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 140754334285892) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 17181212708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 734173611149213724) (lf 135253084520516) (lf 2483200005)) (node (lf 1433647) (lf 7822239228152575868956) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 138550679928886) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957436235950) (lf 8781478916191355863048) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 1130480481410842632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896951) (lf 8707800028486463782924) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782145159) (lf 15033720928) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 15033172008) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 747687700647411739) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 1044942872669356052) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1130538760359821392) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 9002839861568947552294) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 135253218738246) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 9298077833243826683932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 117660629778496) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194321) (lf 8707800026287440527368) (lf 16175194321) (lf 16175194321))) (node (node (lf 1006739465) (lf 1008901984982138926) (lf 1006739465) (lf 1006739465)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1130537656016338952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716105719864) (lf 9076870017950147264524) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3825410057) (lf 1135030259721961539) (lf 3825410057) (lf 3825410057)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095056) (lf 936839992360697894) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 107762206408726) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 6420178592157042720796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 9297978767246163886132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 1130537662727225452) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408225) (lf 1153049059096592422) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899282953) (lf 864777994370547742) (lf 1153055658985029712) (lf 4899282953)) (node (lf 12282388627) (lf 864777994169024542) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 8265105225299742343240) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 6789041407241773760524) (lf 16577880275) (lf 16577880275))) (node (node (lf 945853788618670227) (lf 918839888039215168) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953542185) (lf 11543085096) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 1130537656284774412) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 107761669537806) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103364630364300) (lf 711652306692849688) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362592303) (lf 109962706092076) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1044936279022436408) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 9002758795676143108132) (lf 3457327) (lf 3457327))) (node (node (lf 31338833158153) (lf 954848888546983964) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 8855355988668131672116) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 8559919828922833928200) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408241) (lf 8560226100085774745656) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 108864805060676) (lf 1335431)) (node (lf 11068532865973856059428) (lf 6715425576528734748700) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 8855301946572114755638) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368015970476) (lf 1153011673687425032) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3020136461) (lf 100066497314856) (lf 1153056760509939822) (lf 3020136461)) (node (lf 134702591025317) (lf 8264925058224903012382) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 1153012773467504652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87421443301511) (lf 13691805772) (lf 87421443301511) (lf 87421443301511)) (node (lf 499739) (lf 1080969471201902632) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 138001057775636) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 828744798566531092) (lf 3219847) (lf 3219847))) (node (node (lf 237593) (lf 8264925054926368129048) (lf 237593) (lf 237593)) (node (lf 12953559225) (lf 7084369475098456277038) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 9076843009546522525732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 107212853018652) (lf 1153049061109858372) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 7527136358968959959068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 8855401025763917086774) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 7305793433487435923464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046286980775231620) (lf 11544059948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 747672307484549128) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805928259766) (lf 127552744914956) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026202252887867526) (lf 16107044931) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 1008922871206674472) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 11007123492) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 1098992666072973332) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 9298077831044803428376) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 138550143057966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 15838961772) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 107763280150566) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208302727) (lf 1080953531236483100) (lf 127557308317776) (lf 11208302727)) (node (lf 16174817453) (lf 131951865233436) (lf 16174817453) (lf 16174817453)) (node (lf 130306155323533) (lf 8265096213702441074752) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347153) (lf 129751499767816) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5435940873) (lf 12080144436) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651826838) (lf 138549069316126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 747674506507804684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 9076473702282449567758) (lf 2056427) (lf 2056427))) (node (node (lf 12349284502) (lf 702645107438092312) (lf 12349284502) (lf 12349284502)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 1044926383417786406) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309863) (lf 8781587010278994346006) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 7526983236581629083676) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 8265006135112823734324) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582792) (lf 1130538762775740532) (lf 131957033582792) (lf 131957033582792)) (node (lf 3514795) (lf 1153056755678101542) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 918841536971112478) (lf 134155988795496) (lf 110511187370117)) (node (lf 1482805) (lf 1008893184392364062) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 117661435084876) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 936825693675880460) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 11677319208) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 210014640652350) (lf 8560226076996030562318) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7896125292435443646508) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1130534360702631992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 8560118002699601379364) (lf 3359031) (lf 3359031))) (node (node (lf 10920724715757726105608) (lf 1134992876326158364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874311) (lf 123157382692916) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873101) (lf 8707502788712033533960) (lf 132507057873101) (lf 132507057873101)) (node (lf 3252619) (lf 127555697705016) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 114362363281476) (lf 1597579)) (node (lf 11611234469) (lf 7822230220953321111580) (lf 11611234469) (lf 11611234469)) (node (lf 1044945627757707400) (lf 8265042165009354391606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 8707610875103090622472) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136196747268) (lf 1335336) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098979476296319140) (lf 98966650126366) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16309182611) (lf 138553498501216) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 8707691942095406694412) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118207768879239) (lf 963882476215304259) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 1008916274136809512) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 2056212) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 11140382740) (lf 3482023) (lf 3482023))) (node (node (lf 6510092317) (lf 98966247473176) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 9297978763947629002798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 1153055656032239652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 878301993364799516) (lf 114362497499206) (lf 13221798021)) (node (lf 11745452199) (lf 8855301932278463594524) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 109964048269376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657386792662138960) (lf 8707745983091911983112) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 96217938911371) (lf 1080971124496269356) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 9298023791147809767454) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 1130511267736879112) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1112522164304265398) (lf 17181016076) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910037) (lf 16913031292) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 1080987063388209192) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 16375513108) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 131951596797976) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 8265105211006091182126) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274537) (lf 16846323828) (lf 7047274537) (lf 7047274537)) (node (lf 3490135) (lf 1153035864956862502) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 17181573200) (lf 13355835527)) (node (lf 16107700398) (lf 9298113862040845713436) (lf 16107700398) (lf 16107700398)) (node (lf 130306960629901) (lf 112163608428616) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952553) (lf 17180983304) (lf 17248952553) (lf 17248952553))) (node (node (lf 663565) (lf 963869282075697204) (lf 663565) (lf 663565)) (node (lf 31339772813353) (lf 9298113863140357341214) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 1130512367516958732) (lf 761931) (lf 761931)) (node (lf 1711436585662906428) (lf 9002749776382260445198) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 253979) (lf 7084252369413516525592) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130534359494672422) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 8707908120375079010326) (lf 3457321) (lf 3457321))) (node (node (lf 1035927981061849222) (lf 8264852999531353325596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 7822320306140008218676) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 140754334695542) (lf 15906726091) (lf 15906726091)) (node (lf 3342691) (lf 1153029269094957112) (lf 3342691) (lf 3342691)))) (node (node (node (lf 900803497552822404) (lf 954849988058832926) (lf 135255768875116) (lf 900803497552822404)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 7896161338824648720460) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8389566549) (lf 82472767504396) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980732527781374738436) (lf 1008911880586788928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719541) (lf 12080021544) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 141304224686305) (lf 127552879132686) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 117659287601196) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 1130517868833275972) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 1153022670682914852) (lf 3277113) (lf 3277113))) (node (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 8265096207105371308084) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091621) (lf 9126969352) (lf 139104396091621) (lf 139104396091621)) (node (lf 3449251) (lf 8707908139066776682552) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p29392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c06351bd810e030a8ddc0870165436e369870a8d7b13e41a046b98d72159c35e4ae382c6436c283498195c6271c0ca898095c7063c0d18ae2a2cb45940cb896b031226028dcc18f156d46de31090a2a36b18848d9c4772145458e0638207010e08b24bfc3a90a3e14841e94557a2c625fa2aac55709d615528d8c2b3235f20643bdc7ff0ef546b61d48593224e0f4a4bfd1ab12d206244bf51ab831e065c4ef4977a35646b40d2819512ed46b68d5897f032626aa8d5c18f0346068455d51a98d6e1ad416684d085830b04268417582c205d28d3c3830c5145868b0895f834a068c0ce895ea34b15042a74955a34a06840c9819b12a946968d2895f031225da8d2c18f032e27528d1c0870161468624b8674a33f021c062519d8366081c011519b8b4e189a8ccc2a903a1465e00b8576a32b16941ed462b848e16cc31543db87460f6a8c9d0850d8e3ff28c8c3a300a20f728c7c269068146363618ff6a31706c42d985768e4f18b439351898c5a1f82409c813102a1eba8c3c015003603128c2c67f1a45460e253880b0f671ffc3d9518194ba062456e517f8ce60d028bec5770daa19bc283517b94ca062457151798b4e17421b7c36f071d1ff640586cd0e3b1c743fe51778a1e1b6a1dcc3a107711e6e400879aa2eb13cc28284629e2f05240a2814f1e2d19ae36a866aa2e70a441a05171874215ec1fe83b8a2df08841a0466b8cd6141a2bec27f0afa00bc0dd516d8d261bba05cc11b0a86061205ac0b5001602e23a8c3890ea145ae29383bd08c545a634786890aed137e35486f4888b0d4c2f986e08303058c0c0443f887e137c22250a38a3217b48515167a21a1cfa8b2c96b031e27828b1c1a3033a06544aa5161a2c225a40cd89aaa2c3065c0d08a3c8de314b43784083835e00dc2ca8297038d0206041800901011c5e24e8021002a134c26885b507d11c5600387170e29457e045844901650fb603183eca2bb1ce43e643ed875613342da83eca2b716241e544ad83620af40ef44ab895612b42835159836216b40ee51578b0e17428aac2710681454e2938466a2a33f048a7c6c51f890b4613482d0a29b3fb482b86c520b9452e108825ca2933c1c77f86c51dd51dfe3f5877ea28f0ea40d7803f0045451624a8506a287343c6868506a283165c01f83ce8f331f2c3cc474990061d2289fc5ab2271024e0b38092a27b090c11f8340a277023c06243e787560f9a89cc3ab07d144c61d59130a26f0a4c2ca866d0d3d44d628e8511171944ce2ee8626a26316e41f4512f8b6e077a896c4810a9d44ae1b29126a25315b434c51278a5605ca892c5270961448e2da912187560fb288fc3ab0b720fb2877c16121dd07860d885b903c14476290848108c51cae3fb872aa16f058485b47318fd61cc23f3c7f70fcd446e33486968eeb148423147238e461dd288cc6d30de11e564018794a22f16e40ef51158fce1fdc3cb47b9902a1ee23b1c8090ec5444e84f87cea21f1ee440a88048f7f1f5c3df510d8e3a1ef2634c16118d143be29790b786b605d2855c7990f961d3a056c52f015931a6298910e97531e5440187e296df058c0b380c48e371214240854908da42dc38d8c670a4243bc38180cb21de2ea4310837d18d244348558b6f015a290c1ce85d7163643f40cb85c3135e40043a882eb183542ae0ff85ef215543be3848c3f21de058c61f81810306016c0638087221e44460cd8a42a21f0da40ba510d817602f48538ac0a2131a041a786dea1e70d6c0b9471b8a421204879871b07364422885c5c3163544260b98a42a20f43fc31e51058ee61ffc40551038b5e440435b45d98ab61ada2ebc5d70ab61762880c5670ada189a868c55b0aba189a403c5af0d6d1c6e24090f30e061c6c1aa8c688e4b204c2e187250fda18fa38dd0f3090212143818c6708da094458d85c318d243445b788070bde1c6c3f78640a1ff204c40a87ec8fe7433c2f7880d0c7a1c7e38f87f2a19f0d4486750fd83122b0287dc37921f30b8c86050f78e72201287ac817213e437e1a690dea1e7121424085210e1243cc0cd8c3ea1e7290c878c36902e543be0c98ac0a1db0b64875c335049d43a60d981b50681439e2138506a1cb1b4c1b3860f0de5438e2e1863ea1c3014c03e800b0189437e28e86810dbd4316862838ea1bb03040c150db81d606023b8c8090ee143661d683af0a0d435e24984a8a1ab124c26150a1a1421902869c5ef043543466348b6f219f1474866c5ef0dc1432e13490c9840a0d7c1a050c785e21a041c786dd218b427c3c650c386c205ca860c265056542fe28e86de8ea3058c08c81808c5f164c1e8462d90021d42065c62d0aca18ba064c0c90026032a85bc481072a42dc85ec193187d42de24090b707122b0285bc481090a42dc63350bb903e42e61c7878f8e461e3a85bc481183612041ca90b721720e2c56050b986d630fc173838f0f161c94409836b17521f6631086ab0ded1c4e38987d90ab142de2908481216e290c1a38c3ea16f0c8c0b950b5823a0562859c23b2163206c3b7c7f50edd42be29e86faa15b0e0c38450ab8c7a42a611d87ed0ed720543b550a782c6060a852c4950965428e31e86e121431fbc84fc809100d427602980c48e8720743eb87428e73205440940ad82c202b41b281748e431c8439c417382c205ca84dc42508c1) (ReplayFast.packedGroup 6 0x4a968689178a437169c90d52a38a5e43ca950c7930f3646528b8c43322e14a7e117825a85770aec09b522f809e48ba94ec5b122414a6e28f84b0a4170f6c31c920aa5331484230526b805a49aa94bc58107754a5619182d8a52716a42ea5291870a05f276ed2891db94a3e13580eea51b1aa47be4b999762042c5cc528b80ae01f2944c0d91f0d4a1e01a807ca50b14bc0b85283896213f4231528189ee153a8a7c057229d49fe2a0817ea4fb01641f3527b80b2434a121c17d04860e240ec5279884e024a876c38721d949de939857b00621f8c3ca83baa4eb16741ed52738af617223abc7570f9549ae21a9170a47f163c1e7520d80aa01f28f9c65f0bad46ae8809250a3530e248c6c541214d45b62928170a29f091c2d981dca1bb16e41f550d38b560faa375c58d0dd520562db91a88e4f011c39348098b5e4832400c35323e51ffe8a78fa68fef0d4c86947f5875249aa3efc03500f11f7602980788faf169c91f47d58d8246323e4c1a323551f1e369916c89bf14e426f41bd835206f20ddc1a9037505b60ae816c876b0e841da43b787420eda0bdc15f02f5074e0d581d287bb0e8c1ee41cf8356073a3c8c38b21b91cee3c8873a8f0f1f5c3c347ab8fae1f523c4c7d70f551c663c487188f531fd43d4475f8fea1d7a396c7f50e591dce3ff87728ebb1ffc3ae478590121e12388c8090e211e9e40487a68f8320543e04777902a1dda3d6c7f70f59001e40080068ab31f7c2ac47c58fba1562274c7c509d11f0e3e384e88f831f0427447878f9213a23c2c7c309d10c863c283208f071e1c19047118f060c82003c711000d1c6638c8006a4e315b4309523582c248d2937c5b107c948960269224a4db14948d247cb80a21f2a16bc3ab05ad0a8e1d582a2839306bc0e451a18daa46828cac051232902e60b180b88de31b4c378457d83e215f28adc3a922b512b603084ac81df059407746758daa19d2107c1b3041d07760d881dc83b706c40ed442b875a10aa0b7c16102dd05c60b08170838f06bc0e341c3835e070a0e2c1af038907660d881d8879b0ea41e643d387520f4a2f2c6d70bc91bbe36986ee8ddb1b4c37643eb87560faa13ac1b504e912861d784a0838306bc0e0417f82c605fa0c2c163030905f60b1817c8de71b4c37950bf86aa42fa1e7c3a9079d0f2e1d483ca859b018416652458b6a49120f0c06503c145061d49140a1cb14b4872526b88a60f3a934c0230ad20772933c495099d49960888022a4c7015c0d8824503b949862d89138a4bf015c03c525d84be432413050cb870e432a92dc05724391d663c48758a4b30e74187522f83d648ba92bc4ed099d49562138466a4a71964116512f80a644ba928c5af0d69493e02a924ea31346242e4524f826e003403c512f80f2002c06342cd83620b34897520ba416172290ec1b124391ec640487b0a49b08a4130511f80ca447a906d20d0d690eee1d083ba83a306ac0e8522f8356167c917524b86c60d0290bc58d242d445e0d891168f7b13a43de87ff0f89445e15e9116a493017c890521d8b6e4872923c5b70d69132e3728610898b132c26252458756018c26683ea8287013c0a152438a4e12ca920c5ab07d30eac02c83e8a47f192c2e94781902a1e04190521f8b56487a91ec5a90baa157c35b523b8cd21ada91cc3ab0b56103c1f444b98362445a25ac4b509da12e291bc13d01010f461d483d0a46b14ac0b852338b521742918c4fd09ee133a917c2a703a148b61208340a457176c2fa410f81ce043a3d0c5690ad6008a3abc7570f4148a62c29222a44f006c00680ae88b7116c2268506a43f162490f44c5898a141a912c5a107b545be0908158900719b41a042cb858a0b2c1a047db90061f6c2ac46eb8c221854375916ea44719542e841df8362077a910c5ab080e16242ea51998b0a17422d1c1ab008e168c8cc521f880e173a90ec2bf03bd486e3219132a433135c30852178cd21b9434b5215841a0d02909c1ab0b460ab40e852118cd21ad23e5c1ab0b4a07423abc7cb0ead483e27b8460a41b15b4314520b8f361f8226bc56d0d2d135626a84f509ad48260329130a40f1254269462f875218ba394c7cb0e510b5e2da805907d50b5616a832d05ad481601a91ba8afb06a42be52038d2e09b430d5201801a002409847eb801204ca393c1ab03d2073c393807287cb0eac1f241438356039c0a182a703a2043c3aa87338fd61cca151c05f07d10a7e1518325053d47fe28f91fd8a7e153a88bc065222d47ee08d854309a547e629584b29697120434d413982722f6c1a98b4a82730d241a1834516ad04d609c801502691a860d7803b03811a6e28f854e8c371a842af869a8c2f186c2ae8616a3ef148c24386ff0aa547d6240852108d547ce28c809b088a17cc10d91f1901a1d9e3fa876698b31a043428c58a3df26fc23b89b2a3db1c242aa41c98b2e07228f4d1e923d7065c0d18a54a3d3258c0ce89bca3cf021c05751e58cd21a628f1c66923c3164c34c418386520c8c2a08182a3bf148c38451dd81363aba8edc387059d475e8eb8eeaa3b3471474d51d79dfe1b1c78251d5a382474e0d291d1834626a28e7c1a3239b06544bd51c9a39226f28e5c47d08ee31e28e4c18f15a5471e04d8a4aa38b3aec3638eb6a387415c82d86c71fd9201e3348806a38331440d089bca37f)) (q (ReplayFast.packedGroup 6 0x354aa1ecd4f03ce3692a1dc6550bad4f4e11393d2a87319842e852e98b2a4ba2a1bc661091550d6127825aa86700d4058543184960322066c245019950660b2816728312bbe59189ed013a2bba15ec061057a0762a17d2e9096550b60b589eca85705840b18954a85350a455b8187135150a60cc818b12f5509e2bc81ed0b9103360b3816300ba0332a12c51d06aa1b82a11c14100b2507aa10d41f21794b6603292d8a22f01942dc91172242487426945d38b0a174a0a1c5a50285507e6c08db307e6364aa0ec5610ac6008a0a0c58f0072104c0a0541b82ca059c1d48039004550660d780370045505e94984d2a25344a430954158b5a17423d0c3a90756107a15fc2bf0d6d050622883ce821f05940b387a0808b01140a0810e8f8f14a41b187c693ab06944ea5413852e070aa08c5f70c0215da095c1250256008aa07c49509611a461d483ad08c11a2e34586910aed04b61c48543025a0602a06c5670ab61a72a05c423083616ac8905409871204640be54078a86046c0bf54058a86046c0c054038b260f44810c0a902e9087627e84f709a5086610e8315043127560ce819513a939368108e4d07ea4102a00c68121294ffe1b486eea76314c49d85105a4060a62146d10505194ff629890f0a7f70d840b744458a1a4d54222539b8a764e6a9fcc71b09154fde08f8158a1730d0c17890b8a6db1be499b82f126d94fd635490d4a7e71eec84f9340a1fb149486150bda1fa42f456053f186d231a422b86f0a77f1a041a985ef0dba202c40687730ece4efa9c6c26527194f3e29193cea7df12142aa53ed84ca0b8c05e938c83b716dc0ed53eb8a1e4422400c1ff10014f9624e80eea1fb2b0487e93e4a7d30e0c12d53e783720bcc2e1839d1eed4f960ca8c64a1fb4ccc87e53e386ba1c0c98453e18ed61d8287ed0fd14854f7e1ae8172a7bb0d7488c47438a7a0dfc3588742a7b70d5c182839ea7b301740ec508d8b864232785cf5f02f23c2a857c37f215d4f5e2e186210c7d4f563b98288a7a716440e253d18e061bbc88c92ff8b1a4bfc30a53cf8e0644629e6c5190dc11d0e08586fd0e8605ea9e5c09502dd4f2603081d8a78f16440e1537b839a0ddc0af83210f061dec3b7937aa78b073411a53c3a20a0a229e0c51f26514efe0dc8217277b0c7c14453bb86b60e7a9d5c5ef06a6433c04b93aaa773142c2a353b7838616542c886f2a76b07fc10d53b38be6146437153b186d244629d7c51908894eb61b49126a75747c410e53a986320a2a9d3c1d523b54e961b9937f8a724dfa9d1c3730df14d363fc86ce8fdf441c31e84e3269a1fba9d0c537265d4e7e35586cc9027124c35484a910261be29cec53b0e724e6e1bf937e8c0b0d9c302539985de0e3a9cbc6210df54e5627b84668f6f163c1e847238e461eda9c9c349218a1b7a9bbc68726ed4e4629e932ea647145436693230dbd1e263c4843aa71f170c3675377869e4dda9c6c3770a76042c356817b05661dec39f46058a4618129c5c593079d4e262d981da8d971aac37c93370d954e1e331854ea70b14fc245854ea7071264077473b8e761eda302c6ff0c094e06862934ea6ff1aa437c537d900a44229bdc2af02f208d29bcc591038d4dde145877326eb202c36f53738b8619029b8cc690a6208a488c536f892a13429b6c6850d994dae0e682b0a6d3099435581cd05621dec40c932ea6cf4a0423353658b861b2a9b1c621220d4c562af9314a6c3122c2aa535f85e61a142e19002a6bb19fc3408bdea6b70bcc80153598a4a05ca9abc76f0ef918163029118a6ab203c3d58546a6a71aac99c932ea6a34cbc33f8817213e45da9a7c5152211441e88386faa69b1e9c220534b8a821d429a4c5b507c919ae335869ca68f205c84f9108a68b178c21553438a2a19fc36f53418cfe42fa99fc6ab212d4cf62f98a68a67743dc36f53398d9a4cde38e8818a66b1ecc25353338a4a43ca998c6b10df14cbe1bc86ab0df14cb627a84aea65709943c053298a7e15423e1c7c308754c9e07d816ca64b147c2a853238e3a202a3dfc7bf10394c862da83e88f131e24407531f8b2a070a98ec80b0e3a1b4298dceff02f23d6298cc16b1e594c5e2c68699262b15b430853138be63b32988c58b03854c3e29290b6a61b171c633530b80c60f9a984c38106060e7a983c58b260b00dc0e2527b881e49ea981c5a5039d492e34e869704d2492a94bc4a5252d4c0632580caa5ff15b434e52fd8b2e00fc0e252fb8076071297cc39506814bde20592e2a5cf165c97352f58a86429a979c3410cdb19b413a52f1807a0f32977c597007e0f4a976c02900e54bae122825aa5d30a5c0e352e7807e0f42972c23308d5482e2cd920a8feb00f43fa47c38f521f0a971c063227d4b862c183b8a5bf19842eb52dd884a179296dc26905a54b662dc81dca5af087c1a041bb806209fc0dd52d58b2a071a969c4eb09a54b462ad9138a59f0454077407f80aa054403f52cd8b160712965c51f09624b2627a854ea58f165c0e352c58072104c03e52c3844a0712960c05502a201e295fc037038148e602c9238a57b00e420a807ca577084413052b986c24ade297817288d7167c0f681ce88cb1194277846aa56b1d9c3c152b384d20a62958c5b703b94abe1068576a55b1aa44dd52ab82f212f456852a98aca1842953c4f50961) (ReplayFast.packedGroup 6 0x520461d548d817608eaa45c3490dbd51fea3f8b0a85630ac437b54898236055aa43c30119b55216197822ca907180c3785481968207345e1547fa72229daa3ec4ed09a1040e029805b02a9040610583408003040c0008100a8f713b427e8468a8f306d4476547786be0e2c9fd81730142029c27584f10f220ae4011547589d64e52104c6d704120d02a33c36125724fec0b984eb0a121b7c33b9219053e0cb4a3342ab855608da932c11724c951ce029807ca8e304449c1546f87f63fbaa36c15b28d748340ab5469892a47e2158c31f04620ac2a33d0a7007646eaa32d2b9188d0ae60b2826b219108d611a831f057151060609440a64719fc9915463a8ba4feaa30d1bd001246eaa2fc3bd281d517685380872805516e03081dca8b31a5c14e5115a22a17d2a2bc65908cd51561de8464a8a70a7ca28d2fd0969513e17b82f9131151362529276a89304ac0c05435884e500a866d35116f24334a1a42e598560b94597544585ce2abaa21c335064e0cec9575441817e008a571c18115c604daa1fc5ef16f123b61358022914f23b417288a6a87b4d6462b543b811e021c231543599024ebc5c354278416093aa11c03d08454abe87492af0681508613183350562072c127541f86e20db455752cd80764b32a0ec03b23cd506e1d4941787561062998d3310541504e1a090e9041215daa01c181214e016c06352d786be0a3c96b53ff803604da9e7c05703b14f3618f8236a77f0ef4230420f811a083a9dec3bd09694ece1478340a72f2cdc57890cd8a2a4332972c5f325c94dc610492dca6c70e241a052c380764b0a9acc361224d42862f6847721424d462f693cca6630cd41165303845a081412f52e58136086a312c36102e9188e31186250aed4b861be93628d970de43654cf587ee33d294bc59f284d490629b93509a6b164c69a522986fa4e5a911c53521a9487617993bea4330d8414e520b86ce4dc28cbc04725c90aee07482ba9a8f14f46a34d3986f234e28c9c03325c146260289302a2eb1654a09514380624a5a898c353276543761c2918ca18f0d24863509da3261b043628ffa8f23058c3c84dd386b6449a6ddc35d279d369629893fe9adf019486e41c9807e07226abc3852809354e9de82149a9f15042a84d4786fe1be269cc539266134de29084850a9934d61e5852f280533961b2935899c73394671850685571ce437d86f709ca0aac3c04d318a821c142a94d2b82320e241674d0586924d0a22cc60f0de10ade22584590a0d0ad615b8319056911ae023846a99f710549204cf78b1a486267ac0512415339e8c481ce96df00648cb41bb8b0606ea198c57b077108ae01d822a819b36dc19880cc955b0e743844331955a352c1988d5303ca34da198cce70c3a352c11393d30012195419d833116de50d2673d21b1b75115e01f93d2819b36dc19480cd198a36cc0f68d52819b36dc22b93d300760ca40668cc51a0a033c671445788ae2ab61948cc488af0ca46598aad08ae002402e8cf5019e33ec6734457865232cc55681611ba633d406780d719ce3694114845701692ab60f98d368ba72ab42e98d30955b32f45568cc8997333dc6648cb903d632f267dc16102ce4872659cd2b1966332267acd0703e633d267bccf719f534c66b781f31a69174e0fa85d29a5734ac6ab81e51a7134ae0f681f31a6133ee6b781ed1a8d32ce65c81e7196533de0fa81e91aad2ab60f881f51965174e66481ef1a710ca60b18329217a2ab42e981b100ae506c898941e99b704840ab45d38caa16b42e94aad8652336ca258aad1a5650ec8a1432999b6512c55684fb09e60ca46959143082e153c67b81e31f0e510c03a8b6f288133de27984fb0a9e353ca21807516de036467b4329865233ea6e9c16702c60914061432986620ca4556839f0cb2015c0b084fb09e6058c84e803500ee45942ab854f082e2dbc2e18dd2a13b0cc41948aad073e1964a258cdb00ae06c4a0d816102ce5074087944524c6077412880af0c2a45d420b8dd303e234da67dc057036205940b0816702c6255443880770045336e556816702c6336c84e8cfa99b72ab40b0816701a2336c01a921d845202ba8a3d21b049d08ae2c8822b038921c60b0816310e1450e69c81e31aad34ae69581f103d634c2695cd3503ce351a556c4fb0a02058ca248151155a34ac0d8921d2836134c6a5914321ba50828a1c1b102ca05840b3816300ee043c01181df060621c68a18871033620ca8a1c189032621126a5c5ad245134aea24815109f614046958d4b0b0a103ca0b927a9a972ab469583ab2832352a6e9cce701a2341a6b1c40900f934ae5568b6f155a51246958585287601dc08792229a575124695807727a6352ea1f8d369a572ab40b2816702c642f4a0f8141228e50f2556d44902c601d485e944902a201d4029805700b22ab400484f30a02508ca0f943d0f6e2e6604184b2955b13ec28084d106760cc419b81630b0a486c949824f05b234ac5568d6319ee4aac6a54aad9b2613ec28284f30a02058c5cc8dd322860ab425e817915592e660b18d05046708cc5cc8a90a89700dc9e9544982c213ec2798163288615441ce8954a88f19542c28614a83b05940b3941ca88b05940b3856f0ae2008aa21c16102c6155aa1ed443287a036468381e719ed510e7c3944181b233d2a1fcdb303ce))) (q (q (ReplayFast.packedGroup 6 0x47241c293db073e0d6c6018b8d1812387461d8b4103723a8a601c385073e0d6cae591c927b6355c64e95d3179a300c5a995d11445574e64e83852b9647249ed8b810bde30ac59781b905be56da87ad0f529295746a5a90ceab9747241819309064a54dc12d51c9ab964722ae7c10b01f157364e4818f15c9265e54b818f132d572eae3835b299a572cae68c9f17020b6c1a98c2b17ee4d649918c90ab9b0bfc5fb55cb993a2e0464f95c9a43a2cbaae3ca55032e26f2ae2c989032e27ca9dac9a1032e288a155c6210bde07fc15587610fda4ed406f863cab8728440cb8996ab8328cc0cb89a6ab7f047c0298158a893150ca244ea385be3a8a95ac03502a51c660ae8719256a05b2adec5c3214144068808274a01b40341588804ab0b03ccac255bb967e06e45c5553ba63e4f1c35081c92a7556e633f8bfea7d34fa41cf55b7a0124f1c7bf55b5a63e4f1c37655b3848a5022ad8c5ef218d56be5fb82dd18554cbe054817089cb0d2437042b1869e1ce415884e5265d56b624d8506a2fb16d48be46f58d9a4cdc37a55ab8d524222a1ac4f7286956a639e95a783fe0d2c38846e3869e1b8aa95d43f191a2e342f88caca87f54ac2f6943eaa5754ac5c5445986ce1162ad2c3670681566e29384692b36119aad1c5910c21568600e80170185567e35686ccab3b1cdc1a0559b877a123aaccd12523c612caacbc55d0d3156563428ca4a6570dd49955593a1be2722ac8c673093a09d2abbd5912aee2f5aac8c2f105c6305233ac2650511127e24f8674ab1f0de437e86b1021246c2ac6d4050d71562e2b585710c4d562600d80b0ab0f14e464b46fd8a721bf2158c2650561561607b8a5aab070d3c9a855819766188464e557f821203e2abec26f05a532a61be86f90dee14e43108ca885631aac15853d5978630ec3ec8cac86434f541905101a202093aabdc5e727b919f633e86830ab10a2e07d8685051555e62d58576aaef0b9c5e652b584fe09ec95a82148e330d2c38c55758bce17c43788a4aaae70df41bc8b9c8e6f126424b82748e331cd439b87810ece09e618f8279042903e61bc86b1236234e2078c0f101f21c62894c58d225152b6a048119295a34aaab8c58b038d403686f8aa4847b18848064239847a0c6c11c556fa1be55b687b937eaad7161c2e885670d3151562419454a6ef147407d9376aad3156c34c5391a68e4e42ab3c11104e93a8e75186a11efd55960748274a58f00fc96355638b0e1a62ab0c053018d557e006801500f1557601d92d4aab7007400780b0aab31dac38755578782123aaaac03b0531530e35594c2aaa7197c38755518276055210dc3450435553e8e58c9caa9b004c00480b2aa971ae48095549803e0044057554797162d7caa08af0aa8b0d8c34995438a521bcaaa0c5c30d9554fe01a928aaa7b0f1c89254b7871652daa9dc52708d213f425b553988f63192a9bd409048a34aaa9ac03908c954c61b09530a96f52dc060805502f954cea9280370531464e1f79192aa634bec9fd50cd8a7a170c33f86ca99174334645552f84aa1c1aa96c5690b5e509c011552b8be6322a261c4dd098549e61ef84208dbb082c05192788427084c36e5529892a549e1de91248d7716dc35d5525853253f40e2552380a6467aa90c5910c251bf635886fca42b1b5c90a424d849a476aa8fc4950a4e0ef4257551d8b0a1744a8dc5650c25546609481230045545e3558ea0aa2b00ec14f51458a4e4512a89c009018d471e8e38a0301322de2a88c00b00f1543e0059402aa1b0e14a2e550b8fbe00d400980ae938b4dfc4e251c7812e471aa84c6790e25408629783612041541e33485d90d2d54163df84beaa0712742835501813617c428987eea5f753f497d8298a9ff427c9a153238d564c8aa7ec2990b2a0a72a7dc7a70f6210f427384a6a9f347c4371536384d24d8aa32d2e528c953de28c85ed0dc553d61a99342a9e7026c2f98218a433486419693daa9e319dc36e54ef83fe4b923b5c52d0c061bca28dc51b01321fba155c37d0ed60aaa158c3750e721ddc1588780a9db07fc10a54eb807a479aa74c5430309539e380839ea16718841be90b3245153961be94e38c4208eaa70c385214d537e2938460a5cb0d4c89891f125c953762da86b6a9b71ab4249810b098553662db86b6a95b52b41694e1d971a025c5334e0d9c3238340f88e1ca9af07341758ee4a9ab13fc27884b08fdf11dc1be86210fdd525e3ef8035292d534e2988c6904521bca9cfd39f1739534604984ef0de5513e1128298a74f04749d349aba89e2c5417d89aa8fb30dd43ec54cf8ad215bc31354cd870a0e7aa65c2eb05f6269aa64c32d073d528e2d494a30d6d531e27b80a10125531627890c2a9871aa461a4e4387e6390aa60c269059d52fe23b8440a97b060402d90a6a9770d7ca5cc0a702dd52de3ef816ea96b2014a59c7391a7152c68df817ca95f150ca2e548f806a01ea76bc0bd02163b5a711d48f1c4552b62db805d03b952ae029807d0016030aa54c053237d529e2508506a94b0df49bf54a38abe1742a50c70727b5523631085ed08ee441c851863d0a660c543f690a70ed65232a4fc26b0681527602a8136a9371dec15a549980ae077aa4bc0130161525629c9228a9270e2c86454918a5605d20f0c1db03c2076403084d4a91f385c0f38e64a903) (ReplayFast.packedGroup 6 0x66c5eb47ef81d21bf633882748de30b8c8084237891a3aba0fec23727fa27140fe469f86f21ac437e91af26d508ee1a6823a847b06e458a41fd83fa314211dc517264d07f611b835d193a08f4984823b04a255cc0fe920b04a20d7498495472b6e572431086ab0fb2206440d877b0ede146e0e682eb279a4daa159c1d9279e0826030815283fb08dc1ae823d261208ec128957308b232743698163070a355c905839f27b60b6c0fe85e704420d0413182090d56146c33686ef09d614a40c0810505661dec3bb88190ff232a457c8bbb26ca1a145ca451b8036005408880c702f908265ce8a330a3630920fec35d070a0e7c16d93091aae1ae49ed920b02c6094436993dd0dda13ac2948677281a06048538105022202ec3368341041207f4314869f172a2f34310933e8d3f55cc34f82650d560acc3be87770ede1fe4a71936515f11a7e5ce8a331862188407d8f48847708dc9fe823706ba08f49848c9d0d3e56dc3f786f104760e0c9ed95c92b6a575c0dc86ab0b863e647d08f9b0b0a48ca11dc35d0fde1bc498495b72a8e07fc31083790475229e0ae815f13bd1bc62f395750be21bc40c48ac88fdf280c0c48a868d3f08dc1ae823d261232741c28d57073e0b6cac3869f0a5a1bbc33b8b2f2a8230aa34fd1c7016a553c2468eb4847b08dc9fe95c684771f6440d876f0e3e08ec06c863c846f327c11e82db193a08dc0cd837306920e3c3c6909f26a2295463c80ad257238745c042b185624df211ecc9f047a265c11b42ab8b1a1a7a11ec2ab047a058c4da838b280a08dc1a489c506ca02b4aa7848d1b623fd48748bbf114e51dc3f74bbf8ea229862758172938b066c52a49b58556032cac0823703362954056954f091a41aa11bc23718a10aae11b82ab18a2265e0c98ad28fe314bc99742ef85de066c0c989de85df28f40c48aba855708dc11e82ab071650141778c5103360d2452a8c2b192e1fbc69c90f728cd1fbe1b98c2b192e56bc37ad0bb1a710bbe1558237047a1d442758c5103362954a9b832502e50abe5fb82ef165d0aae11b825c847b470411bcc9d05560d64128823d05b61bd45e1837d046e2b94ae6853d26120c1461d8b4126d2302211bc25117860df431082db070a2d043f78c3b290208dc15789c9060a355c6048cab0a724da211bcbc3063e322c11b42af86fa563c1578caa8fdf0b6c0968cab292a1aa42e18bbe8deb08f41558251193a1bd44da9573138a02b43f783050fe20d3c90c8b9523922c0a3f8cea3219a300c31081cd236642c456447ef932e1fc431084770a3217b43f791b30c7a034418a90a8938b0b6c2ab95472b6e0c1431095c92bae0734858900d13bd26d618182ff132e155c310837d015a1fc423b85ed2366441c1a7853d15491fc6564818f13691bd664e823d0556094437a89c5015a55cc1c282db14c2321c5ca8af9175a4d6423b85ed17764dcc33f939f0e3a1fc2643c38505b652346128b270d56170c3ec8bbfa66e1b3a530c0ad069e29845d6958123652986056948d18f12716ab982db138a0c146ab86b914c22f345818b950d5607343108fd72712425a530ca61173a2be45df85390b8630d634086ca94c31ae43108a610d56032c84b4a61946643d461a49c5870a0b6cae095c32b8a18840e689c5063e08dc3b7881b0fb127164e282af8a860604853810501760abc9ab8238938b26f40cb958f14c11bd61c282db060604b417f89c5015a1bd45ca8bed06fa523237ac34f219a1bd4601d5bd17591bd6310837d291a321c34086f4938b4ed4ae1862106fa1a044e28a610deb14e435486f4938b065cac990f7138908f6155825106b232741cf8385070208f45728bc329021884858423d86b20e7c1c08385065a0944601823d015a374c90c91b523922e54a2793faa39318840e690b1154a472456451b596062be459b8b2727f614548da5219979a2e7461291c9a7f614648dac5ed012a1fba11ed5c92a8e56dc175823ca16302f485790b10471300e1288359073e0e141c0834f180602b475190cd05be08f45d685ed201208a40b750cd95f246d45934ea3973a46d46124c03ab92551cadb82df047b073411e93891f650aae64e91c918060aac16d8303060a3a8c5728b41187630240c4853d0b86299c3658dd32b293a8e8668a8716a614f475150cd86a648646e99397243a2f3455290cd17fd4e5ea3f90f7272d4866ae4921d2bad0aae60191c9193a0aac5c68ae503120dfc533835b26120e7c1c18bc30c4207fc05e823b19171dbc40d93d48557300c64e82ab150e06241bf853d14060d6c6e9839f170e0e0c5a48621017a48a440b881b213e1dbc9a7823b16a60c5495c91b319150aae60191c9193a574c9d582ab07064f6c1cf8aa506b65752155c5ef06a657641ad8dd3073e0cb4a8082ab172a4fec90c8299012a53c40db95caaa032f345ce8c312572540461255d986a6551c15595b79466062455753ababa632742f78c0304ee096c1c1839f06b657240dc95b727560b7c51955d3980647241c0930927b60d6cae995d7954a57560c48a22aba74724984835b193a300c90e95c8ab9747c410c55c993e6062453b5547952e06245084c03a39232741c28d5727b6572c60186b92a8e2e346048c3b16821aac0dc85c31f424c44849554785b638745a98b890a723a8e34095469c3b57245fb4c03ab96)) (q (ReplayFast.packedGroup 6 0x4bf42eb82250efd2e6617e87d70a0613c4a908ff108d11f5e28184f108c608ac230477f8a0613c43bf92fd08c6194c234477f8a0613c4303866108cd0bf617e82332c1657dc6cb42fdac1608cc66383fb1b2908ceb058037046655c496382fd2be2365a17ed60b04664b1c01b95710382585c029822505fa0fcc68480d119d10bf6af88d8484670cccb0b805309f201540c280572c160fbc19e833909fe0bf43bf8d2d1732162c94987d705b213641278d2707e2340c6a88d29046636aa693c33d0666093c27c81851a9233fc69382331b1134b6b08914097333644b0a477f85fa582c3bf858b0b2e36446cb477fac16512c17e803707de140c27881c5044a119c8a08d911b2e47cc6d042fd87de0204b0b813d04ee0ccc02984f900aa061402b83392c322e6416d82cf1aaa34b415381eb245e29b43aa877f03260bf25ccd60b07de13c427f95f11ada2e6497356199b6a0fbc96f5617806e0fbc03e56159b0a0fc46d356118a0613c422b919108cd582eafe960b1b06584436095ef2c273a8c6df561189f20eac0d784f10dae140c19f85972c1f45f46e0560d8cc61c1a6b3c6c50d82359c7518d8a8beb176c31a85f4ac1757f420083ef1ed6331aafecdb5289b06bc2c595789af31b5c2d8864f0c4d35c6afe8d6c9a2f35c46b38d791a2e18eca265609805245c2ad7c6d70daa0eacad752478daa491aa6ec6d529b9581e1f991429d471b543698ea29b3f1b543698d9f0d823674751c2971d45581636a86b50d6e12ec15287578eae1692abcc6d70daa0eacabc5603885a580601d82252375548632d9520abff1b5c281833f09f213c46c68d7d075645f2afec6c71b7d05360a68d1eabf710e41dc55f98cc61c22a90c6d70da6089ca9052ed88024bb2afbcdb507f6331aafac6a9173523ae35488eaabe7331c6ca83f51b05377e26886b885df27541774d7b9af61b146ef4d919b220fdc1fe8d7c9b2336441f98d7eabd357a46b655f19b2a0fcc6c150db8a9e436aaf7c6c51ad957b62ad86b4abd71b5c36a81af0752165c2bb55e98d8a3702af3d2e709024bbaaedc35d2bb53d8e02b8f62abcb164caec55e386b605ba673c59f19cd57862a0838503014cde014857f077542c699b90b0aabb0a5caae55dfa0a2397c1fa9030a59b1094233407b80a601ea8c8c22525f93fc611292cc8b4b16948c84f239f0e3fc40dec2851e4500ce01981bcab7756ec60355dd833a2782943c53f26dd4026adb92869fa3149c2574f9ba0123e6c0f18fd095eb17c457a46ed86ba1bb2a24c3852891576e38186eeabb3147c852557f84ca55faaebc26906020a723d8c7fd29150c5e33f8519092614d49dc87cd0f9e1ec484f84a70dbe1b6c18b842f0f81575638f87d2a9070d743809482aba716ac1f255cd86860bc485d52dd8bf24b720e1c1c1038600242ad81dea9a70d9ca6954db8a76536aae5c52b096105ee1bb817aab0f14dcac355c986b6533224fc51f1a9d09ce139849ea7a3148c9e84d538696354a409c53910254db61b9936ca98b0584a628294a8f30d84a3c82a0ab8f38ec1fe8e54ab8b0d4c36f5269836249a2ae1c50d13d557062c983d2ab7b038406c8df89df7394406a8efaab73018c1f555b78026002405755af8b7215daad0c2cd099d4cc699883ccab2b53c4a80ce3b2a023952ac9c3630de5563e29b93a2aaf7006c00680b2aaeb02341a055739e6a05ac7565491801a09aca92468d86c25242136c26d0d19553e200901ea6c7058c9b1551386be08940b754f1a9e2409c1fa9046aa2353c471d950187e63912a78c3fb0802405a967c49d259d135e2c684d70c31538e14e85670d2d53060d1819d12ad52362c483d09ebb1ab47ae54818a2214342858a46a66300fc998547f8d5628c248ec50d0a162472a3bc19d032a272a345c3630d161bcaa33c1a3032a25baa2cc361007a05baa27c26b067209b4a5354138a5e11829ffd203053d4f5625884b30d2a0f3a4e6c09913994f362c89304a59f09ac96751a18a1e14442868a4e8d1b1a348d053b5834a06744f453b386be504a9d5c68d09654e7e81f905707f6392a9cbc58f079544161af91049f530d1c1a28349140d3dae02c8f63806e01f270dc09b012e275a709c03728e50a5614a93b29c1b067451441ef83de386c70981e703e6383270dc1ef03ea07ac7064e139c1e07b47b141ef9c26386c0f181ef1c19386e7d481e51c55384e7bb8f6b03d2384a708d3971c22079c0f98e1a9c2338440f68f68a72f3e2472a81e51f814e262c98696a6630d7c01e9330a6fb0cd419382a0a6d713340c053698236134202ec05b00ba53029b2c50f0a1a312a476d0e911da0d029abc5670ab61a5a368c5c70da14cde0d2819514dd4cbe1ba936aa64f143c286850b1909486614e8669241753f4a2c51c980264ffa0bdc53b021605ea85dc37321764dfa8e3c5730ac21a72261c4c32211470697e93c70d4211928dac4f32af603328d7c2652b4d43d60c98aa4a19b04740ea82d4a1632c540c98a76a01b1a840b74f4983723dea162c2c522793a8e2ca86989c3b3874aca8c089c3b1a04adc4cab8a56503a061d5a1018615da3f7c2c70fdd32a66548e5301be37ca654c0e101b63ad2645c68701f63812643c0532a220312601c00b2a252dbe0a88180938b002c00480c4936b00dc03c40c396de007c06149979446) (ReplayFast.packedGroup 6 0x162c0168d830cce08cc36b86d5035e36a40698dab0b42176c2f485770b5216b46d78d510b4a3fc467045a5835615fc1d191850f261e6c38986a70b4917a601686671b52360c2c587d72586338421c891681a700b433380d30c9236c2069c6d7233500b636b802d01a6169c325862681a700b46c180d3086610d431586670fae08cc3ab864d1b8a33ac96196010b2a342c69285e88c57199c3eb858119d6434496140d3805a360c33387d701a622942c08dc50c5635642bf823321a24654961879d19d21e548c248a58cce034c3eb8c7b005a034c31586670fae160417e86d30c76356c6e881eb155a35ca069c02d0c9a034c01682fd0cce1f5c1ea86d70b66373406c88a52c0233640f686af195d229619e833319f2334c0f5822519fa1a84a6280b481a718cc016864d1b9a1b5c01685b31b06034c93587950fc622922d9c2470b6618c2452cd830af6167433383d50466344c3578cd0876f1f5c3ab402d9b7a199c6c187d7005a0edc45485811b8a18e463d86670fae360c1db88a90b0213c421a8ceb0076226e11281c1218602d22c0c6d70da6568a1dbc6670fae1d5c31986670fae360c1ea802d04661b4c33283b70ab64b0c2c08dc519d610d49358c5f0f2e10743d6803708fe07142a282570e1516066c186670fae0f541198580876f360c33387d707aa08cc1db85818866106462f43b79b06199c3eb83d5046637141db8ceb086a49ac62f8793083a1e6c2f491951a16498c6ad43b78cce1f5c01d822523760364685402d8dae1b540d7858b005a15dc48b8433086a0edc44d83b98cbe37421dbc6d70da61844690402d8b1608cc36b86d50da616b445286111152356c8ca879d0f2a4b0c675802d086a0edc1dc84a30b021a5c6e748a9886618dc63d48a58b1608cc36b86d5035e18cc3e58433086a348444dc22b1b1d1f2e63d8c5f122e172c2bb47578dae1b4c2c895f28d5f00dc029841900f91a963188d888bd3013493a42fd85fa346417e832b09e217a46c3822b19ba05d4a1645e98cce0bf46bf87d704661b4c2f48b21163217cc21b8aeb044a33722f4c2fd0bd236142ce82330cce35fc1ea841d0d4a156c2ca86af1b1a1d5cb028d488eaf362c6c2925b0d8e345a357c2fd0bd2365a352c5e905fa36143528d671b191a9617e85e91b0a15e43338d7f0dae1b540d786a50aee16dc2d78d4919ea3622352c66705fa35fc3eb889d086e4b0c66e45e985fa199c3eb82330dae1b5436981af0b162c6c2f486a51b1a16a42bb88ab113a17b445446a5835e08cc17e858b0bd2505435586a90eae35222f4c6d70daa172c451857685fb199c3eb83a304661b5c36a86d3035e33540188b1d0afe1abc2c582fd08662c64595889d11360ee42bb87930b32169c2d485cb165218dc2f48dd50d4a1c4a17ec6af0b162c7466a86670fae08cc0d782fd0dae1b5427886d309fe12dc6d69509094a53f459d88a50bda15dc2e58b388d5f2c7466a80310cce1f5c11984f10da613fc3578595096e1f2c2ce8ba91b5a129459d8b250bda49da5d4d171175257c23e5cda71b9210cc2528b248d5f2c742bf8cd50062199c3eb83a304661b5c36a86d3035e33bc6918da708662cac44e889b07722ca42f485770f2618dc2cc862d1b8e1c4c8c585af1ab2372c35787ca9a4733bc58e86670fae348c219863b1651348e2ce8b1d0afe335401886670fae0e8c11986d70daa1b4c0d792c31a46338431a8439230a36ac595889d11361e4c2f485770e2616bc3528dae99df2c742bf8cd50062199c11986d50da618cc6ed859d0b9249dc3f184a3094a1e548b88cee9bb718cc58e857f19aa00c433387d707aa08cc6d38dcd08662c641dc841d0f2e00dc3f381c5042248ac3268dc69a4715fc2ce85c90fc61e548b8918519c12c7666a86670fae08cc36b86d50da62c746d485910c2218cc6ed8da70b3a49dc25184a519df1a5c6d64b1d9b423354a6a866707aa08cc67785bd08322c742528dbe99df3354a6a86670fae0f5411980df19de129458e88a50832348c36b86d50da606bc115859119d215dc2e58610abe7089c30c55f18b3a18ec9394cef9b9e08ac67755ef8dae1b4c6ed8610aa131b4c58e867f164153f6595867f1649461601695fa9bb719446d84d8f8ca233ca691c58b1a434b0c6754cd58cce1f5c68e8cd529aa348c59286d316563a8c8c24cd5886610d4690822b19a9348e33387d71a3a348c36a86d30d2e199c68e832b06720a740e38037007632c406e8cd49a470cac27886d3067213fc2c8859529fa348469184b708662c94595868715f9199e6c78ddb0cce4a863638d6ca5271b4cb064ce38a0613e427884ff2a42338a15fc6d50b6e0afa692c79d0f2a3492668ccd10b91363e6c782331b0637047518dbf1a3e0f5436a84ff09f220546aa92a12285338e6dc92c319c5376e6df8da18b2a0bf26cbcd671b09363e3338d8f1b231b04b094d8fabde199a315c6d70c55334666881ed1ac934966ed8d8f2c0e3492694c6c105fa36fa333cdb52a42199c6dc4b99aa121e4a333c58b05fa2e6433091791b7a360c2ed858b0cc217442d48599282a0e8c369857f1b7e37046e18d550cce1c240d587db073a1d4c6b685a383d2168a693c39d02b5338e21c8ce29733331c3bfc41725bd0bf636a86d329aa1a5a119c3ef2c1608cc17e91412be50bf617e83ef1732)))) (q (q (q (ReplayFast.packedGroup 6 0x4400c83ef00fa168a2d3c5690ac217522d1c3a90756169ca7883ef0ad215842e783a90756169c2d194f10cba577a2d3c5a30b5a169c32e85b28bb7252434288e48b670eac1d495008b5b0ea41d583ef0ad21584a8885cf1ca9169e1d583a92bbd169629186108b470eac1d485a31c7639141f88e4a8b470eac1d485a307f20ffc80b45a387560ea480f83f5207d166e42d885f0ade158442586110bda41fa2c8c6d90e0d16061c590a68aff0eb41d785490a96141a235c4011c8510e628e8789284910de1c58180876f245c2398938876b120ca0d4331806a508a000c16b0296000217ec55b0aca185215fc0f701e627ba119cb0113ca03d44c2414d8d26575a06ec3530bde143c37040d7a6965632041c5c70b8229e2039c4b1271612ca024c6c5209d011e0238b3f0b822c7a023c5c30b8e31c2016c5232bb5009e01680271b4500a638d8550804f08cc04180270e36370a013c083008e347c01492c7052e35b4af58599046645042098411080a121c6638db51b2a16040a6802703ea01246dc80730af21ca43f295e90b9216bc31a8dbc81074a4c6e14047805213c436984ff09664b9caf392ef09061c1c6e1402d805200b422b8db8805b011c23680292bd6165c11986d70daa06bc69691912c2200b420a85a7195e333421b86370f9500b623684f909e2153c014846d2c22464406b86d30e0e020c01640d780524bf412b846d0bce1b5c27c84f101ae16cc06e40d788da00a497e82570bce57ac06b85af0cca074627c84f121b5035e014846d2c224bbc06b81d12bd616ec3268d7b1b990746014846d1a5a011c2048cc6808f179c23680292bd64bf427c84f100ce011c69682570b9610842d880dda1b61992023c06708da00a4af58d2d01ba18dc0e884210b62011a0e8c5a71b790376014846d2c22464427c84f10a9e00b206bc0290b2e00fc27884ff285d020e31d8dcc808f18ec31b8dc6805b1b4c3838cf3086e31ea014c02908da00b40338047289a020c21192088107020c023944d005a00a423687d701ae0374684960119d1020e041802d005211b43eb82330dae18ec2bc81d11a9207b494b80430fc208bc31682bf086e337496196010ab633fc8cb86a4857f011ca26802d00ce00a423687d70466108c58c41d18052020c31d802d046658243ca87e3252e3552041c2fd0052020c6c3843519d600b423687d701ae58046854083805a019c023944d005211b42118047289a00b4014846d0fae08cc58c87571b8a07b49048d5a805b020c016944d19824c1c1088d7d0b1600a423687d704661b5c0d787572586366466f857f086646143cb87e703a218cc31b843883a31b5c36a922b1b36169c32589250aed020e014802d010633040e880df19bd074601b802908da1f5c278889a8107020c15f81d085fb00a423683b6857f36841d586d70a060cfc27c84f1035e36e46df85910d82583a0e8c083005211b43eb87571b89020e0418db51b060744014846d0fae036406f8d0f2c0233b20e8c029086618ec0d786d50dae0eac2d885770b2a00a423687d709e213fc2578d1f1b7e12946e1864d1905020e6638d83010616546da84ff09e212bc01484330742166c2bc85db08da1f5c11986d31b7e07441da8919173232120e8c4a51a3d020e6da8037038a089401681af010600dc0e2821109f20eac0d784f10dae140c19f917d0af200a421985f50fd21e649358d2919e100a6014804681a71b4c3318aac805357f401680291b29011e0168d94808707b40238ce6805300a46d18d791b7900a66d181d10086034c2cd82fd0c6a331c15f879508d60bf42bc802d046606bc6b681f50b921f8431680291b161654ad795ff0b463522014c23300520cc46df859519c511ae6d181d125410afe2cd86350af208cc3f185c903ea35b20e8c04301a60bf431a8233057e1f8c3f087950c5a3a8c2d281d1197e333c8a18cb083a33a8c3ca823303a2465c6a48d61228634520e8c2fd0c3a1e54235859b0bb615e411985e9035607b402381d1054a16b22f4cd4919f2461402f91bf19b111ae2bc8233067a0ccc117824f08d635248c2802919b2580c19845ad8f2a0bf42bc82331b223a8ca6e8d8d1bae0e8499b867b0fb50afe17e82331b22370415f8d55252e331a021c0d305fa18d42bc802d046635f466080430b5a1e543f192971a9a0afc6cf45ad8466461466f955d1b3a450c68d40438052166c31a8579046635a40fa92730fc61f943ca8729230a0cc466f842d2c023404021814f25d9034e01680d31b29169627c84ff222d10e68cd8d9a85fb54846dc40d3881a3daa041cd672bfd00b633387d705fa360c01680d31b4e020c6d687570b4a10e4670803b038a3474b0387930f3608ccb008d03244a36ac868864d1b6110e633387d705fa360c01680d31b4e020c3ab85a51b5216741d182330af646143cc84391b5a13c436984ff1a3a12dc2528b75123232142f586790f8916961088d830cce00b40698da70af608cc6d485a51b56176c31a822519c210e488a91848b4b00b433385a5044a33822d2c02d0cce034c6d382fd07aa1b5c2d98d5103da330c35780d11a05020e2bd82330dae16543ab92c31b52338421c91850f2e1f9c2d282110bea36ac2d98d5103da07ac04145a58b2a07148ba80371ad607d466140839986020c6b540d38cce00b43eb858b2bde) (ReplayFast.packedGroup 6 0x8400c801f060a09d433380c70752471c84285db06ba48b21d4c3050ac215cc1d487968ccf004494892c11cba035478346438606046416a461d8ad20064ad981de8c3300442b081c5013a11b422a89330baa374c9fe884b0c32176c447850f0c3a571440787ab032a220429b93b88c3b06544324619860a0a7a2eac455106624ca2d3d3552211168e29b92e088df143c1d6d35501b90eae0a884d4813b199c460845512660ea404e83ab2a920eb423184eb003e20cc1c283b984aa500a1d5d2a3013902de4168455034624ca04ec455126602dc23780b70ad215842ea80b70ade158401080190022007c1d586190c2a09549fe93d3016601f49348f87114a226404e864287570ee405b83ab0752410c811906107e624244598011003e02cc8ee43b98b4602dc1d785e70c3a1a441dc80190022169a348c7010cc918762d180b70032004442385a780fa22922d1c0b70b4d0ee645989090be2244205bc3a9282e166c1d583a9083215bca2380b70e024f743768529238e006412a80b70e020d741dc83ab00220ea420d8079060a533400f8019018e1bec77e40b7877215bc2b080190c3202dca0d93071f0e168c12a865f22b2419c7df8ff503c618722d1c019002201e42b48561075615cc1d492c106060c1435b8699096a13542ed88dd20d902de2d183ab0752107432f8011003e02dc654464f9ca607947df45a38022007c05995e2877311543278932876b1154499856f0ac20eac1d486d30b4620f434883b50c321a9420c83b9076a2112352c56f0da6158430c846f1166244c48485f31b510ed622a8933107a1a442d184f107520eb4230890d0caa0ed2348c4f10da615bc2b086130d221a9241ec6d3107a15bc2b08613065613c41d683a910fa11a40b9954890fb1154246883d8cc6168c486887d0da615bc2b083b50c3220f46e8487d8ad21584a1c4847921222cc2f98912908b1b4c41ec93f122e17cc45d46a58ade1b4c2b0861909e222fc3528da88fcb0fdc2018e368f27065c41646fb90fa02f44664647a1ee4eba21ac4351d81190e74781e71d59187644e88ab0be6224a1d7c3af08aa24ca1d7c1a50c8e0ebc0ce8844875f18741d793fd10951876321891d0c8e1bec29b861d0a8d1c4e0ce883c88df245c237890c8df7190c327c475122d187630e87cd0e721bec1b988f68c8f533c2b785690c8d0ebe1d483af0fc9191e12a86308c87533c1d683a90c86193c32394128c9f193ca6746459c8223947244643833a533c38983ab075223ac3c986450c86234420c884691d7533c24185a3108d1e4ea6783a908ca55240d287928e270eb41d4846d0e26504c0ce88508e27191ca6745db8e26176a472c3f31cc9223e0ca888e91bb1aac47548d984a20712468c3ab0752409482283f320c520ce0ce8195106523062b4856107560ea42e88418917f0eb41d4846d08c20eda412c1950346209245ac2692a4922961d583a9114a39341f988a987f638e2452c3ab07524054235904091371ea43e948718c064ec242fc2ff073d212e2b085730d324d6434b483f8cfe123483247e98d3250023f3c5170d0a435a3f2c52b096d1d5e1ab8756887f4d442f6880d0f5210fa3f0c5090fb719fc9c947d78e1e07f23e5c2eb039a3ec23e2c2f31e911e761a793808f37150c9b44797896a1a641d483af0a5212c23cac6d302c214c486c47138cfe1c4a3c9c25710891d5e13482ff05391ca613482ff07020b3a04ec8471212027445947138d022372357c6f90c7745742a344558cce18ec24384550cbe1552353c2f7217519ee27d85508cf3034406a8df08c9737dc06d8e708c7711542cdc5610ad217422bfc53f099d1156333857f08aa0eac1d484190b3624e447b8481127e0dcc1a4819b122e21449a890fd10222364451878f2731166e22a85230da60eb41d788f710e2064c283854110f915fe2d1890d07560ea4243841888ab168c2b48561003200442cd84550e0a095c12a8555038a0774243889900fa07ba22ac59b002215fc2aa863b0c9643742a083852b92468c2a8839f0a4611541ac867912a624a442f88c1013217c475c46798cf64202325c57f0c76192c29185250aaa11543538019003e031449f8011003e02c433c85ed10ee0624425464b803e15fc2a880190aaa166c31d80c50a6611b42b785610c9636ec1ae85e70c2a0e7c128836b1e121abc883862111991abe44480bd11a1192e31d857f0c9519e676680d11e1d192e2b785610c22192c840463b8afe155424086668aff168c1d583a90afe148438d91a5083242f22bfc7030b4615bc2b083ab0ae60ea4308857f0832244448989090bda42f48d2851f0d2e243c33f907c8aff1c0c2b785610c2219e42bf816302c236dc31d86a79112062442d46798e0619e2352c93f0cf719ec49285f3117d19ee2f685ef116919e62b785610c2236e4325c9390c77245c2f6893e8b37166c2f4c39d0aa9166e2b083ab002215cc1d4801f073a0e5c333841f090e120432592c1060a0c0c31d86b90bd21a74016867902e6166a33cc01f0a4a166ea198679107e1aac2cd46799d7e026448b46678b462432325c3ab003200441d48079083d192613295ce8c770eac1d7862b8a7e1342313c38525e91696369870888ab15bc2b084550b4917d62a085eb8a4a15422f4c3a9075e4a6a2d9c38b280916b625e8e7e8b47)) (q (ReplayFast.packedGroup 6 0x2c72314c5750ac615c40d9856b02c6030c06288950c520e7445f8d108c53058c4308b2910cd06ce062886d0ae2158c12886130366058c33c8db6836721b42b1857104a2184c44a81b121d206cc44f8629107717bc45b462996aa356c0f18d72836721b42b1857104a2184c1ce8b1d1ba217bc44840c58c5222540bb8017003a03140d881b3118118a60bb88950ae215ac2b18575018623242b8856b0c5202f40c4889721d2058441d8d0c912f188468748958aea15ac1c18381118e0e5444b8894963b15ac2b181b11aca2c740f385d11b992ca62b8856b036206bc3148621165243a46ba8d5d03c634fa594cb291aee078c6af48bb86c222ec9fd4caf85e24e4a654c38b12050b2625c95a0858714b4379404b85920b0c1a0400781ce012c0034a6194c20602642c6e519ed320e8d280c498e300241f347fd8a1e1a043fe910898bf1204a6f4bef86061ae209bc00d001204da5d4d4ff0f9d243e293890e91a31bfc46847e781f61f9a43bc163292511ae1fe846a85c30b84abf41b5836a21da43ec54310f907761c081dc829b0d8c0a640338b0600ca5ccc58723c9205619788148bbf113c2ef4b578bfa4dc25aac0271a792ca60138d40964b009c65a4b21804e34ea58ec0271a891c661a8871895c752f4571451b86ea146a58dc5b72a592c661969420846b0dd411a4aeb86ba4f42556d39726610c4e19b944e84f30c4c13c4985804e4b5a14ac0270529205619e881492a71264258494984de044c8ed49038da65692463c5710ad6469a44bc5710ad618a42b181b10aea06bc35b85d1112e1aac7d08fd703ce424a44bc8c50c42423244ac895112e188435b933e90af215c481847d0716231a484c35d0a6205ca463c8c70b46240a436d3fd10d923fe1c382d890db21b443c888583122132436c94702c61b4c484485790ae21b40d2888490af06540c988fe907720ec3108856928f24a447944d382a2134a49fc523234924e649488d2924b0c14492493386be0a6246dc2f111b524a60cd884c8cf713cc33d46318c621992492c1b5035e0a6248ec487234924660f38cba8f63145433f87b0922f04142604913a13e4faa488c68110d1243e24193be921b0d4c99148b3882612d2455c8b30d0222aa484c38506ba43a247bc65b0aa923b64768e29029637fa476c14f02923c92475c8eb028a052478c48eb9bfe04fc704421b901a20443b3878f04360c6c1c748e5865605ca471c52126cd03e608280f88cf317bc431464b8cf2192a46ec4810a9923462918d37090a180c9ca48cd89021552460d58b049d22fe43c80bd119122ee007801d015e4adc05948b391c61a144a348ab8cfe236a41ac891012e20d2452c69321491b0e7fc86c320f9228e246848f082211a244ec47d137d22664df8473136502c600980090161224e08582e30d5a0ddc860488f87164632106c20d25b922269a79113277122062c3911a90fb127409284d290ef16a4338857690cb01dc03a802290b7148c878485180be0f9a2eec5dd0b6215da425d5bd1df5211e29f9266908b19742eb45df8bbe022c21540118022512241fc01128f120f600893b28d1700443454837802223b2419c0112a3120b60089264904b0044a20482180224aba40ac0112885188e00886228fd70044a0c412b802204aa3d0c01128211e5e008919c8f2b00448b44577802215da011c01100451e4e89c856508551c4e32a924c8df71c1c0fe46ed80720f3235fd2b105a60762352c6d509f213fc40a95e88c8751ac04045d5a64213422b7c4f909fe53746ef41d183a217542b7461d8daa13c436984ff0d32186c2c984b08bb7186c8f184b08bab0ce401386d506561b4c14c91e1004e0ce4195829909e21b4c27f84b10c3515be0e88d710add16962d285d5169e17b45aa45d58be617bc5f745a597e22d5c2f88c0a8adf15bc6da41d19b86034c0e8459b804e07b40f98d3283a3370c1ce81d08ae70e742d2456fa3e6370a2b4cbb10c4232622b0c433160d11560dc8218876f3c5c6fe813f1c0d0afe7128e2b07ee389a119c2bf04650ed600687ea8023115400843a98d524db205bc67f2129004649981a50021027633f85151025004600888f6803313c427c8552802311544998019016e06546e9801109d6430c8e3809d29a611542cd91c70bb6007e38390868023027400880ad1ba6166c22a879510960ea400f85730e0e42221d4c59b0ade1584308845512660edc447888110ee22242f6883e80331154499801907510ebe1c083b483bb0bfc16840218a6e48a200cc09d04a20ebc2b4801903ba175400fc6a31aae190c46e4011813a094401080190022007c93443af88aa24cc1d788330ae715a42b98d570d690ebe04e84551266094438984551266166c2b485610ba218741d785c30d490ebe1d78621211518762cd84551266067442d459b84ae02721dcc63b27410ea60d1819d1041027604e885107521e4a1dac2ff25b502761d4845512660274412838506b6007c0b984eb0771027600c83a9002201e404e859b0f420ed230cce2303ca07cc7e743b588aa123a1d4c569003218641d4861d03b90ea630c8d570ad215cc1d486b50c850ea630c8d57002215840e283a907691a960ce88368d234e84333d15d27710ed646e85690ae61afc7fe8f8d1f8a078c45143a98c32355c46e85690ae61afc1c28163076a) (ReplayFast.packedGroup 6 0x10b40c383a1074640c482888df879a0f2c00492d091bb0e841d3934f0d0e460a46dc1871215235e37f855091a731c41e648978316213a1b8d1fd23be15520c3c187090e24dc0c3848106e224543c4c19b0f12213c42d893c90a70d940b94789869214643c44187830e21ec0c38853112e24fc446926d10b923261e1940e91770dcc45bc3a707461aa49bf85392a091e261d083a508ee17b43c4935090a7214c28f91a51191214e44b8371030e214c936889110fd214e4488852912f066c1b844dd89ba1eec2604443901a1ea42214371917622dc47a889706e2061c446854111590dc645b88bb11ea225c465892712a211dc1b84897918e225c467c51d07420e9c9a0867f2305225e46485410d3622b448d8897128a232e38285549193061c43d48c7a666213a41cc85904ae20e244bc3a1074a11dc44b48c58a8214942a948b791ea061c45b48bb830e11b4240848706e223d445bc87b08731c0c2918d4e86e323d41d083a5127a245449b85ed266610e44274187830e0dc424388a18dfe15521b8c8a1030e24dc1b8818f10550dc629e8523032623d49f1870306e223a42a888cb0a7e18843a1892c914314f40c380bd126e232c0c7882b06e2064c47a437186ba4f8c381802d07060e7c474867705b65504450418786e224f40c3846d0902121c29e8915032222da0c3c555030e24f2445c48723f9061e29e8371118a061c2928705071a22ec445892c917714fc8fe88ad08da22ea0c3c187109d222e1d184db111523161b8819111e9230e05180a900b2008a445c15f074e0e9429d87850f76222a460c5250a9d22fe29088dc9177245445bc15f07420e9c1d285190f821e9421d843d0bda0254482930f115522b6290912c86e30dc449e44e9854e3eea1b8c4e9112224ac44a882b09d20dc44568533116e213c87e912b0d3622e424389372b62235a45bc18b09d122b628f84e9115a22dc45d851d0a3222fc433945f10a922fe8ff891e917722b40af83a7074a1e1c407910923fe237c87e818b10a922de27488ad071a47b2456c15f0902121c45688af8a322452456c349074e0e943c3880f291619dc45693512bb2247a456d5d9129513a627488f51ba622ae0c4884e89d3057c274892a913f17b4a1244e98a7a13a244bc5ed087122461d083a70cfe14548c18d0489b7224426d48698f0a21a2274c51509d1225629d83a707461aa425f8891a21a20649cd44e987420e9c1d2867f266a13a2445c3a70746041c26048698f7621a2442c357231d220e5da80bd15a921e63d0818490e721cc81b83f520a921ce20083fb203921b61ba93c489bb0e941d3878489b7137426d88698d5212fa433c3bd0a4e572c2ba92830932125c3ca80a3001e172c21148658c7e43fc857486385ce0bb4171899a90c32aa40ca8c14909b143c9a393a09083399c80581e91fa501fe09b807e90670d940ba482f840a093a416c32d21d5003e00788648bbb003c2ee4011801e0042413c00f2af11a2e007868a904b003c4194823801e20b2401c00f16351e8600788248c47003c311412b801e04aa3cac00f0f4119e600787948aef003c2bb4023801e008a027c04f2425186640186ee8aeb243c27e95268ae306e46a9456b89d606022b1c4870aa906ce29e9352836314948fe41af8a82127c32e869a818b07fca7240c383c63f3a05bd0071f66079c7bf401d9f8e3e3c0f28e5e802f18647118f7103da3e62007c0c5002e0e6c1ca800f02c243a42788172802f030c007c86d016e031400b85750ac6227c12b800f035e007405788851116218c4178197012e208c0d88869122206e434c8e86836306cc06240c3816e031400b85750ac615c412a856b0186227c12b81af06b606c44568867032a063c467882721fa4c2445f88c30d6e23140dc86ab1dc106c600b8879018a02dc00b85750ac615c412a856b0186227c05e835b02c206c40d78ee91dc6344c0f190e907223bb200bc0c5016e09541c28163002e00740639403231a13e4874835b125e067442640c58cf20314497461385ee1f6a062c613018918a629291a50cc617d2309c61321fa251a309c0b710da23cc494852510ae184c2b185750d322104292885710c218a42a848618a4a215c331854f0c5318a427a91f890af14fc3f491fc908320ec0c98882907734144028739274920d699d939a8fd3198c2a846138ac615d44368699016e184445586130a421494aad89291272210447c88ef01f6026473e462991f2236c1a486288c23147c308462991f242ec4a046138a824e1c6a746118a824e1c24f41b386ae249205bc935016e0316436893a816f21b40628709018a251c43680c5036615c42b1816106ca02b430880b703fa06940fe88ef0bda374442b90e8816f158c2b8861121fa02dc29286130bda064c6a788728c27158c2ba8699212a449c45540b78ac615d447785ed016e4d643f440b78ac615d447c8697016d06ce062886d036618a441a883b115e17bc2b185710c2615d445d87e98fd2234a41dc83b0bde064c2fa88629077158c2b886130aea064c45d8699212a22ac24f8910906b18a406281fd0cf306944794629818a21b438441b3928e0316062835906b60e6c1cb886d0ae2158c309800f003a02bc0d881af036620ec7cd41b3912220d42f78ecc818b225431490e909f206cc062801d2806219c4308b29073a))) (q (q (ReplayFast.packedGroup 6 0x2ff23d7c187117a0e3434892a306b60e0c128848d294220a480687af1f0d22f664b81a5189d22ee1b294b88f870d6c5df4691989e325c0ce8a53032a374c3e18691152a2a1456c835303fe4d0c43a880d21de4ae43b380951546085445bc1b914e91a463e1818725460d6c6e98bbf116e2ddc23a8690916f0d4c45b85f310022ee49208b9a916f31fc2728c228d232e145ae85370d2122c605490ee915f11d42f685a28f8702b412b87c3091a1c1c065856920d5228687b934e8f8302843e0489b8d562d7244bd2c708d1213e4278ad0912b087c111834091231aacafa488d8d56308a43fc68729dd21ee43d809b0132280243dcb77012e292243aca95158e200454248718bda17bc5bb486f814e578a435c08103dd061e0c389ba90d3121c34d48678daa455242ec19315a1210e23d8c62830f068431e4007830e001a33ec1870cf903c60c380f08ab3061c2ac4715830e1c5231ec9bb108618f242ac5ed297d18f60cb8a52862b18842f68477214618f418a83112151213e05e8bb090934bc48b6484390864ccc6274843992e068c4dd483984de1e82418c7a10db920ae132932e905311d463b47c388fa11d464447af96fe2cb40dc8bf48f4f09a4a9b47a58d0232ba3c3c269295901869ec81d900c24a4235fc54111ad15ae1c5888f030204443d044e5a68643dc9d044dd8a42121469844dba63e5142260c5930795061e0c3819d09b5110e35590f8887b0e14181940902324c240a9832504aa014c35f8d2a830b150c09581848153028c05480228877449c1919404874f14ac464812a874b00f48d643a38906219a1d0c08702aa040c01a8022830f061c42784db074624b40d1882b0a6e06541d38d57280a0c8c89381a50a1e0e841d288fb0f5e23549fd92b9012a10ec2b588f0887711d447843a78a1e0e841d281a510de374c43f87af10d64ae49fd8875012a0e9a1d1c787109d0c7624e8125251d061e427831d074610ec0c3890909b910ee18e8915063a14d41d183a1074a11d42868c69012a15aa1d1c3a3098210ec29a88af07420e940d288f108ea151c22287cf11621e9c1b293cb087910ee26083a3115e061c4908187120210ec4a1852b0f4a110c2f9912b1179110e1d083a5088613923d2c187012a026c0ba8365117913060c38931074622bc48a85352bc602541d083a5074f11d42b543a3924e061c4a783a32bc6069448343a3830e253c286853508ea0e841d383a3074a025421e87a50f72130408281a5032a241c25f888c8f83208c25f431da7fa24f43e0850f06391f060c3894f030e4ae447087af1286374c26e47b587161e840be47af8a2a23722b5c547113610f22a9c6a911e9145e38681fc89bb22ec48044db830e24c225fc3850ad643ca21dc187112224020c3c4db109e21c40c384bf0a2e10ec44b88488877061c485853911b6154c0af843b0f4a1ee499988db074e0e8c41889172bc110ee26e88db07420e9421d843d0bda1eba2a9c187121614e426e88db07420e942a987c30f4a10ec21e87af8be6025498788388a2f210c46d44bf9216137446d802d0cee36ec2f38539097e0e841d383a3074a129c3d787b50f72154c3d484c102be10ec08295e110e9061e25f85150a26145c26e88db0946061c1d0893d122a213c1ae802d27e234d4812451791b612fc4508703112e1f0444b88db0e0612fc28b885d0a2a0c7228bc4bf0a2e0c7226ec8db097e137428b851510521c0c421d33310b9137641488db0e0612fc450831d129a233c26e431d90d20c7445b482988da15523e0c855119e25322a9c3a7074a14e43e044bf89b6231c26d88a10aa60e9c1d188fb11fa210c29c86a9097e1ee43fc887b10de4d6446a889506f2216c473890726961a0441488f585ea1b3244ac553114222dc47e487b9142154c44a88fc89bb4ccc42a44db8aa623d426e890b02ba136c43446c98b821b2226dc3a309b621ea26ec90b02ba578408284dd0a3a150447c4869874e0e8c1d2853910d1137629c84dc9217228449647c387420e9c1d285190f85241629084850a9d23e6455893c91d310942bb48db8aa623d245cc095087922ae29187030aa11f0e2f687c29143225c455855311ea21ec6ab884f032e20aa44bc553266623d2438c55311ea148487944dd874e0e8c26e45538aa6066c42745538aa622443c3d3fd1279154e495855311b61704319838d275a1c2444b45538aa6224436c8787030e0dcc45b88a110e2121448d891f28d232ac91a85930fe921c61c6870910e22512450c52523fa24b2438d3c11295154e450855327fa25422a9c5530dfe14942428373116e47f44a64553890a14942a9853f10e222ec4a648a18f0e248c4938373116e247c29f88d680531484014854e912f0e841d1907b20a2487c81848878a7e481a42cc023078e12c23f4c1d10a0d1e261f283e70ab600241e7478791d21e241b987e90f0e22dc8ff894a8f0f1fa445087868fd31e1c3f4854111ae225a3f4c7e90f12221c45c818b10b122e63c393ad11d1225e3c4878711d2066c9d688588fd31e1c37f8193033620c432d93b08f0f1fa44748897225624f443d8519074e0e940af853d0f0e203c9d788b8912f066c44b883091e71344477c5b505451fa63c489370a8223a428f87e90d3523a6474892a91af148c46b48e98f1223a447786ff126d23be448893c91d3) (ReplayFast.packedGroup 6 0x13b496948dda81e478ca3448dba71651a2306c26905b117f630685fd0aed225e9bc889691ab4b1c20f44a98cfe12a2454c47d08ea31ea43cce4d08d622a480a4873871621e2322c8730c8911ce08f84728f3b02843ce48cf823e134402c81548cd711d44d9463f865e52f43cb41258a860e2c8538181024a1e822c8c4751885146e355851a830f0bac99740838a8a061c04182ef04a2020c0c3854505de14c60ce8195139e095c4f0847d0042188440d871f0c7e170c4e544418a8a1642041c08304a206540d2853106ca449c0568187157a2ae455a844127fa2afa298c253010511ce08a8022888311cc286867f0bda45dc406880f0f521eac2a384e32796110226cc68509234e84355832d85c64ce20a1c11502ad020e29880ad030e068c0ca866b010625cc4bc814327fa260a0a1c54504ae22bc4c04083a9764d640ca80ad06ca061c2a284bb21864ff418292cf27f613b427580a10bbe008c85e811f08f2054c02b805909b2486419693db04ae08948f9849101063e1c8208fbd1eaa3fbc79a81e3028519ae9fe866a8de31e5c1a0466b815a14c46e99327032a061c3358a99159a11d429b85470f9a1ce4010825715cd19ae2988dd3032a02b40c3866b153a2b1429b888908fa095c565466b830e06542988dd308ea14dc5678889153d177e011800f27ed14c60c38443832a069455b41878a86061c1b284430716429c0c080bf297204aa221c1870886150c1c2945d2bc5110e0d291d1280e046c0c381a50bbe19aca03812d27b202ec21d85430a8a233c221870b18d2197c11291bf00a607bc5894443815a14c4221466ba80a0cb445d9407023610ec1b2812d0a8619aa221c61b0a6e110c6068c11178e306423a8888888714dc37893a117a2110c5ea48cf815a1c3c298861b119e2354378cc590de123565cb8c17181a0c5460c48cf97a22f645ed8315171d19ae184831d27fa430c9fd84ed0142008c02f84d92a0e089415045df863a0e849fd453182c614c463493b11b4a177c305866a830f061c1c594050a8a09448b048c98d5646c49d048b7833a226e0d28a38830f061c4af940701764ed409681a5033a28a450586ab27420bac40c881b0ef61dbc997831f10d9061e09685431aae0e140c08105033a068ca60895b12ba1aac0c393a0912321740128703192e210c0ce8a52911b1c0412d48759e06035472c4871a8fe3b5242ec843189e066c5294843a7fa0092414c1d711fd1fce24083bd08351e7605380228f2319bc07584a08bf7182c2fd85768e4f1aac60946c98d5630da35dc195033a2772338c6ab16110ee629b83b885970b2c33886ba8d230e2c10283651176199c3da87a11046531c85346678222298230fc39d1f3d110e23a8666830f0734175949b1031009664d879d08860954012879d116e1fcc0c388cf03122a1453a921d154509ae2af9270830f061c1ab830504d51376290854909021fa2135c15b2a6609a4135815702b610fe02a813a804b1e74348802509ba2352012cc99030e1a443ce88b70886009429095e10a8222b486e80bf104604443c88843087e127c42c83c710ba00a433b90bf101a1c7c1ce8b2d02b6171401a86410bce51ea21fc69108861e740c38541004a22b442188b72bc24c2c128838301ae437405f87910482175c2a088ad03a21484af088230222437405d934b02c6353c0148c8307360e741a0843f105209d485f867310162034283871d0e5a111ca7880e3012e226c364443f81760c4c223815b29e200dc14f8677217e203439680e3012e05ac44d85c11e8d00960c386910f3a22dc22195e121ba02fc411802526960e0c0b4813d01ae1fcc05a8617193205a443d80bb045e0d5443894251d9a41fc406839d04960914446872d1d3e3b2474890a108ee10fc071861f08021c9a3f9c79d04a2110e45b86910f3a21d422184dd0eed110e45b84430eef062456844438d2221d445b854108863264456856910861fcc5bf4443830e1a443ce88750a8222b40e895e1020a4d2c86e8385116e0d6446d88c9105242fc402877711222f0461b8c0506fa110a464d34b0a82058c2909403011e0234ace8506912320a485f8805101a1ce43bb871f11922e6c5c9889121f5232631088c90fb2438c23d8c1c91b7150445690dd070a0c140ad950f28e5232659a8b09268243dc3ec4875916e1e7446488d504ae062443a48d58d221e7438288b702d2061c1c28257093e4f6c05a887b1052186c76948c9916e235446788c908ee062456348d58f3a1a440c3838521ba4d2c06b88d5178230dc35593d9167a0bac0e68fd7073a3ec246ac8b706aa15a48d98c76919f062457048c986aa062454a91b7158d231e3108864916f1a443ce933314a51e76627819b0f3921761e384b48f3b313c0c38691118e21744648a5306e643f4056819306922a8c54282f10d021e741c78ad90f1a48d43b18771012a22dc6a948c98a820e2c8538181017e208c3f88a5290bb2174464862914a523269a588c91912292461190fd19ca0db45f58871218d23269a58c9914a630a42f690fd06da431c5fa48c7989e066c6278691030e294c42e90fd06e615049a588c71192145464748c990524e4c3d282e71795231e8939235117b0c8ca2e47af8662468a2b8c2f30ae11a4645e838d0d22095437d819d14a622f41c6869104aa1eba414c6810cfe)) (q (ReplayFast.packedGroup 6 0x3eaa433d5c71c95215603181328fcf2a1c3f38aa48f7b387480842fd89261ef4a6d418784ca061a137c26f2705061e3888779030d051e17e9198828b05140a781471c15051671781451e99214e3108bb28fcf06e453b472386021e1a145c7e70e460a2a345c6090d151f66a6d916702f51ea647994068e771aa499c94a48d3b5034908467d83722c2a2ffc389295915662ff869c84cf0c0427140f181e2156433e82670511146e310851b0fb11bd61b986f48ca71b9414e428b869a0a2a322c23b0e761f9a2f5d40d22ad138e1349530825f1ab4a6d87b9269903364de812f1366138c12b80cd0c7a270412a89951002263a271c9b3019a17ac31e9333025a27044df85ed12c6509404c8805101a26941bc86ab0e721ea437c84e310a917ae4d986a7019a17ac38293c10a4a095444580c9217a21244088ef1076626e2320c65b1b7517ae2f586a68c7b14fc45545eb936603342f593c123fe4d64381846d138226fc2f6899f0c7a560a158c2e3056117ae06685eb0e0647bc4df89b91382144c33f85ed0db618f6406871f0c8917ae29f85ea819b26cc066838d0ca618f412b8255132a19044c74811925626523d2c5390d52435488793428d7f4ccc35346538ca6270421c86a792c606244bd4653a7fa2702066c9b3137e033499989c10bda258c44f880d0e3e11dc322d373130d1856340834f1069139e29c86a927e64352110c983031225b2066c9b308721c0c6dd80cd0ca64594110825116ee03240658f1301a208a476842218ca600b43448dbb0e060bf405a89590d6a4ab476a40cd8872194c8b28703005a36ec1ae86d309ce09440658645070216342f382210c2a0334433924a8c2b255c0c4896e89cf00b46dd858d0e060d7417e861515d615b435a84e707060e7c1489215236a261a329c52327bd191e35490708c8b1ae45bb8b8f212d19061be83a489cf032c4df8b77255a425a254c493095104be09789a8874b191c9bf412f8c8226f44d9812f09ce19141d2885d23fe198c9e043a58692066c3538956825f139c32283a526b20d241b98653100a204439c878f26fe2174096812f071d194e28c9109133d19165cd84e7074a0dcc292864510ba04b442985250692430c09790c511711916672899089cf270435f83a592aa139c9ac8373074a26b428c87a5177d0e9637f860506d231a49d88da5278255341d28555090e523c32990bd07ce191245cc519275e44244c544e792aa25f428993fd135a19fc682880b101a1ecc3d48bb908da121c85e83b3094e139c45c916c977f064c4ba4bb992aa149441d91fd10b925f60c9897c93230dcc9bf8817213e34149d78990976b0bdc1c74bb1a96a4eba320c9a9137a19046728b9a8c8326f44df89a913662ec44c7834926a2203438f87670bda11dc320809b29e6086c0f88986976327044d4885b1737066c4b14b939352064c4bd49ad935a064c4c1451b90361dbc40c877b0a352e3e4d286b1137523de47b93b0970b147c259460b864e05ca1b3c3670c16161c3794b7f934a0b9c4d44959813602644ac4b778c42265222ac6ad0ff9037604a85ef01ba47c422a485f86ae217a5adc09716b52d7617f92b296b3082c58e427984f2569a5aac2db0d521ff259ac73929492ca655494b30f992a3669c8a8c941334e4a528a08951b52945464ad996522b62272c35309c92cb60ce8960965311d40d18b29033a14dc4b193fd088a2702594c083131d2a2654485f315cd2c761c3918e93f7026c4fd4b1b86920d1c4f14b09abaa151a56cc1a3136523f647e8022930315144c04ad1834626524b8c19512e12b1e0ce8958955b11d41dc4aa3833a25b254ac5f126792a2e1be91ae939b026c4e645e38bc610aa542c5ed0be22a2a4fcc099013627e2530c099013627fa2f1c5e3068123261bc88c890ab146442a407f82a201fa442c381110928a61de8c5e9403014c3ef421b868a086a119c13d0465277660c93af16b126de29b844486df0d141b749279f52249c09c499ba13a41da4ccc38110bd25e601c83d292e73cec0f58f1e91ab235400b4079927e250403c46f18dfa1bc24afc3c1083925164a284d490cf0e04433428182a2010423941bd850206f24adc68515bd2546149869c929f50342e8494d89d6483a4a5c4ed09d613424a3c421083616248bc45d98abe17624a2c49b0d6d250e1038092928300e4258493f80aa01649b7493d88ea2f9a49dd20926420b5249cc5db096504c690080b1026124de05e8bb68263562409840c38072570205bc0b7018607ac0f88f70926b3e1c49a81f103c63ef249acfef03ce3e92061c0c31f3124c627584f708d124be2ad92a892531404494492d8a1e14344db492b817a25ea494c4ff2b220d0210fc02706b2087c97c4927869e0d3452046e3a7861b8a452c5291149242e4858ab6924b106401c842092470f2c2c98aac924312542678063240d247e14b93028b4711f42d1491b88fa11d452649178a162942345c52d0d15245623a8a449223143c2888a40921702f45d148f38236150c47991fa920f0814654490188f211f463348ff807248fa47ec1652a0523ee01c815491f3156c1e948f5817a2eba431c08f085504be097886311e904be43188f8824f04bc093802291f30be4178899891eb268c17a8bc691e331645ed867f17a9239e13a856703bd236e46d8caa91c3) (ReplayFast.packedGroup 6 0x318a271c4410a12430c0d284e28f8f110428490c31359138e2a287c71221110622084e323a520562a387cf213e0ee44b2419f940e067c5b645e5902a179240ec07702b5194e29a89670dcd138e27190c309d64ff422082770ca6193c1c594050ea2217435c85450e1656aa329c44109c64ff495c9359032a14dc32981a50b211e9e01a81ee89c709dc22089d50c9e139422089d504ee193c1c5940510ba1aa435c854509c61c2c84444e384ee11044ea864f09ca1104271827713aa193c1c5940510ba1aa4220853504ee2754327838b0a8a1b9c69c881d0f56151c2368c290c06217c3e381050f4d217e0c08bfd18190d161a28bb48f4f34e440c910d24461c9a373c1a51c19194e0d28abf14fe2ea455c44e586021e9a271c261088309dc2208b9104aa138c2208bc7108609dc5c8854527fa1c1c61e8bd489c71104271827704aa2e42271c44104ee2e44271816307060d5c2a284e504d20bfc61e885f0ca61b4c5ac8b1d174220941208bd92aaa429c37384f7113211a4aab9474913315140d18899165a12344ac8eaa89cb068c44e83b9033a2572271d1cf08830d5c13b83051442138c32794cd04aa1102271cad126b228840ca84e309c92b460ca8ad094430c1413b854514424ff463b864f2a5e572263bca21032a4ff495c8acd08ea0ee42718ab294430c1413b8a210c9e1e9c62fc255155b2ab4616878707712ab60ce847d077228b2510c357032a2ba4510870129064c240ce8aad13ad28860ca95dd032a28841828c5f02b528860ce847d144131c6349945298cf443ca6d4ba986a62ea42a34c3d870630f442f44e3860a138a631c30506ae095461e93e888df1e1c2378a5698bf0c141ab82692a6527364e68e1b1501316601e938a987b54bc38545b7897216dc0ef4b5982ce2d6261bd3fb257255ecaa6813a8d7b429c10586bc9853067448a46478d72191a5adc09916b5308ea4187c6983b12e4a4c85b78b6e1352345c55b0aba1a2a60bd2fd08c1304e1fc9046981b05f40c091e728e92ff6a3a803d12992fc6500953497b30cd4193829c97ab12ec35c95aa97933d4c25e903e96ff2dfc5894ba184d20d5c89e8728972f40bc25e8f4e928b2514268431d892a54f20c2c38b063a40843d086dd03092e4632791ce969f14d423e863b29292bf60858f5c93330d5c4cc4a8d8e722a32556c50d155a274a3f6c7390fd913965418aab09ca2b3a574c19d13c52b460ce89d8944b188456a4a218772274a505c1ff27892796287851113c5277632781951521225686184f102c20c141ab838104d2225495949cf93ba06744e749dd831a283a4b3c63b1a71193e0d2864f13ca2e444b3819d13ba283a4b3ca21174211d4286896707722e5c18080a7033a282a4b3c19d12ce282a510c19d2572283a4f2c64f15a119ae2b395688c9f19ac3278ae914422bf41be85370d521be440d819d0e3e28944f2847d27ad2886041819d14412ba6327866b0106210c9fe8ae895fb193c33581a504ae2f4a574c0ad225624f45fd8be7062e2fca327c64f04b51f0e33982748c9f193c3358bd88c9f4ff45fe8bd51ba619ac60687c30c9e11d45f88b4f179213945f4464f8f860d6c57e900d15d20184609839d0c9d304e0a884be8c9f005c32786611f0d2bf61ad95c90cc6197c8068ae900c224d2574cae9160a200457e4c0da5462ff2327c0170cc2193a602c099012e2d3a5fec66b17d706945e94bdb8cfe287a5ecc19d14392f5633581a3133d01ee601807a97a352a49484bcb8be630f2237c9ff08de296248bc2eb271d1e1e0ce8b8e8e4f067452846af8d521c9a335c66b034a067435789dd070a4f6c6ab8891060a15143c382570e0e245c3499545044e0a7a48bd4a5103a1eac29a8b8f122d1e1e1c293db111a1e1a48bc9170a8d1e1e4ee838527b6355c44883050a8a1c1c32c865f0cc61e1c35c8a09102e207484f87ab17962f442ba891522992f4629a87b91486143c23c8546979727fc3dc94f514a127761c290c309d6518a357ca3927fa4ae49b2853706fa259c041885d0b221aa43574967a18613ac3a893fd2572259c9fd496b81c2036473592051e29259e29b93650b222644a03885d0a8e1f343e78739213e34e44b2c9dd181919ae0ce81a503464744335853727fa259456c896112ce143423a863b2949259629b948312d6168c010847d0bce2074aa287ab27722592335d1d1034619ac56c92a312c519ae0128963257224b429b94a5103a1eac3358546978f4a8c56c4bc18042295a5dfc0ad04b52ee617387b08fdb1f343f6854721c6570a5bfc38d05f22dfa391c3890e451b2635486c88f631ab43d84b8f88fa295a4d9c03523cd26b628889168f8f0d8c34995590f8d264660191ba90b31c2caa547b9833a2962053d3fb2186029c05084eb104605fcab0815289871a0436687f90ff61ee484f84c2842709941a5878d04261dc433a478b8a4e2162109c78b0f1a1e0484f8212842f53e410b428da69e1a1c07d828c930f0bcc76d497d822655f2474c46522a60f14474492b925638547ca81ed1edd25be192929481df0c94077496d801a002409d49579c5a0524793492b9256079c0f98e2092573f340f28e62917322e449581f103c63f22495cf9103d63db245ccfff1ef2079c7d541e9917207a40f581f51c3d07a67e481e91cc122e67ff8e2d03da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23cc02f80c7077a120ca1d40b9892a0e2c05c952711e5039624a85430236134490385b502c61b4c8a284250cf2547c7e888f3056e53a419182c2805f067c0178dd3275a039491a9127064a51c4191844117d60a0c086811901fd0a0e23a85910d520bc43fe8c7c821b14d40d29365102903fe1d0817c81cb067c0178dd301de0962017c0ff1852067407f802f0a6a067c44d80e5021a46842d38a58821b12ec294870106ba4f74984865b0c8d03fe0ce802f116e520c2208a1d14b214441b78a2c81cb0954327402f833e151401780e5275a374c30b870d091a03fc08681a516d5043630b80ff021a11d483381a50be63172086c1a5189103fe23e9067034a03fc5b185ed16d903fe23e90670be211f483381a50bde312a072c19d005e22a42a2848d016a295c4ff889b088229142f8809b1d5e3ad430b86e5073a3ac474c8a1d050639da017c19f005e374c077825c805f067412d802f033e28b408c8751281209bc27a80c1017e1e2a017c19d033e11042a2802f01ca0e1407f9129021a060442f84f52a4e123a086c02f088203941c2825b01fe1514383819f022204343d090a709ea549c2a2848f1202417a086c111022e110489483850a8a067c29384bb078e0434853912509fa125ca3d84610d32558c01a848f0ab6492420f42a5848218741a0410d8016124207fc02f054a1514383819f097615149de848f1202191a072c4a70dc100be12d844109760a941dc8677065a0d7450e86b1070a067c35c8527094604f42a2822f276e12dc9488181018202fc27a84f70f16003407280af2b3617e437286791ec23e847a58599048a043401780ff1fae1cbc31681cf037227fa25bc441054a0ee433b832d06ba0e14369819f02c60444222866d00160d042578241214d12be0888117092313d43c5432d8dc21ac41968d38877312ec15286b9033e149c22084b70c9e0ee4248838506ba1ac40c086f309ea12bc1de8451120241721dcc4b70da60a940b1810507720e141ae84e31046490c27a87372aea429a271c52700160f1c9969402896f149c2a2838b09c606040be84f5277a12dc1e387a128e20c94377870f28e60e740a944e387161b4c1528163020a045c08883b906ba138c3d0882304160d04473910089c70e2c2938163078e12dc27a873708ab48b485343b987721b82222c38b02c6044441187a10cda1af21dcc2e304ca23221d4c455294909ee16f869e833f09ec0cf84e307722df463a89b71929067e1d4864f04f6067c2228baf192a0df442693eb184e2014096873926fe210a22ac913102d11160cf87f1075209ec63480a3104614dc0d28b7d189a2ebc0ff94832522324c05d90b2875309ec0cf844101de14dc9fe932717e60ea42d383b988ea31d21d4c27b033e4ff464a427b833e09ec1dc864f09c611144218d5707511116327845508ea11145d544558a6e142c2a388890f9a2cd45db43b984f6067c2d9884309c61154329847518fa2c8c35483b88ca714dc285854711121f4438e86a916661a1417986cc88ab14dc2858441127a151c3e687cf0e72427c9bf831126862fea13dc19f04f603bc6ab84e30c9e0ea622085450c361c2c342908684f7138c0cf80ef0c9e14bc42190f30752110430d85450e1623c45d184551bb20df4a52873b04f62d94ad3881689c74ff40cf44558a161a14409837d17450ea629b83a881df1fc407781111062208a077c38b0f6a060433384f501dd11161be8c7d2ada4d3a1dcc2f30ff909c6342878e833f1c9c0ce819f290206941388a391aae00944488a4908ea0d741dc427184e206940cf94810a6a28e4522845509c627fc52c8c290889138e1ae888d2611115632784e30976193c05a86b913fe115450486a90e02205c76a8ddd13f22a2c4fd42718a6e06940cf84411472194c373827104aa246c4448a5884e314dca40825512362c2413846e7833e52040d28c5f1471194e2208a1c8923573451c419f935a06740cf43ad88fa0eb2237c47d14d1067e393819f08de1244288c3030232055a248d48308821242271ca09102e427c9a787b889232874516884d14b111be0cf8d5708de22440128a6306ba11f41dcd309077228c2237c19f0a6a2ab43c385470fa61c7c237844104b609c6181835d0ea213ac08c94091aae54dc122827105aa1ad4a0686f30bce295c9b989ec88ab14d43c3863b1411067e0cf885d08aa5014191812d08821b843738491094f213432944918ed619dc2484455833e21742d984e2833f11043708537092614440cf87512812046427584f708aa194c444934f0d0e11b440587b3094e0ec42318087015e00d45aa81528dc3069450c4653834a290222ac19f0712046429b860310be11b422a419f8ca61b9c2368d390d62205c40c909f221a1c7491181050dc2193c9a787c7142a067c52047c78c06217c191876b0cee1e3e171959e8dc311b4220838b10be179c30189270dc21ee2288c5370f0e11562a387cd0e721aa4ac78a3886df0b8c22a42dda45232820cfc817103e427c3c7934f033e28d416e836e85170994171828a89c728e4327837309c642e440f44e39782283a220c4e3088214443e393590b47068c4b144e38882143428585110a1e142413b85452186065427189dd0c9e275c4f189db2a8a308c2f385a313c1138e2208509218614342888a450a8a1f1c271830518e2) (ReplayFast.packedGroup 6 0x11dc0af837f017a124c85788c7220e205c40d87850e5a1dbc21880e3047207b45a041958ec609e2086d3fd18a9037661d8083817a1f62010cc51003f06940ce801f0b46007c010810d010609540d180dd04a2110206ec0dd113a1b6436680250d86374c4dc40dd8346519c4c0819f032a02b487780dd0d75067e12886bc832b1b64141410d803e008404181a3132a04348e686d90d9a0ea4012410d832a1862041d1d1003f007c0868251021a007c010819f04ae2e3c00f83170a1e1b6404180250b4e193a18bc01f04a214c400f421f84d20d6498483032566055c0ad821f023a1faa0cfc10d003e22ec0cf87c12bc5067e08686d1003e02b40868021032a067c12b8646833f065400f80ad22561b6404180250a6a143c0cf8ac50d86151c54e87cd112a2a320cfc195003e44ac0cf8a93115e095c56e419f803e1b640418317004904360108a390db2007c04180250a6a143c89580ad021a1a441968345032a11d40cf410d803e02b489586d9010600941b7864f0b22043216ec42f0db5067e36185470dc22ca2086c6c3189900860d1802105ba043455186991481043601082dd032a068c2a2831922c2520c12a835d0e0225840cf861904ae02d45638959298256d408643198042007c12b802114720b769fe831927fa007c12b8c548043068c22c82dd1546290400f825113ee11bc5348a150042188439242dd83460b744e043198346270216ec537003e44ac0568083264e210c18c86d11152151c3e6847d0e720b745e2447d969e2eda18cc01f0106210c056912b264e317418c86e7169e2e9a22cc1a30dde4ff44b1801f08fa094400f80830c9e136422c90e5112219dc507873b05e627b226cc01f010614dc48d84d91426298c52694a50a1a18ea26cc537141e008431087ec88fb007c26c847d04a2273a23ec47d0c42008440d871f21c651da34ecdd306060b5434e94d28ddf4ff451c45538aa61fe43fd87390ee24ea437c46e78d22007a16cc38b104a075c876883905b10e9e2a183a7240d1b7605f86dc8dc31a44102836502c2094454d83012566009c58e46d184a2007a366cd57178d1b0e29a8888888311044cf46bd803e11040ca89748d77007c4b8428395b21aec14191ef0b4e009235dc19513051ab65db869f817a2b5a34cc257003d03fe07f882c8cf31e5424184668ce31aa4a3f466d8d4205d2333ccb7257e34ba329c0550265191e23e8475159516665ad85988c3f0b7c415432184ca07fc0dc82df064109be1a5826e8c3b0f9c985805f02f918660cf864f12e917e608d81548b4f14d42d3450b8d5219c213dc26504f502e605c878a851b0d3414644e38dfe23da254c515095103fe92380fe895f13648bd444586ea282a1d0c53927e90b2e0b18906850724b4066427593ba2e520cfc277172103b607687c2831b14ac46e40ff866a0b2a017c6d50c31007e07f802f003e0634541401f81fe0e8400f8dd313fd03fe0ca80fe821b06e474540ff833a110400f80ff09b604340cf82750742374c01789e3109a272c4e982f303720c0c7bf86590cc615d448a8f86833f0e8400f8dd3005e0434a418e1b016a1c040cf852906ba11049db828281ff00bc5608441005e0e8400f8dd3095e11144f28ae90d024424405871d01fe51da222c10d0742007c6e9802f08820d7438094832b6a02d470d82839d1606e40ce89ca821b00bc1d0801f1ba6136413a844128ee4874271835d0506007c1d082751ba600bc26c9477243a138c1ae84410a524edc08681b906061114285839d0bae14a488c9529028d142e35d8bef0d5a3e32141c529276e0a0ca3b4479801e42d40114445833a274a1d6c6c320fd04362e1810c850706e41798f74821b06e49f38f98803f065400f810c81ff0bcc368401f803e00bc0ca8ace803f0e84017844101fe17e400f861b05060eb4343934f101e1eac1d0802f0a6e4ee407080df01b2396c75d8f0500ea09548de43ad832a1a1422283031ff60bcc53d4283832a2a7a00fc1950bf211042a2861b050619fc00f42838bf2110430d83a1075a00bc5738aa70d0a2a9c1ad900d14f60a0c30f84428773289454843ad8bf2142c01784d909c614dc1d640ff805e42f40ca84410bf211e41d080ff005e2a7c34290f32bc614bc04a85370a16151c44487cf07722b322fcd3fd01ff06740ca80fe8b3327ec51544e3832a2ba226cc1952bb912de8148f3d094a41f2257c19d13a1129e95f815a89230d4c9d7934317d1111656f84d91565110e17981b90b863dec9889002878f0b8c32443b9876653ea1d0c02f08850dbe0ca8ab6868b065455a41c9a07607247cf432d832a2ae218cc195157d09be0ff826e854b0b9c5e7428985120c641a24283954e06e453d426f84ca0b7c9bd4113822609ba13ac02f033d02e60b380b8833f110454f410d805e2a0a07fc02f13b1039608c95668173149c28384270f1500be0cf802f017203946e98d57016a0094448887b06ba4c2435c819d10e103960cf802f10ba10ec45b40b9805e067c22080b9070a355c01288912906096c07292910302030405f84f50f16549c0aa800d28e50396293835d0dde1a24984838502c60444222827500160a9425790a68173067c01784410a8a2174a0380b901ca12542a1811b09a223cc02f80c701fe547c21380872252566a07fc0b9092a150c08d84d10a4e)) (q (ReplayFast.packedGroup 6 0x33940af4195803e2f5c62d8c471576305428c939082bf007c1b2912702734ff430d8e1d005e210c010870b032600ec09695770612404201dc01f15a500be0178083007609541c193db27fa43f4383403b805e43f4041822f09764ff409c815f25724fec1c590c304ce13ac85391bb240a516401d81a30c6605ec35c870b12d641c481e8e6b1f4212242c183ef0cc2091484980431fad057e00f813927fa00bc87e80a725724d64133815f03260c646238b6910c219fc633913082bf007c55d827915b504e69fe802f21fa020c129801f0a2d00be0ca9333005d04be6058aa718022c145e785c3025d00be09c8271005e020c077815e827300bc0ca8525010612ec10d823104e24ff409c81930a720dcc13a82830716223c08686a9274645b440b9205007a427c9a1891d0c3a0a240d784b52b2a19dc5a6913117b90a262488b50850729f41d28a9c84eb2a9c9a582a5217509c60178bd28463020c129821a821b15042b5402f805e4ccc0ca402fab9a020c0ca821b005e1aa425d86b904621a0413a82710a72043414180ef15520b8c9a94283a24e0c8c91a912b010612ecabd8ab70a82223c0c0849f035e49b43d08869240a4c2c32b803d2b2a41fc5e58b60821b2ae4608869101de0de40864275a73620643bd8893181d08c60418195043600bc11893fd18322afc13282e30a820e2c07c81808463138c1e38c18805f57340ca934b156e09d43408083032a086c1c3802f0a4a4e6c30a88170a321d8c3b88283225648d404a823116c615c458842838c2a14546264231920a08c427a959884eb020c0ca821b070e3154017c52502c20da49d686ff0c1600bc6d28559276109c61a7934310161c741388c0e843709846728195846a086c04182550329097600f8b0b17622c9a109c34f071e4e4c27082128437573401041a78be6026c10d93ae81c70bc40dc828881bb0d3c28c85f325ca0c7c371408381064ccc04181a70106038c06e808321fa038c0afc193153d037687e8bd2818b52d436f40a7803e2b940c982828107007c071808304ea4ff49fd90c326b22f0c2758bbb014e2a5c3a88b9d177254345d240a7803e4ff45e19359177619fc861850925722eb49fd809502be14ec0c98ba506fe2e743ec82fd29b603643dd94fb213e0b72041c01f01c6020c06280dd0db20df412e8385062e4ae49fd90c327b60c142758707014e538432f93d9240a58040f78b27074a2bc218bc01f1ba6031436c8bcd1c3a1cec1758b0284bb038c04180c501ba0974010834904b2029c0cf82db0de9097600f8bcd2aee2f5c1a486f4846b007c5fb40dda7fa0692062c01f0ea213ac8618bf68107007c07180c5046a374c04193fb060a4ae406e86d909761ae40bd86fb04ae30dca30816905663b5c3e58a768107007c0418bfe846b03741a2827904b9037600f837b27fa037457240c5803e038c06286d9046a0d6c6e993090e0e095c1338aa517fe38745a9851506a620d211ac01f01c6031411a83610602575c959832d0cee038c11a837d0a2a0c5cab6948a862f038ca898316818b0dbc062837f912a099a062c01f06de0d6c9848dd306fa12ec5528c0917fe1aa49bf853b017a1c0440c881b180e44343b7862121aa031411c810516a6072c34e4345803e0d121bdc01f06de374c9fe8ca486df0a0c00f819327fa2b921a2c23506c20cb618c8193224e2b6a18cc01f287908d600f823517ad020e00f8bcd01062a9218bc01f16d22f5c0ff867f28c90a0e00f93fd18b509e600f8193155e51143d8425d803e2aec0418c14846b007c87a410d96ce0e9462240e381c604340d3c5250a8245b445e8172833f007c6154169803e30944008b5e821b573400f810d032a0d3c36c80e302ee09dc25d8169027a00841ad8dd30c3638740cf86b902f642640d387450c5a095c32f839d00c24034847900f1faa3e740f1922f0f4a2cda0cfc11906061d4427590b717a20562086c19f2666043411a95cd174d08d642d819f803e04349fe8bc2821b57340cf93330219069600f8c9e833f57340cf41a3803e1f5a0cfc01f04ee4ff462d8dd3033d065600f93fd0df5042e4008a8281c7573407193330215038e55b810b0346038c36c8277032a032448582350d02069211ac525120a13d48fc85db0d523c1a118d235224e044c054811d02aa015c4b741a5869e20d428c8c42832b313407185150c29042e0d18195003e09dc07182571ba61b6470e810b152e2a1c0ff92e525462b22085c01f1ba609dc07186d90c36387412b81a50216007c5dd93ed1861042e0f6801f02161f645ce410b86b609dc25d86b902f640347ce810b033b007c0ce41ed803e02f45d941a5803e374c13b86d90c3638741ad8303201a4e74402934f170e1f1459b417b803e530a085c37b02be0d3c08582650d6205ec3a1873d0e821cfc388876f0ef608c411a4195803e2e9455d837b02be038c1a7868126fe20d440b851518ae48d4895809516d2065439d41a383464ccc0d18ce504b9068e00f80e30db21bea071d5cd003e04341ad8dd301c64ff40d18bc3177a2a64382893726121f645cf41a3821a038c9fe81a315ae0d6c382930906fa057c49b8257185e09940bd95a91705068e00f8dd304ee067e70e873b05e62d020cec67d16bd038e5df810d2666007c0868dd30a724ff46468cad15ca2f0c65285130c42) (ReplayFast.packedGroup 6 0x7a40a981c3047e012a10cc6d9201a4afc98893c7036e1f4c0f4821909211f4e9e392bf0d421a2e122864a89cb12440c4852a82df09540b7823088ab058c120949f0f4105be0b7835704a24bf412a838327fa1a2c23f8547078e12bc0cb809708aa186424680b50e82139474c82eb07491a2e9fe868b085a02d42b8823788ee10b42f8809b046d1a2e97e87d10e5a11560b180270d1614b416192c308d20a4c27b84548fa34ff43e647cf8d86062427147cd88b2062401d416f845609449e6816e8433025c10c8767101a433c0d2416f86ae05bc22c819702b60e8a3e3d30906060c942ff43ad8c2e0eb23e2c9f9012e28323e1ca2909ee2d2a39dca8f0312283239bc18f01991c9e15785068dc3156ca8d46db93fa17bc52746b1950a2a042f78acc8c4f2a245654109940a2a545264107820e042455845358672009c14c453387220d0221dc67f0b864c7436d431584ae07f2094c39d0f890046094862726660c5421d84410a6a004221dc3150252355c95180cd1ba60e149fe812d26660d6c29986b1073e10ec3b586170f8914d605f842e8877095432f865908761cdc39d80610a6a17cc0f446b185b60e740fe82550e4e1cdc370890d0e7514ce18a933304a210ba220c0352bc50c56094862701764ff495193330e5a069418a846f04ae0b86400857082534ccc421802f07460e143e18843005e04a422091c9280614cc082933305c2067a220d333108600bc1d18129033e210c0848385030214cc99982e18d620b8469c8819221a4354220935904691f0e0948843005e4ccc1ad94b70f860e8c0cf82790d620ba403586b91c651f0e12a9333097f0e740fe4129897e04a4a7084eb21e504a6421802f024604a445880cd26664ff46e995e30f3a48143e147c592ae053c0a58e028f8723b417f878b0c36396c0a48f3e8e83472c23742e580420b943a0802105b6066c22c87c1805e336c42147bd84d213942ff47bb882e50da3dcc41500720f4200fc01f2b091ec600f95808f57007c42940cd803e0332023c01f008d1e3e00f95ba8f17007c70e4787803e229a3c2c01f287d1dae00f952a8e8b007ca654741803e26aa39fc01f283d0b9600f82e48e7b007c4c9473b803e2d2239bc01f17851cbe00f8a668e5b007c63c4727803e2e72392c01f14651c3e00f8bcc8e1b007c6124707803e305237dc01f18751bd600f8c6a8ddf007c64046e7803e270a371c01f18611b8600f8bba8daf007c65246d1803e31ba366c01f13bd1b0e00f8ac88d7b007c55746bb803e2a9234ec01f188d1a6600f8b528d23007c5f6467d803e2682327c01f17fd191e00f8bd68c77007c604461d803e269a30cc01f138d185600f89688c17007c4e445a7803e2d7a2d1c01f1719164600f8a868ae3007c5c0456b803e2de22acc01f16d1151e00f8b8a8a8b007c5c3453b803e262229bc01f160514d600f8af88a63007c578452b803e29da28bc01f1615144e00f8b408a1f007c501450d803e28f2271c01f1495136600f8a22894f007c52d4493803e2cda248c01f13e5122600f8b2688ff007c59f447d803e2c7a23ac01f08fd11be00f8c9c88b3007c52a4441803e324221dc01f175910c600f8a10885f007c5d943c7803e29921d4c01f19450e9600f8c388747007c4de438f803e2b921bfc01f18e50dee00f8c6086df007c5f04369803e2dc21b2c69309650d1618c8f74865b07c40f58f6e863f3f347ca81e320050c667fb81e71f4d0c5e043943285fb149486180a285e314fc45642af8daa1b5c2bb4275803e265a11ec01f2a71072600f9546835f007c5af86b1171106364788193023f047c550867f154d047e340895a814700bc42180a3031a047c29f85250aa22414384418d814600bc421852510ae028c0c6802f108614949c2418d823e028c01788430a7e14940d74143933604e633b87d5213a41e208fc0a3005e210c29f815f11ae0982051c15f005e210c051814327fa04e408f801f031a04b4abb83090511047ea348cab1732105467d83ab023d063600f93070c36387411e4143805e210c13a815a8273554c051c02f10864ff40a18139014605440c6852b28d21254893923519562504192859323c60f3c9f288c309a9063600f93fd0c36387418b9086814704e40178843031a51a491a8cab014631620c6c01f062e04e40a182db27fa057c01788430c3638747349091031a04b4a02836b01b60384769906f05ba40ec20082af188106368488e69217a100485881f30391028e3f88155250a028c239413982864ff40178843027232ac0c6827508120eaa09cc01f027108f611e8f9e84eb0c240cac12102a9050e017884302b6065413a811f8a56125491a894111b6050c0ab811f015109d618b93fd0631065618b93fd005e210c13a819508760a220cac02f1086057c2538275062e4ff413082fd0746336c7bf82f103290c6613a8288862f4ff438542fd803e09d430d8e1d1ef608f61418193047907f600f81fc85e3064c14142dd88a64bc2157c01f16e22f846398213183d0a9643382a520ae0ffc81342a58806553a144c01f0c361ef211ec01f16d208f45eb4283803e1f9a13cc01f165d09d600f82af17ae0bcc58a4271803e31920afcce502bd099e1338b3b0d022c02133c67f0d0a2c120afc15f27fa095c118c01f0df5086e4508d46835f1544445870882bf))) (q (q (ReplayFast.packedGroup 6 0x8e406c90e28143011c12880a10e461f32050c04704a202846ab84e5039204a428d815384ae11ba050c6b902f6012c12881d9060a067c3e58278808f21bc00880ad062a057c01793fb060a094442180a1259e11cc2ef802302a6014c12b91f3091a011c3a081ed1ded17ce1ae94e68ad70d5c5ae455981963eb2286c38b03021ed427a928e886306e42b841838a4a45b40b9948f00a6060a1a6c7050ac50d0e2f98bf8850f1c940e684308433186406641db84320e8c0d2846f0d3a026c12b81da84df09bc323834709b109be1a1834d0a19076e23781a50d3a026c0ed815f0b7d026e13c93fd03b602d42b5826f050e026c33a855884df1c041ae8255009656d413794cd1aae01845f7817b1d2a3a240e686bb833a1c3a137c47f0f0e110c35d86cd0e4a09bc26c46bb83fe06241a886bd0d7607e610a932b0ec1076e9fe81f90e02095c12a93db060a02d42b583850096139439781890d7a07341758e8d03b6545a397c6cd0e4a02f40e682eb1cde4f64746469d88de0694341d48303f119d60cd89fe8b7f0084271c19b08b107b60f6803a850f1a740cd84e283f300840cd93fd08b103c63978189071d01a61a6826505d619d414381f903ee1a0c2df806901e11dce85d885c8433086430c409181220d0230cc1a1004115ae53086190ad516062a18580843306940c782188ed7164400889fe8ec71aec00884d88433065c10c93fd0d9918fe467879c849b0cd4126412387124d8c0c081230c7d1bce601947289870c043e044afa73e12bc2618e448ddf29ac07d89ca8daf2784531938d18591b3e3428a5e8d23157caf6468b8cd6484210dca791672086c5a145f38d021a1465344a7855e208213ac27505ea0bcc29d42758a6e0bec33e40e381c609d457a8b2a84eb17bc2f68aec81c731ec57985f31685026e051827501c6028c010819b085a084405a809b0d0a1a4425340e3814600840cd849106961a2c3b287630ee61e34071468b814600840cd849103720d2c04d94ed0d1610c2348c0a3092206e410884db1d091a2e051802105de16ccae6885c8c9f1a740c986c28c3b4fec05146198136025c2714613a4ae15422e0c06f0b8118261b7868106fd1706036853a8b4703d432745878e5e065c30545478e4a065c30e454583d2065c29d42898e160a22296c6330345143e3108af689df2ddc4df44c387ee3952257c403182511e67fa9007080638d21d2c3a518f50646a1489d9032228e2235c4ed25910a861508269061911861fc946e885f439438443c79f5e079c18f43b7864652121b3c52306cd0ed61da83b6858b0b1443c846b0fc90ea628a8612874b18845d542c590f20b141ff83f11c8d0b1671e83f920310b0e180916e856b1edc1e6862f05850a6e2779280851b23848fe42438ab6538a0eac1d526fd082617a8208847f10341f4423d82f6404a11bc55523be153a106c5c12215082629c86a90985077e1fc83ff1fd648847ef41d58f7e0e820dad4990412077a094c6bd03121c92025c42f00960954118404b885e08dc13c824300960954094816f03fa0e6c17992b30469012e121825503fa0e6c0b7812904a20a341d1825503fa1b4c1cd816f025209441c192b327fa012c15a81b50536502412287a103de01dc023823d075106d6094816f04aa07f41cd92b304a2175c0da807702b204642218e0f01b63a0a0dac25503fa175c1c1816f07361b4c15a812904a2075423c820b03fa1b4c959838302ce0d04952882d0f42023c11f852d058a083430481b505aa04841d242c59146495211fc741091a110c7c341d5848a352ca0a823f03aa161ca688022856b05944a482c512f9012e12a81fd025205bc1cd92b327fa094415a922704aa07f42eb8251016a14b4369839b02de0e0c1e384af015e059c105842700961dfc20a84611a96451a025c15900964a9412744af806a056a1e3c16f010e003c0ad43a59122110c94642b58536502412287a723cd0a6e2e184431eed0a3630c92b30f1e4ff42a383c7095e025ca0481191d064ad48f3424384aa05bc0948251051a151c1d2861905d61aac1bc829b002216ccac383c70d721be404b8f7d10323a843bd871d2b6e1b3c0f382b51f620414122824285374ff4257428d8746170c094825104aa05bc0fe828d0da60e6c1c187d1002216cc44886b902f640149528f7d0b8615c422c819f2b0e06e404b83791a721b2c11a8ea1103219dc3bd829b2a2a115458c448989b2062435d447f8b22062428744438506062428781b909b10ea62478fee851b0bac0cf4237832e07d410cc01108b107d60c7803a83d31244008852a838703b41a0416f84aa12fa094c255097e0954128816f278e1a8498892bf263e07f41cd900d0252070c0f48547078e2fe404b821901f60ea4a9d95430ed507a69e3931f03864afc98881b703d217bc3c2850f0d3254ec2a2828d0d0e322c07d81f51e8907a69e3931f03864c440f485a30d321bcc294935f0a8907a69e3931f03864afc98886a10be207a431d876b0e5e54ec04b86d701f6086673c8e7503ea37820f4c2c30de61a4429486ef0d0a110a0e1c47f0a6217c42f784890586144a094c25504a205bc95f93110d424f1c0f4847f04aa07f4128816f0d424f1c1cd92bf0252070c98881e9263e086428982c3046e12220f4c68b03d1070e9e38db7257e4c4401385310e7a) (ReplayFast.packedGroup 6 0x501c2d9899084bb16fc02e857104ba1f3c0258289900203c212ec3050ae201746ab8025009608bc0d2872300c205a435c817b0f960972032c5b900ca14fc89041d9980a0762139cf59208e3bfc955907882670154a4e91a90265050688c855102824a9a11ec15b11da03320e4c1550391077e152842300510616291805c82fb13f424e8943004505ce013914125ce111c8a240f993fe065c39e40ef9e520524718407f8c3608cc1338f2880870954021807f0052120c31981db0db21ae4385817b1daa037c838404380fe00a424180430c06181c12a80f902e61504385817b0d7241c48ea80ef01c2036473589b31e2905ce021845f00fe00a424191a5008603e4227845f0c0e0e2c0b980f904aa010c22e807f0052120c319838b02fa502c5b7823c82e7060457188e5018103e6021844f08be01fc01481630a8603e42e583df03bd03e630080f90f29010e12a8173008606142a082730716060412980c084e7061403f8029090649b20c2c173008618cc186823c82e701fc014817300860f8424187df04e60dbc1bd82550c66076c36c807f00520c341b191610dba06141d3828886f70f7c2a181630a4221f4198842310e60efc22684c70e4d0dbe139804300fe00a40b983e10a8621f405482550cbe34dc8b0427382e6150c1c5936a808716cc0b9807f0052120c319822f223e1ae41398541129a076c0bd8409080e1b6483f82550e1639ac7eb90930af2010a139c173223e03bc03f8029090605f494e825306f60e2c05791e7284d05f600a8009022e21ca0b9c17d00fe00a4241838b06fe0dbc1d783a107661504290918d0f8647dc35c80bf0f4228040b98253015d05ce1c5818101d601fc014848302c64ae40b9861b065609cc571845b084a04642e585cd0aed0e861c5801104a20e821d9c633047b076c36c823c875f0dbc0be807f0052120c1c5830d0022094c1d0c0c110bd0dbe1bf817d00fe00a424180ef021a1ae40bd868306de0954385830920e2094c28680e101b2479c0a88df886ff05f403f8029090600241bdc3c1006a502a1b7c255047b0b941b7417d80fe00a4241817d024a0f0420d401f8c361e2c13a801f1e51077e03f802902fa120c4af812482fb00d409240f9855e56b2060d1c9026e02ba03fc3ef04aa05f40408363061a08f407c83ef00fe077c060913f04aa05f41868363010218cc23c837b0e161b640ed437b8a8614842a740f984aa05f4186836307de020407c823d890a198c2e08e3483bf09540be830d06c61ae40ef84850cc608f20efc25502fa0fbc040807f01820f9c1b1830d01f303e432f8e3503be3fd20bec17d0a4212148d242bf8ce2066c35740f981f20afa0bec0ef04aa16fa07cc46101f23f8203fc3ef0c660e2c2c0918d03b61b6412a82e502f61ae4385836f1e2a03540be807f1cd50dbe0bd885886c72dfc17d82f705d6268a162d2fd053101c60388028849b1084257802882331074162802881435654014405d80ba4ff48f4405d86c61b4c3e880a106020e249b194090232023402e824d018d0286050804b0db214b40ed40a18db2076c296822f0db2076c31980a104b50da61d98028862b42dc05142f3888609e2173c047257e012c117825b092227fc26c81b905ce198c1ce8f8705e6037c76d89b31d050b9e02389ff009608bc171930906060c942ff804b045e032478442e3892213640dc92bf045e4f3c1438f7084e3169c298861f0d3103e620183f91fc900a601480f9187d084e17a86a90a72154a062c3550cfe031207cc2131486065c4d780f91aae42f207cc31505ce09c460d826505c60c5485e84392bc203e40124271a17a0c54138821314860e1421c95e1093e4f6c012810517be139c5f24315862a42f21a3c6d906ba4c240ed4315868e084c521809704e207f41c293db06de0d440ae804b03fe11f40dc94ed0ec210f49958c1a84e30c543818270862b42f41098a43062a0da4382863303b614741aa8347008e306c1c28d570da22ec4062837b0cee182433f830504aa1bd43318659286a149c60b829e86d30c5460d90bd1aae00941b4837f0a8257840828d39103244341d08c6d27f21a6a1b4d0bd1aae009418a8c1b0426290c1aa851d06d215041bc937f2ade031440b909f075e2f8c9ae889f0d361c6c5ee43af860a0e1406b85d702710da61098a431aae0c5460d846f068e57443684347808e0da218ac27105cf4d2c85e4213805242f40088c3e805309c485e8541062a4d2c60d82130a460b9c01491fc85cf09c485e83152696306c1d78a4305ce0d1c1c68772805300a446b848a875f0e3413882fd062b06844d7421386e60b9c18a837f0336290c109935921861f8437a4315862a44421b6d5f90d350c5687e8213871a028c10981a11339084e1b682e7034203344d880ad0d02084c4c64239a10e41ec360908883b3298450d41cb94c2291c04b8b74839323ac066401f803e185433e80fb0dcd007e00f85a309b1067e22a824126c604da0a9c3cf2bca0f3208ec51305e618ea023c279008e1444128819f008e018408e82df00960c540e6839d04ae1ec42ac411d814208d2023c0470f99028613c8153008e0c1412880a1023a18cc3d580cb0f9a355c03081170d7205ec948805310810476050804704a21c8c08e804b04ae139439483af08de072c351837d0c421bdc40d876f0e3e)) (q (ReplayFast.packedGroup 6 0x18f42918555028229d41458a72836729ec9bb956f14e611ec012412f81660c140218067069a2fe457f85c300ce02cc18280430c6603ec5f981b3025e17a45f7840d09020c0c0a8856f095201d403b8305266614fc31e847d0c5625141c98399093a24a4497800f0de202240ec85a51d8104be31980fb00ce02cc182815100860c0c16d812f081a0dec26a8bf4825f57842aa828d0e06224430d812f0cfe41da0d9c63306de17a207dc06700ea02cc021815108f62fbc03980fb06f64af41b792ca81f7147c012889106ba05042aa4073881a1024965406781660c14021933302a2578418182db00e6175c139863d043611c401484bd00ce03ec30d8f3b20ee05ac08f8eb7263600d4a3940fb943e27445138a170cfe06ca033c043016601cc2eb8273043611c4014863d060a054425e861b2666578418182db00ce03ec342907681f728bc4ed8a5f0a7a30d2033c043016601cc2eb8273043611c4014863d060a054425e861b2bc2019c7a28189023d019e02180b300e6175c139821b08e200a416d81510606578431e8305097a03ec03384d3023e1a041428c330d56351c40c875d03f5134e02180b300e6175c139821b08e200a431e830502a212f430d839d212103ee07d8f3a897b147caec84950bb6221a238c21b02a2010c05982730c7a0c1499995e106060b6c25e820d09a614f436589e715f611c458744d3939629ac2388a7a897b19dcaec826688e3437c340931c8437054402180b3060a01cc139821b0a7e11c4059804304e613b41ce932884372fe431e853f0bae57849b784d50c360d0c351821b066e41da139c0730166010c0a895e106062fbc25e80b300862fbc03981510bae49f4af090e104e512f61068337097a2cf225fc6a920f112f6141820d066e2bf4586407381660c1402181510e0a15542428491097a15445f784f500e64a6c32087050aaa121430d84be897b02cc02187050aaa121418285230a3e186c25e84bf8f761c1411c44bd82a202cc021870509222fba257c8e1265112a60b38165001d10be217826089234ca4246c4ed11c24c84315447d8a7e15542a8840d28f90c8e19189ca88f7147ca07853f258a102423584d0830306240c0437f83360dfa23ccf2f02d63a9a23ac37f0326275a1e6ca3b0326276a1b5d3191d490b9e173833703120c8e0c989e885cf0cdc537819b1395062e106818b13e901ce01c807307990b8e826905b07e240b2039c51f00e5062e171818b05050b8e19b820d162d037629f846b0baa0a32059c0dd01660ac60c98189147102ce05980dd052f2adc0cd89d885070cdc1068a7884df417406c8f068303066c55c416f972e405a06ec2fd008502ce02182fd0086054493f854103020dac1c580b328e6037416d854104be184446b891d0a12066c52887db14b103760598151008649fc2a09473115a468c9a5818107164f3c197832304be096430888d70ac60c24929829717462c4c51c8c0f189a310c62a81cd013219fc74940b382a2010c2a081810716300c93f404380860c0418180a3016604b417740b380860c0c42e83010146008413782db2175010e02184750041010e1828047257e037405984bf008609e40b7804b279e073478d82831d0203440b582e6850700d48f39009016a3b64241928881670c14023816106b6578c22090f3005e4a8c27684eb09e2210cabd80b309a61bf4044853281bb0c14023804304f20e740b7804b03fa4f3c0e68633068e0374af180111ba64a8c141861b0f16481405e8ee681bb0e740fe8633068e076c021804b060a011c06e89ff0d3244d415840dd873a012c0b78305008e0544171809705e6355c5e88bef02f63b52021c4750e0e011c18286bb257e12fc182870f008e169c0a882db0c66076c34080dd0e1a4a8c3928129012e355c0218bd117de05ec744447589c6110e1c6861d088600bc86192b910ba13b42758169259e18fa238d32109a50fbe1f785c887770fbc1dd43dd87de0f721edc3ef07b511861f78474805317140144401880200a2037c06f0051117e2388028889f11ec01443ff87fe00a21fec3fd00510fee1fd802887f30fe401443f787ee00a21fac3f500510fce1f9802887e30fc401443d987b200a21ebc3d70051100e2018028866f171c01440ff866e03fa1bdc37b208d0dce18092b2862b189418a41d586e607521b2c52906c9110e1c680a2810708bc041443d89921e42211c32b0a6910862c487b8830b0614ac9421786a6085a20ec2af10790ece93e95d303bd0ebe2359526874f224442e93dd00490e8651f818915790dfe55a8189146d0dee7ac84bd20f10dbe20b85d68623178c28342e594e202f457b42a58a7e184a036c06d0051027604e84a90cfe145418887b326e9097638293ee834f1ac4313410b82d243f405a83050e0a0d5c12a94cd0216069c39d82a50cb62d1c6dd9313176d069e3e28a611689042e0b48705021636ec32d82a4821705a41ab83050e0a5334984825521fa0acc12e81a7017a1a7c0858ac2854b15540b4425d8e0a0d5c18294cd04aa03220d3c0b51ce6166457781cd016a39b477282eb15dd05a602e825d27f6130c15281a7060a012c117946102d20acc13c81ed29ad05a60b486fa853b0d4c14e82990cee06dc36f91f10429069e12e82a500ba00840c980a70c9e164417281a6854b0174017802527f6) (ReplayFast.packedGroup 6 0x12c04d8277003e030408c8061035a07fc100820301e205dc6ab80f90ed606bc2d38271039a1de43be87710ebe01a2078c04b00c207fc12b847f0096095c03081ff0b2202f412a8083013609dc08c811d0182520c6e9861b0f16042a030c25504ae020c04d82770232007c03080f9023a0c0c06080c903da261a030c08300c24a8c078411da3824afc0e086630906300c03781ed1bf503c612b80832906012c078809b0182047408c847f0d020d3c09483750641047613b87870a5e0d6c6e9866d0c361e2c6a140618232030404d827704ae09540088061023a057414386671a5e036c3508cd6823b007c6ab811901e2026c1a7804b04ae04742d381af06ea061a08ec01102320304078809b069e012c12a811d050e1c941ba826505be4cacad3875b0ec21db40fb94ed019e111208ec04b06fa020c04d80f1069e012c0608097042a1d8499587690e4208ec371851d02da1d943ae81190e321e0413e82170bce15d4037833703f50466060801f01e2026c1a7804b0106095c29881ff023205dc07c81e90a2e057404b81f88217032476f40c18182042c08cc08325461392085c04b04ae030429881ff003e03c404d834f010605dc07c81e9033a057428e809726561cd4402816d050a571207cc3850022095c12a81188183095c218809a803f020c951809b04ee020ca41825704aa03041ce83950cb2007c1d1827501f2020447640f9921e5154a948427286a542c1da80ae818303c404d834f04ee020ca41825704aa155c0bb83850a8a03e40dc80c10906196c040806f1c2e4bf435081c11262543a060c04b01f207fc1be855702ee15148e08f8701be047410a85470ec204b439c937f0049026e04d835704ae04bc060826905fe4bea060c12f0216095c12a817b00220e14adb94b1295e03020bdc09b021603c412b81510746155c9ac818f0b222b3c35e835305d24c8a0a8c52b031e14ea097c09b0216012c041825521de155c0bb854502a21d142a38061039a05ec33184830cc204ba0bdc17b073a3efc06f8e9682f73e9406f8e8c82a30d5c12b826913320bfc3318659058a119204dc10b0cfa063c04d410b8216020c95c8234821708d408583850f9904760ff80df01b208549f0886c82170c141ab80f104ae012c041948304aa4f6c3318659023a07fc08581b70f9a0c141ab80431aae1ef4012817b06fa14e437c829f0532205c33b8263213e1c4427086de8217042c04a80df08ca4bf47c3411d860a14c423f8d570f7a01840bd86b90f96169a085c04303fe08543b3810b0a3a1162085c80d03fe010c36f829d0cee098c14f837d25fa1e0c232894d0f0e507485340f181064a8c12a82570106520c085863303b60e0407881198ea250243e39435180613ac8f3866328ad042e30585870022063c1c7409b832e1d8a041c09b0216012c041825705c2042c0d2409b8216026c3198701068e47ac066410b8e0a15540418257013602d4530810b023a57842a090dd070a058c12a86612806300c04681f502a237bc08c8de30366079c15e8de482334bf40e08119052a379a0fac10b013627b40cb80cd08721c141c293db0c22186c86e825518061c146ab84870cc251b45f78238823b437412a88cb090e1bca085c09b041e09cc38282570106026c53080b502a2042c6f941199bd2046433084871bde07ac1f981f51bc904666f48ded086637c432a8def023207ac96c8de48217095c08e8273257e09e412b810a84f3095c38293050aba156c983944b04aa02042438630823b047412b80830136298405a82730e0a3a2a139c04b04ae020c04d811d0f0e29842ab847f02d207fc244834b29da1d84995812907020c0c2f98288841f27b40c48a70823b047412b80830136298412a80c905ca09e412b80b50e0a39ca0fad2d91bd5047608e870503ea19842aa41f58106047438285630136095c53080b5066e3b1a0d9cde703e237ba0a8c7050ac601ba08ec09b0f92033412b816905e6026e00882550136012c3828141132a063c548409b86b6020c12b8633266605440668dd302d2026c29884930a6e21fc0ed85130e024c2204dc35b04ae4ccc0a880cd02d240346e9808301360c0c9fe878b0c3615c4400863b023a3d2204dc25702d2020c31981db01361e2ca77857082a34ccc00881f4828314940a84083810603340a0819714890506008818f1585020e3968b2303661c14041825702824d2c3088439070a4f6c5228b73184231d463e8be702ba0d441ba86870641050656181b30e0a020c0c48a44810714940418140836709545d54151805e05069948842825f0cdc7e740b38ada083a021c35506a627fa016c0430166019c0a881b3005903ee26a840d051900b602180b300ce03ec0978bef005a0e7404cc555264a104c27a929a805b0d34182933302a2578418182db02821c0c0168dbb119a4bfc63d825111061b5c8c080990312191457041418c360e742aa8417047103ee02180b300ce0d340a085c301f60c140a895e104e62fbc2f48481081a105c1bd8025005a36ec575940d226609440648569109e3c32139c0430166019c0a881b3873a11f20a0c12f00ce010c059933302a2578418182db0282272c4f383770a7a192435586f913e2205c31e82f1213e27dcac189ea828304bc033807502a2010c05995e106060b6c0c48a6d04ca0de40d9870306ba)))) (q (q (q (ReplayFast.packedGroup 6 0xe3e468801e86ff233400f437d911e007a1bdc5f5003d006600c801e81af035c00f4379abb2007a1bbd5e1003d0dd6af3801e86df437400f436d893e007a1a9d0fd003d0d468fe801e869b4f8c00f434b9b76007a1a3d3c1003d0d0e9b0801e867f47b400f433da696007a19cd27f003d0cce8b6801e865b47fc00f432192fe007a18dd1f5003d0c468d2801e85e71a6c00f42efa23a007a174c53f003d0b8e28f801e85c31bfc00f42df8a82007a16ec705003d0b26381801e858b121400f42c38902007a160c555003d0af62a8801e856b153c00f42b18a9a007a155c54b003d0a862a4801e853b149400f42998a46007a14bc521003d08fe2bf801e830b007c1af81850c0a247a0a4c1491cad034e06981e9003e1b4c27c84f10aa20cfc28184ff04ea06e438440d3803e13e419f850309fe13c42a88275047e0a2c20b80d302b50a2e00f828b0da613e42788551067e140c27f827503721c241ce815b082636d419986d3067235c4af486a5052e0b3c09084230d150a5e36994d52a0d0a2e00f84f9067e140c27f84f10aa209d40dc840d0ae605641f695e91b6909ce191819b162508fe11f8423003e13e419f850309fe13c42a88275037215ca11fc01f0a060cfc27f84f909e2154426e80cd047e347c0a48cc6847f007c281833f09fe13e4278855109ba033413a81b90daa1b4c20b84131b6a535411f8273055635c400f84f909e249642a84273803e13e419f850309fe13c42a884dd004e0cf4a4b822c847f1b4c30b8db90463065c08441a399ca007a050c41f014102e685583ba815b2c9448c8cca808f1fcc00f403b925e466200fc0ad003e00ec1d18047034500ee0c7803b034600448f540898c3614fc1ce839500c209d401082dd12520224239802302b256fc02c877f017107a6484933303d1086602f913a83fb063c53841e980c208c20f3c18f077106562c78978831712743154169a38a3a720a8c15119b60c0c3844151804204840fe825f060611f40ac411d82a20cb418f404b86fe11d2010c0210096044e0168cda817302e4089826700520d0a05cd0772636047a025c11d017205a405c8485023a04840ac8303009610ba0b4c6630915047609081550242124402380ac822740b482683f320ed02e609080b90226056418181e923fa02b2089c11302d2011e023811c82d302b4089c12101b902e60908195005a24ea025c02100964f8c10c80b88097008429f816900960db405cd4870c35012e010853f02d2048429186ff0dca1ba42a7848b009606540899487017250341f4862a822700e415a40b9833a51ea025c02102d21bfc29f85230a9e122c17e934b03a204840898495110e0a2c9b786890d1e02e435988ef264248242bb85cf001210940e391451966062c66480d51a0d00860f381210042007c025803b08de123c117844f01921ec4065827282d308fc0b481fc847f4f0414b8301047e186a14bd16f02421242145c53f060204849b7893b058508fe2919328843347fc29f812106064a1c90381590b6a08fa0f6ca6116e6025c522415fa1fa057a0f3c0ad02d2004422c8197025a076c02381e682d3007c056c5bf015a008601082ef014625da010c02105dd05461e38f7a814f35bc0f6405d81220c42010c0ad00ba4d6495c8151098605a402390b1014e00840c9873f07522b3a0a8d2b926b201740568151019a063c3618acf071e14644bb806108de17b417d843a823b01840f340ad815a0474008862904c1047610c80ad002204740d083a28433004401040ad802202b467282190022110c01042898a7e125494d84130d350a1e522819b18850a16819843520c10a0e227845f18f5069e0848189034d09f680f8e4b07ea40fa13cc4c5269106060c083cc84eb152c3f442739df205e47ab41ff8ab607fc009913884e30a84187426384c6395a132c06311d5098e1fc904884bb155432f91ec84af4c2c05042558dca12ca11dc6cf144d08d6839904907f6395a10bc53f09720b2431542159cae084e814840120e50246048850684130ffc81442038cbe0932100c2e3248a050a0ffc55d078a10aa084c10913fe17c436d41fb81ea03dc4e840f394be03cc0fccc0101ea289a0fbcf3d02963fe20fac369206107b6394924503b907a627584ed0582133a09fc209027e084a0edc06107464ccc0ed95e10d4d079e94f804a83b70e8c4dd86bf03ce263c0ed88050e720944a52899483b710e44e083592666258c28e854121ba03348849341133e26e45a5825103a2076c601812283cf10e44e0933312c626fc867933312c6025c4df84391382201440687390ece1fdc18d937e83b704d48e483850a82500a0e6c5211a9d070606680ad12a906e60308487090606e401081a1088603320dcc4870042121c27141b789564e220d9cbc920b906be13f8f36835b0b342db41a59dde3bcc1f98efe833b00b401a946c830f186c0a1417ba292541c8eb416d9d6e057675283f31d5104be06491d6825317640a14125a6ae050a017c02f108503e61418337041a06244fa40f18742064c07c408b811603c208ec0a3257205a208cc2b1052d02be1058205015d042e83c83f3205d03e60cd89e081e3112421540c188a2132a043c087233e0494063409b8a7e451202dc0c9018e016caf04083872245ca034d2fd253208ac3ba40618106097400fc08304ae) (ReplayFast.packedGroup 6 0xf542eb90e1033a069407c80d11d6d007e00f801300420ba41e6804907aa1354a83847d093653642ec80dd091625142eb8d570302031c02b86e1201251ea02bc251019203e40d280d10d5a0b948e282eb2586309c33f831e803f015c00982e9079a01241ea847d0a0213f406e818b090a355c1a9831506b6110400f40c79fee0fcc7ed40a9822a01540d883330152122a02bc0570581004e03382fd002604642d994072b7e031a0c6c2e908e61324246418180720f443178421004201241ea85d90756050a0bcc32d068e12542458447085504260c481088187012c0fa818080af10d414b848a80930ba401680c307d2015c02481b1032a0a6c23881790b7a0634100801300fa0ff4a19803701123fb40ab8f331f0e133423c4201840216f420c802d0645080617482b505320a6c0ca8471088606c41f4802d04020b9c03080770b7a0ba406f81190ea247eca039507010e4762173c1b107de0a1e52b818915a908062e18477164506f623b8286831b015c02480c3031a407c03b80d901be3a940438eee831b05e402b8049088606c43d480f981f20b9a0bcc0c302f2409c02b804908860ba40c692390402133a0c6d23905d2015c02482b50532110c06183e9005a133c2688fd91f020b344408fb520360a7c0f1826682f30ba402b8049056a0a64061844307d200b40bc81bd081e133c3cd84d111020484100829f294601840c6904c8403162c2488061246506f601681bd00c2522410042a980c208020dec1bd083201dc17482b5053213cc27882c107d200b4a44815708e6133415481430b2a4b5489b9305215a43221ddc59502850aa614d80c9050b096c1128942837b00b466d8195037a106403b829b08e200b415484cd07de0a6c23882e9056a0a64221821707763fdc7c48fc103c60a121f7c2e91aae08da1ddd0611fde24d47de8f55054e2c3458385ed161d0a165918433050a3d7c0438f0b14da0a9c7e442a98886085c0ca802d20ae3fdc7c48fc120f241cc0f182a90ac106f620c802d037a0c8e8a684cd02ad06f6030829b032a11c40d881bc850715dc31185e4837b00b4a44804b086641ca0bcc05700920a6c061819508e2110c0d8802d0042004c03e87a9042e50cc01b815702f2133491c9073037a0a0c2198061009506f67c38fef1f7a55cc26941af837a06ba0bcc44305d2133c91e904680af030c01680552b7e016403a8057280e00840bc849d208d05e62de81a51fc63d447dd84bd02f207ac5364049805a012403b803529120c8c74d80d121c23baa191c02d0092055ca448035066601dc010803701860fa417483230972133491c83ef081a0eec23c84cb22a2134e0f189e7055241e2265c16b1d6d11e623c816b094b1b1475e447983e227bc1b489eb084e08344fa43bb866611e40f88fb706d60eec8174479866640d423c8fb9055228b2206c4a503e23d0478f82a9081912967a38f210552078c206ca6d0312279a1f7c3331d0a3c748a8816b1f123e340f583bb8552279a191c77f005a522401a833300ee00dc061904702ba06ee7988f8502d607c419180f980c203e2024c07d081a105c26190470186405c01680c31fc6048408d807d07d23cc40248fbb0b3e07ac1dd81bb1f0a1b14363904f20a241342ca921725aa446c1a9834b04e50eee018857b0e9e1d243cc87e307760fbc25286c5209a413c8289217100e412431a904a809300b47f182cd0091130e0168156897b13a47a840c385d2030c196893f2589030e257802d1fc60ba42578421208e00e4016946d078e030c363904c895f00e402c8d62893f1c543a981d2893b13542d482e91289004e005801300f9124e8138fdb0d8e40b2248c2e9046e123e32f82c0891b0a5c0b390e68913310c23b8c52890f04745778eba87d3125423d437183961a140ec4201836204620cac1950b1a08041b8802d06a20a5c14c832d07d2441426b43e9a8960dc20cac371005a055c1a88297065a065414c82c1091a121c20c808884030dc4016815706a20a5c196819505820a6430d848d04020184497848907d20222246c651007508061a88299065a186c1b8802d2912055c14b81950402122620c8487899a050a100c2990c360634100437182b60b0432c82c1073a0dc2205c2c1086a102c4a543eb8c5e050a092c5b502490b5e16b812507d50fde83a83f320950226044901f202e0fdc8134089811240fc1f9905681130fc41fe9046803f022400f418b8316007a1b3c367003d057e0af801e84eb09d400f42898512007a12ec25d003d085e10b801e80e701cc00f40998132007a242c48d003d05060a0801e8907124400f4481a50e007a07dc0fb003d11fe257801e80d301a400f447d8c56007a23dd29b003d026e04d801e839b073400f405b80b6007a032c065003d0ebe1d7801e85e30bc400f41338266007a06ec0dd003d11d63ba801e88e34a6400f446f970a007a235c67b003d116645f801e854b0a9400f415382a6007a0d8c1b1003d060e0c1801e887310e400f428d851a007a227c63d003d1116460801e888711ac00f429b8536007a21dd325003d08de11b801e886b4ca400f44318ac6007a086c10d003d0bf617e801e885f212400f442b89ba007a213c905003d107e462801e879b22ac00f437186e2007a1e3c8ad003d0ed6514801e8753184400f43a391c6007a1d0c847003d)) (q (ReplayFast.packedGroup 6 0x46208dc03d0582110c17080fb0236055c23d805502c249ec16b41618582197c044411b81f2077c0ac806321a503ee0ad803928d9012e01e802f009603ec04481f506220b0416e81188187253415a4057891e0932025c03d005e012cadb83e6809700f40178195052e0c446b782c105ba574c93e82251c2209ca01ec2e9084e030c02b804b02c20a740d8831502be10bc01e915f0359012e02b80c302d20f2c260915b0042176411c814305ba012c49183088097015c01080c302d20f2c2ec80c300ae05a4260915b04720b7497886ed02aa046c146804b08be2984755428d8cc608e20b4c3470cc60cb2061c28d02d2015c06186630369030e0b4866300ae05a416283e90282120c08d806101850a36330816980ae0aa40b480f925c6015c010923d051905a602b82a9247205a2154c1df055a022202bc2a902b606e422182c100ee01241ea847d0242197c02b42ad87aa0122154c2f103720cb401682cd051a0aa419e82ad0bb2077c47d83d2855306e415442cd8372046c15442ad8372018424842998cb20e8a144c06110ba1aa412681df005e0a24145cebd01be036c728428991a602c419888f922410a1e030802f02310a1616f8118846f197c15841bd85920b02062c0c5046e06f423b819704f2004452b4237837a0a140668477031e2b520dec1bd050a1cdc56141bd837a12240088a45032e031606280cc837b0e340de82fd034203320decc7b071a06f2062c46d050a0b7c11b846d050a0c4414c850905be0bcc19e81b106ee355c0828025018a11dc6508a5709ce324a062ca4518fa31d40628c20850b11b40d88285148a0624561428588ee0a1a0d8c1b1005d09f624b866908dd09e60d08c5284eb2e6c4d441f9834231320d7c1af1e4500f601e8332828b032c0a240f383f209dc07b80f284c733146d984011b01084e171895283cf084c128930105821dfc1ac81e710e908d647a8ace842b0c140ad41e780c207a41dc81e70312295c5168a0f0a3627b20f3d30903ce03320a2c1e70289084e12880c88413464c855803283ff0984417825e83e709141be4153852e0ac2067c0ef02963812022c153019e01141fc9058808b011406782632085054e02280cf04c6393a067c04525be08d2022c0450762042410a4045808a41cc0678153008a07cc6db95d3227e0024a46809b088e0cb2067c0452066054c13a8209019d054e02281f3019e36dc0a9903303fe0826104902283ff122c32e903882a71e2417481530016002489c87930ab60f2c255837883e737146c38589104d033e0228e3f24423982022c0451cad013e14b844704f10116109840320b201143c4885108a63c040678eb8808b100c82c8db91b6e0ba40b98f8b03e6011417184950a0e111c0ff83cf001600243c9404591be48247e182e9097636e46db8297088e141c26284c720fe3d6c156804f0eaa1ccc0228f3c842716f410941a3806a468c0d192048217042c8274275858a175a12ac2f905da303a100c30f0c1a0c320fac2e3052e4bc20d6c2e905c612540d641b59cbe41ec2009030822b412c08a902a835b09d415e419581620f9a0c0c6590bae06540c081ad0102077a0d6c6590915065632c8181091602240ca83b2830323fc0d68181073a122c0da41d39cba41e41fd904e836b23fc0c0939705c60cfc22182548303195c3288180835b23fc11e418d897e03c610680f0818f031c7f1418b8d52042c8294181849a077c094939682d3022407c82e905e6123c009412f852e1194231865109ee0ac207cc27d01f238ec1f88e4482530cb43c483b2822b0fd472c411383120ee2084c5d701f7197c33082c081f309f41fc83ff202d037602483d505d20a5c1e38013092a250424083a103a20632054c113010e02a417483c7005a094404381e9016a0e0c030801f1aae0f3402483d5054a4f6c75f82cd257e0372054c1090152018400f807708e6082c016825103d20ba41448383045e355c1e683c7095201d402484bb0736034c1a080f9035a06d49ab909c81f303e49829137025103e62ce80b501f6541c07c80dd1d3503ee0a1829f0fdd021e084841307d2044c054802d04a20e0c030801f1aae0ba41e683c700ee01d402483d501f6062c4a28c1d2a0e1764401930503d2021c24380dd0d8e3a6a084c061003e01dc02483d505d2110c268812100ad02a6030804907aa104c1f484c3024202a403382a481bb185c4e68aef021222e2054c41307d2018409082cd00ce0ba41e3802d04a207a405a841307d201841e68383003e4f6c30d92bf1d7e0dc42434067802601dc239804907aa007c02b8d5705d20f340168067099e126c05490d10d2e050a054c3d505d2133c24d923103d211b41e683c7097602a41178251041602d404980b502861a5c975859501ba16847fb80f9a2a201441ee87a30eb2462417581d281bb40047618f931f96078c57740a98192078405482e511061ab40a18c85050a22e42f683a5200221941758aaa815303248a4406780920f540098077003e015c15584731aae0ba41e6802d095201d42649507035a019c097820b2206022e1c182ab049e44ec1cd80d30a0d019e264807708e6007c01684a905d20a2c068850702d210a4045405785d20ad4221841906421764267401f80920f5417484170886134426781212945004e02481810026355c033801f0152) (ReplayFast.packedGroup 6 0x1a2c8e14067834e3ae2021c0970396010c3d2810502ad012e025806702b60e740da801302b600f4033839d0582122c5f78303060a012c22892c7069602c433581552b7212b40e980170a1502c60ad839d00262fbc0258238811b0a5c973802b112d019e69382150096004c033833d08720db430d86b90471019e03380130d7211ac025808d049a0b0c06980a1002600bc01e815b02aa0e5c1c8896d04725704058834b0d1255941a085e10dd502c611c866b095a2354107408d9a4e0b041bf840502b602340c840a98ada565a046c391072e0c0c18282c101a611ac009804b00c60fb489085672aca0d04043836f027603ac23d940d0471021e046824100b5012e02580678606056a025c01f0096349c1bf404b807a007c009802f1a4e0b04208804b00ce079c0a3834b0152040c04340a9834e192a043c013230e5542033c013005e012c01e843906ee0dbc1c2811700764f6c0338251021a4c44020406784b6300c1ac957122c5012e05a80b104a2079c8df836e803f00f42eb4013807a004c2eb8013007a0bc40898d57003e0c140339571073a0e5c1c8846b0816012c0f380870fde040412d40678026007c182800b00ce4c441ce808785e20504160840b016a104414040678026007c1788d57073a079a00fc03d0026007c0ad4021816a185c0718aef1d71004e0f4814d089e00f4009802102a204840434013829a113c009804907aa0ba4171802b092a24e49334013829a00b402483d5007a03742278d5700260c5c05a822504a207840bd86ad110608d4172867f016e170c08e80672a0e1352009c14d002601dc03a802d00920f542278d5701520944064817d047e541c8eb80d123b102a60a6803d0152096a009c14d007a004a0a6c15b060a113c6ab839d03d20d1c0a6811f823e06240e4414d9aae056c0f4830503724b1c181839d086a13b410b844f068e186c4958f43029a1bbc56741b9837205520e4c23b0d022f6a0dcc15b01420c1422784cd07d2186c1ce8238835b0a5c0a9c39d086905360c489ec822713c406983508133044c039ca570c42283a025c2c1054a4bdc23f402b86a609dc01e84a302a603d40c8814d06ae0c140ad8423103a026403a84a900e64b1445984170542084c1f481b903020844128821f0f2e0acc35c843f06de0e148d1834105261aa4065908300961ffc0d68f2b1d423f740158f74835b06b40f58b3080973d1c76290351f2e00ae015804a835b170c2874181860a0d5c01e88b5087e043412d407382a60534182881d02b60d5c07a819105c60c441a88073116a524421f407382a60534182815b00ea110c23d92bd05c612cc34a81ad06a20c4403984a9013203d40c8803d04a2087c06582b30d7210fc2dd839501d210720a6c03d04c2054c07a82e3032206040a686b904da0d4c01e811906da0c4438495450d2617ec25a83c3080a104408680cb279216ea0c8c4c303910606171803d086a2294384414d82a600f40a683010e1202640ad415382a606040c881f9805a03ea0a9c18102a655141b28451088506460ad8305032200f4384419186a60db40c883050231064607d818188f6110c0c0877f07d2060493e847b09ea00b40dc803d28da00dc0c8856b0d72062e08586c90a1600a40c54191896a1a4c01e82e308f613d438482bc83030b8c23d84f5057a110c1f48155108a095a0a9c03d091600f417183430302551419f8443060a4f5423d803902b503d616183ae813b03d404e806104a902760c882df013a01b401e81530199064601e819101ea1a9a0c8c0f5027f065c0c789d881eb03d401e81e9013a01b420f8b9281eb01840d0806d013a107c8dc409d84060b740c8821b027e07e441d809d17a603d41a98a3883f3080c0c882dd043604fc13781f926b206845e9413f8d020d3c09f426f85ba080c0c8821b04ab0684125c1971471086e01e89a9107626e45cd93592b9a267a0c8c06d007a064406689bb03330a5c1a8419184060b74036803d04360644125819906920be4529832d025a29449918a2c8497313c51c832d025a0d546268c0f04aa4c8a10dc2dd00da0a741a8885c84070b8416e803d1382068462a41b990ba0f34012406d837200f416280cd00da06e401e80810cc6397a04bc20314c2025c527420394c22dea069c32b01a507d6354810a80bf12e402f882c832b0d9c4a790e48327032c125837c82373af42d68ea881731e54141404b8b0602e4019403d80c200f40258ab70312012c03082fd1471012e025811b032600f4030819505fa2c6c85d82f704e500f6025833d040600f435c81b9086207d406f865f229907d60ca804b007a018435481b905be109c218820303ea086c19e86b91d42197c2528ec484370cf435c82fd062e1aa413741f5809600f419e86b903720b7c2138431032a018432f81f48407012c218803d067a1ae40dc82df05e6109c016865f051107d617e86a910961ebc14541ad85c64eaa08dc2e10861012e0258661032a00f4025811b26920b143c4927d0d5241e481784011cb9065601e8194823700f40ca811b007a0a1a08dc33d007a1ae4354811b00960b1408583a90dd90656030885c8237065401e802f00c2046c589419580de04a619b8e548237066c4f6404b823618cc160804b0436080a025c03d2ba649f401e82c10096077c14c812911a505a614b81618622))) (q (q (ReplayFast.packedGroup 6 0x54c1f3405f802e00fc02780a700be0ba47b5829703be023c0368261044e0894111947b036a05d405784cd00c644e425888ed02b6156c0e087090286254416540af82b210dc4aa405fa4123dac013829707ce4d2493783e5261621741d980090ab60b5404792c3038a071c02f887700da05c40c640a7809e3dac01f8017014e0f9c1f280090ab60ecc0e381c500da089c11281850e1206d2053c04f1ed6029c17e85f90025029e027830f051e0c347b58027007e005c13181df011e01b41c3925c8137027412f404f807e013c1ea809b0092020204dc03f015d023e0ef806d04bd013e93e80ae807f4b7cae982e9052e08dc2eb4017a44212bc904803f0b6249bc930808f0012013c04d8cb3014e0f4486892090c9a005a053c2e9078a23a424a82af08b5026e2cb92e7258623a2027d261001249bc17484af2412013c1ba817319724ba41bc404f88a635e4036926100c649bc17484af24120a5c65981ef009e026c04b930306be25bc184403f895e482401f8e108137098404bc39d057900fe04b8447004e0dd42cb803f258e07145ab85770b6a029c174809b1242043a053c45100da12bc14b885126160e9c05b800f06de029c0ed80711caa38240148106816f2144229868d00da482412f81ff071600ac4aa4097812e02dc2cb80bba5860e8a05bc4af015f48247084097895e482422b8e10811f163c2ee408d832e072203ac41b01f1005614b82af224215dc00a8425294d01a600781b10231014e007804b85fa004a021c60f0e11008616f843680270464007c0130096003c1608891072a06f4017802d007a008416f836f03260c4406b82f3052e068c06286a920d23ce4759816b00e6094402140218026003c0de802f007a0084128805301760364068807500d2003c160839b037a012c0168013007a45348e18097235603fc908802b048501a601e85d7254a01a203ac617016a069c7574069809601dc20a800f0536004c01783c708ea25346a580ae80a70084128800f05820e6c1ca81bd0536012c016803d00ea031414b82b509f213ec03480530bae1054a8e894c80a745240a18053010e43848cf834105de45ac1df920280d3003c01e804b00ea031414d802104a201a406f82c1073606f4009802d0d721a441b9923323ca475ca9191d880eb0084128800f037a004c025802d007a01d435c8691260a48cc2b5809680eb00f4009804b005a003c0de802104a20b0477a8053233e01d48c389c521c2224414d81b303024afc7c3914d2ad610540d784750b4a0eb203ad27b22464532010c013001e0b04448802f007a026403a802081170a5c15a407581b2220c17290e321fe137a010c03d002600bc04c80c901963c0a007c013009600bc016803d001e0b241a6834b06ba10e4010944b073e0e0c9f489330132022c03a877714a5022e5488189141d01d603a8a9f14e209ec5554075817a06243a18a2c801f004c017808d0586003c03a835903da02d475f4075801e012c01694cd007a4fa412893090026009401780cb0d7201d2010c3252991003e04682c3009612a4069802d072a0e6c15082ab0116023c02e8021001e03a40ab402180360a84069804b011a12a41ca839b05860aac045808f00ba0cd4010836f082e004c0168157087e22141638186811f012c254802d002600f4047800f094202dc8bf408f81d6055a045c39b072a012c04684a901a600f404784990116003c1a080b7840e082c12d408f80960234209847a81170cd40158021009602341618013004a00bc27e849901da003c04980b504a200f4065836f0026012c017802d02ae0b1c03ac0990d52420a010c2ab05420e6c1ca804b011a105c1618077095201d40698013005e00b401e80870682023c0649431230e0944122808b0c2e19cc250802b09b6069c45c8020811f004c19e83770222208c047850701da19cc01584a0811b012c009802501a600f40848103052e49f4046855f016e058c16f833d06ee0dbc1c281cd0226021c1cd834101ca00ac1898447031502de01e8109011a004c025927d005e438408b8121002604242c98691016d045e009804b24fa0424017802d04a2402407d8100811b004c025810924fa00bc016808d022e0cf4870811b04a2075c8048101258a4e9c86685af1059046e01e812100720f44015866b23ae032c08d41218196069408dc0991106083483a411780260424012811b0d72045a057c383015e093a08dc1f9009502de025802d02850236009804b021249f4012808d016e045c01c87f5241a046a08ec29705be0dbc1c281cd0a0e021c1cd81c2822f012c009927d03e902de081804b02264384009927d021200bc016803d23561ae435a92110702045c08084492a7e02dc127809907ee124a08bc03904fa0f42046c04b0026047404690e1012b0cf435c408d8212040c04a804b00260474046927d005a00f40808039088e4a2c05b91ab007a096c1c1824e816f004c197832706760e7c35a866f08550236009804b24fa04240168359016e045c5ab81010aee00e422384510cde023411683b7067610ac1cf411d80960424016811d01a2452208ec04b00a6498c870833d009600b4084801324fa00bc962810b018e19c4285816b12e5045e02582512956044e1c280d6820700f42454101834a03440b640b7802600f412888088163083483c4097a29a) (ReplayFast.packedGroup 6 0x3cc2009c0a1001e0202004c0130012010c01a40138012175c00480430026005c0148279137d005e03780171ca9002600b800900da015a021c013008a010c00b82c303b6011e05288ec808b0bc4021c09d0bae005c00480a1049a11441a584532bc60b0c022844700da004c14b804905d2011c12892fd008626fc014809710d6174c975836f03a205e40db8221053e17bc08f935b1315012600b8009049a0b0c036801303b601c472a80292619011e00b8009049a0b0c0368013008626fc2778029019641d2021c017001209341618071025100d60098035061a0c3c16182970086004ca15404384be0984102838704d2497448184f90e120ac201ac0170012011c161803504be09840218049077e014465c804c80a3097c1c382610ba216a4168819504b901360f7809921964b1a024c01700120b0c03a40438586005c004824703ae2d5c2bb83bf00e900d601a8009002e0b0c4a3403584c2004c1b182c3002e002401a8e251fc23fa4021806b137d010e31c86371fca3f9c1138d4b1ee607947d1403580260d8c00b803500d6004c16180e1137e0d8c4d285c31fde528c3558ff2806b098412f82c3085a389c71785a1006a0f6c3cf87ad08c218dc71680431c6900d6028804d1c3209146fa4017852e004c02780352abe005c897835102660ce201ac09d002600d400b8bbf027e076c12f403585d2004c027808a802f005c009804f00370a5c18840178026321c0098081009e006c0248017006a04bc232847504c2183c27b808e806b0a5c38980c2802f004c02480170102013c030825107060a6c1778471006a542c2c283292436497c1ad93bb105a129c16486e08037002400b8013009e020420c892524be0efc00d944b0175005e009804f014a014c009804f052e0c440098c87002e013c0cc40178026557c329804f014a002400b8249229e49441004017809e029442e8253042202042168b5700b2012400b830d061e3b741c38277041207fc92d816e80b3013c0528081083224941df925f0aee07fc2dd83870d71014e04e8260809f0b0c0404049882a0202009c0090026013c1618049083201d400b93068093013c161801300924644009404f8026013c963802b25cd013e0048013007a175c0508037005a51b2009c013052e0c440344013802600f416185d680270024009804f049a114c050404f8026003c01e829701ba00bc0ce82c302c1006e1a280590035004e01e8009002603740178053009d01660f881eb1ed1014e00782c302d100fe01f80c6809f0024009802d01f6040406390e1002a00fe00d81f103d63d9c1f98f6480373e240f18fc08027014c0098015801e00f40f9825e802709340508451001e00f40f7826102be4c0c1af8013067a0c22004c29700120b0c01f8059002a006c007831100be16c42dc8261009e119c1db821903fd013e00482c30036005400782610c1e013a02fc01b001e002403283bf00b20054161805f04c1006e0048065077e12bc02c80150586006c02f8261078e0ba4890826503b5006e0048065095e016400a801b007e0b0c2dc81ef012602961ce82c0812700240328059002a006c257803f0b720f8c1e085b50b62024c052860f04c10296161829728ea49542228023014a0982049c00900b20054161809328ea023a052c1ef01320edc12f895505b20ae4183409380b2005414b86e110660054004895505be023e3848458803716ac20391990635005602c800905860054203812e802b01640048065077e006c1ef85b90029006e14b8577084a19e200ac03d0012018403284af007e07bc187830d19660ef41df8059071e1a5c1e082c3052e006ca3a9255002a16d41f1883f12aa0e24412820080370024030803d00ca12bc01f81ef061a0c3c134809919660ef41df8059071e1a5c1e0844b0f2a16d41f1808f0036128415b82df10aa0804414832f0192024a047c03d03de0c3c04c8cb3004620fc04782b705be2552047c30d01d625bc13840658012016417782c305350166053803d00b20024053803d00ca0294047803f058609640ef83bd077e113422e8623017219942dc82e103de1a5c186830f070e09c49be836129d6093a053c065011e0982032c00f00ca016602c87de80cb029401f800906fe0f1c032839d03dd029600484070b560b0c14b80a50aee426c2fb85d0814b101c16185850149023e0478009058608a4052c94d078d0266056859b164207946ac408f895e00fc0048407052e0b0c05580a5077e1134047911f1c21023e174927907c20abc47e405f852e15dc2fe92cc809f003c19f404988ae0e8a01fc009007e0b0c14b85ab080e162c2bb8425213608ac23a403f80120f5401f8059081200dc4da80492242156c00b81c4807f002416181df077e0f0496193d30745005e1138225063500260278f6b00be003c0478061007e005c1f3885107ca4c2c0ed800906de156c0e28251028900fe03093d3044e4f1c004825b06ae44e41c186e105920e7a00bc05f06960ba4053803f2412013c7b5808f00c232e40138017052e077c15e839507d20264057846907764b0a057c21d00c6049489c4099852e003c90483ed0b6a23bc35b84c506ee0b3c224882d2bc6026447688111e05029e02f804f24c2002403090d111b2032a047c04f00be023c031800f1ed6029c47581da814f06b402f408f852e)) (q (ReplayFast.packedGroup 6 0x1940f48009027a23ac04c8003002604c400889cd0106019a008c0bd0006004400488ed001623ac09e813509da085c2798065073a0e440f4830b130a065c00e89ca8007000c009c2970021000e032809903d2000c011801706ae0d6405a8012802f000c0328099001223b4005839d002e022405c80a300761adc11c401780ca0e14048836f02c60024476800b027a005c128830b130a458a00bc00911da002c00884ed11d601941c28091027a005c069816306de021c1a082bb042e02640f48003004602d4009829500ee00d402080291c222bbc0248149005d005e0328009008d000e032836f02c6026400488eb11da0b8c034807101a60e64001801708de029c03c401785c601941c2800b027a13f424a808e8007034c1718065070a02440b1800b001204f40018137011e47249a288368017002c17180118012019404b88ec80170044032800b07020244096837706de10e40b1813d002e0d64012839d057600640438340804b009c16d82fb0049005e032800b0872004430d8009002e009c01b814f019d00de03281e90119009e30d806503d2002404680ee804b186c03281e9001208cc03f8267029e381200bc06507020244096837706de058c09e839d072e0aec00c922d00ed0046032800b025a0ddc1b7843902c604f41ab82ff0ad609a42118885006e009c059920a801702f4567806503d200240058011032e01d44e889cb0b861a140358e0500aa3802008c0bd00ca07a40fd400b802201941c0800906ae1d5c17f82690846002c9ab921905a607740fe945b00d632f489e400b80160192008c2fb03f9002e1648998801301940f4813f027a01941b787dd0072002c13b8439002244bc0048023014a12d40428251008a02dc0fb4009827a01941b7912f0fba002c17a82770872004414b8017009e01c4128809f0012011403f400b80ca0ddc1b78439027a002c04087dd05e2013c927912f00da094404f800915fd005e09e80f50101002e005802500ca0e140488377027a005c4da856b249d00960058065087204f403e8081002e01a401288b30efe2bfc34585c3097d004e03284390c360044041804c801701941b78011062e10e409e87dd0016020c009861b009b02540ec808d1d95004e032836f00220c5c09e808106ee1f741c28091136a00e4005856b026e44bc02d8057081e105c026801280b7019421c8011016d015e0cb80650872020c1b7801102c6294475c8f3d1f1612dc6dc8aef0296021c0f980570631002e005806506de094402d40a78152218a032c1a1017a2adc0d080650495009e1af8027037e029a032c06527fa0952003c19b000d024e049862e817b062405f818f12c6003c05e40bf807e05dc0c781e9172502f60bb818f023200fc5c9409d898e02ec09540338da60172011c09d0065005e011801680cf027403340978046025a05dc023091902e604e9314816f02741184051813a0142057c09d137d02b604e86c88157008c0b940a78046048a052c023087501ce04e807281470274497409f813a09aa04cc0230799025604e85a48127008c2554091804652f2047c02315c5022e01194028113027467b4085813a4c5a041c09d0c2d01f604e8bf880f3008c2834077813a096a03ac09d13c101c601182bc80df01dc086809a80c7008c031406d80460dbc1ab808726c60f1c0e8406980460bca032c09d0e120dea031c851261605fa030c023078d017e04e817907d1017604e8708805f027401740598b56049202bc3570105013e0278bf080ab02742f5403b813a00ea029c09d0325014600784ee809b0274a514049813a038a022c02d24b1010e04e8a56807b00f406e401981a6006201fc353001e028a01bc38b033d00d61c58454806709dc30d803301e6065c0e48f3e8067065c0198a5d148e17b423b827703920d3ca7b880d0e3e4dcc4f740338d0e03dc13b861b1e7d00be30b82311cf5008e01181e905be0ba4011813f0009008e1748023005e0a12011c2df17260b7c0d091b8800700cc01a832d00da0ba41a3849505c60fa41bc8695006e059c0b2850500462484031923b0aca16a40608003076a025c11e403781a60d5c1718507088e08f41c9829100b900d6196806d005648040b183e9078605e2019c32d01a61254174835705c60bfc1c082690066049c18e823c8067059c04840318872066c60740298822456a00bc2e3092a01e200ac2e9017e1e8409587168027110c11f4007813a314a002c00f03b5000e6d98d9307f63312000c0a1000600040634003805a0202000c0890026217403682db00023cec823902707b20f5c0028f8900061d1c316808900260284036825f045e001ca9f82450201001e823803f23123f02002d027006202847b180371f82097c1308e1300fa06ac1178225034a01540b680851eb2039c153849e800709fc95d8032800300a400980a1011201b400b8035202e010c7c281a90afa09fc0f887470e961d34316872b0e62001c7a88055002a3eec2cf800102ba523c01786c501e202540854001806201b40b5800101fa0da40018005039e027c117914a802b00d402180a12a7e05b4040802f002a06ea003c62d202e00c4050922f1f7654fc0b6825f048a0694042800680870b6c05080370c8500d60508081005e0fcc16d80a128da067401b836b1f0607c44f64029a46e028200bcf2d07e6) (q (ReplayFast.packedGroup 4 0x6c51c805300020084006810503aa2942000c001001601cc73380d501b60062006c0090006004c007801100560e2c086837d001a0f0c12084b50dd24bca00dc0130012002c002885d002a0afc02e80311a72206438e819b122e2c4a00bc017000500667888ecf1806468a00ac00500261ae4ad5885c8027000c19e8008801700fc001c00100060332000c0090002002c2fc80090026002c00082c300c60024002833d0d7200fc15f801f03a5002e002800300160052000c0050006002400982c30002060c13a4001800a00240008013058600fc19e803d057e1ae400bc01f0161000600180090022004c16181d1015e0cf4016803d015a018c35c801f000204e484284470072024a00ac005052e0174038401380360022008c163001300140258008801f0014019801880174ff413a4009800602f44bd4005817a000c002836f00150016001800f019a0014004801102c610e40e6805f073a02040848013014201641514013800600240088005001e033414b83110026005404381d1070a058c0e6839b06820e74096805f0872111c05583c927fe0472009c0030022003c066800900a607341ce800502c60ddc02f81d1070a022c601805100f602ec04e8115087a52341f54011800602f4005c00f12f50026001800f00c20332001c0bd0016) (ReplayFast.packedGroup 1 0xa026c00080030b660022000c001000a001c00580428003001400180090026002c15f801500ba1ae442e801700de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29392 : (runProg 6 (evenMask 217) (s29392,get4 s29392 0) p29392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h74 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29392 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7719,(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),Z5096,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,Z5636,Z1834,Z1834⟩,⟨Z2772,(R Z6758 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4228,(R (R (R Z7826 u44 44) u64 64) u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨Z1322,Z5213,Z1322,Z1322⟩,⟨Z2067,Z5797,Z2067,Z2067⟩,⟨(R u60 Z2959 60),Z6946,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z482,Z4535,Z482,Z482⟩,⟨Z1442,(R Z5345 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2324 109),Z6136,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3305,(R (R Z7153 u44 44) u108 108),Z3305,Z3305⟩⟩,⟨⟨(R Z773 u80 80),Z4933,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,Z7522,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4052,Z7742,(R u65 Z32 65)⟩,⟨(R u88 Z1125 88),Z5121,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1869 u108 108),(R (R Z5672 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2796 63),Z6815,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z281,(R (R (R Z4283 u39 39) u84 84) u103 103),Z281,Z281⟩,⟨(R Z1358 u74 74),Z5240,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2133,(R (R Z5833 u39 39) u103 103),Z2133,Z2133⟩,⟨(R Z2998 u124 124),Z6990,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z548,Z4603,Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5380 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R Z6216 u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R Z7221 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4986,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6600 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,(R Z7566 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4146,Z7770,(R Z87 u74 74)⟩,⟨(R u88 Z1177 88),Z5146,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z5712,Z1948,Z1948⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6847 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z343,Z4364,Z343,Z343⟩,⟨Z1396,(R (R Z5269 u39 39) u103 103),Z1396,Z1396⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3054 60),Z7022,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z567,Z4650,Z567,Z567⟩,⟨(R u93 Z1499 93),(R Z5410 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),Z6388,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,(R (R (R Z7276 u44 44) u74 74) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5034 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,Z5573,Z1751,Z1751⟩,⟨(R u60 Z2645 60),(R (R Z6648 u44 44) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3733,(R (R Z7612 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4190 u84 84),Z7803,(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5178,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1971,Z5756,Z1971,Z1971⟩,⟨(R u88 Z2885 88),Z6869,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4451,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1416,Z5299,Z1416,Z1416⟩,⟨(R u45 Z2301 45),Z6072,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7093,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4912,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,(R Z7397 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z988,Z5069,Z988,Z988⟩,⟨Z1800,Z5612,Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R Z6714 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3793,Z7697,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7726 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5103,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨Z2777,(R (R Z6772 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z4240,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z226 65)⟩,⟨Z1329,Z5218,Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),Z5803,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2978,Z6957,Z2978,Z2978⟩⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5357 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4947 u84 84),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1591 93),Z5494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6556,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R (R Z7546 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R (R Z7749 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u88 Z1137 88),Z5127,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1917 109),(R (R Z5681 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u127 127),(R (R Z6832 u44 44) u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z291,(R Z4300 u84 84),Z291,Z291⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨(R Z2159 u44 44),Z5853,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7002 u44 44) u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z555,Z4616,Z555,Z555⟩,⟨(R u93 Z1487 93),(R Z5386 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6264,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R Z7245 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5004 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5543 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,Z7582,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4155,(R (R Z7777 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u88 Z1183 88),Z5159,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1954,Z5721,Z1954,Z1954⟩,⟨Z2871,(R Z6855 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4390 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1403,Z5280,Z1403,Z1403⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7027,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4668,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,Z6412,Z2469,Z2469⟩,⟨Z3489,(R (R Z7289 u64 64) u74 74),Z3489,Z3489⟩⟩,⟨⟨Z934,Z5049,Z934,Z934⟩,⟨Z1757,Z5589,Z1757,Z1757⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,⟨Z3739,Z7618,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4202,Z7813,(R u8 Z147 8)⟩,⟨(R u93 Z1281 93),Z5188,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z5766 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z6882 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4483 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,(R Z5314 u84 84),Z1421,Z1421⟩,⟨(R (R u45 Z2312 45) u61 61),Z6080,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3197,(R Z7106 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨(R u93 Z1536 93),Z5459,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z6500,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,(R (R Z7494 u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z997,(R Z5077 u84 84),Z997,Z997⟩,⟨(R Z1814 u103 103),Z5618,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2736,Z6721,Z2736,Z2736⟩,⟨Z3816,Z7701,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7731 u64 64),(R u65 Z23 65)⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨Z1856,Z5656,Z1856,Z1856⟩,⟨Z2781,(R (R Z6799 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),(R Z4254 u84 84),(R Z7841 u64 64),(R u65 Z239 65)⟩,⟨Z1337,(R (R Z5227 u39 39) u103 103),Z1337,Z1337⟩,⟨(R Z2082 u72 72),(R (R Z5818 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2990,Z6966,Z2990,Z2990⟩⟩,⟨⟨Z539,Z4576,Z539,Z539⟩,⟨(R u29 Z1468 29),(R Z5364 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R Z6166 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,Z7168,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z783 16),Z4959,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1637 88),(R (R Z5513 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2555 113),Z6572,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7552,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4123,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u1 Z44 1)⟩,⟨Z1161,Z5132,Z1161,Z1161⟩,⟨Z1934,Z5688,Z1934,Z1934⟩,⟨(R (R Z2839 u103 103) u127 127),Z6836,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4327,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1382,Z5254,Z1382,Z1382⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5964 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u63 Z3018 63),Z7013,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z559,(R (R Z4631 u39 39) u103 103),Z559,Z559⟩,⟨(R u93 Z1491 93),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6350,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3417,(R (R (R Z7258 u44 44) u74 74) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5019,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5560 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z6628 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3708,Z7586,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4160 u39 39) u103 103),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u1 Z104 1)⟩,⟨(R u88 Z1229 88),(R (R Z5165 u39 39) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,(R (R Z5727 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2877,Z6861,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4408,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1408,(R (R Z5286 u39 39) u103 103),Z1408,Z1408⟩,⟨(R Z2237 u108 108),(R Z6028 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7033 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨(R u29 Z1508 29),Z5436,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6420,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3498,(R (R Z7363 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z960,Z5060,Z960,Z960⟩,⟨Z1762,Z5599,Z1762,Z1762⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6688 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3760,(R Z7626 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,Z4212,(R Z7817 u64 64),Z161⟩,⟨(R u93 Z1293 93),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),Z5779,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2934 113),Z6896,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,Z4519,Z465,Z465⟩,⟨(R u60 Z1426 60),(R Z5322 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z6096,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R Z7136 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4922,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u29 Z1556 29),Z5468,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7500 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1004,(R Z5082 u84 84),Z1004,Z1004⟩,⟨Z1819,Z5623,Z1819,Z1819⟩,⟨Z2750,Z6726,Z2750,Z2750⟩,⟨Z3828,Z7709,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,Z7735,(R u65 Z27 65)⟩,⟨(R Z1118 u24 24),Z5116,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1865 u108 108),Z5661,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2785,Z6807,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z262 8),(R Z4276 u84 84),(R Z7852 u64 64),(R u8 Z262 8)⟩,⟨(R Z1354 u74 74),Z5233,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u109 Z2116 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),Z6984,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z544,Z4593,Z544,Z544⟩,⟨(R u29 Z1473 29),(R Z5373 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R Z6196 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,(R (R (R Z7181 u44 44) u74 74) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z789 16),Z4979,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,(R (R Z5524 u39 39) u103 103),Z1645,Z1645⟩,⟨Z2575,Z6584,Z2575,Z2575⟩,⟨Z3639,(R Z7556 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R Z7762 u64 64),(R u65 Z65 65)⟩,⟨(R Z1171 u24 24),(R (R Z5140 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,Z5698,Z1943,Z1943⟩,⟨Z2846,Z6840,Z2846,Z2846⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4339 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1386,Z5261,Z1386,Z1386⟩,⟨(R (R Z2188 u74 74) u108 108),Z5978,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7017 u44 44) u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z563,(R (R Z4636 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1495 93),(R Z5399 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6378,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3456,(R Z7270 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z894,(R (R Z5029 u39 39) u103 103),Z894,Z894⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3716,Z7591,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4175,(R (R Z7798 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5170 u39 39) u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1967,Z5736,Z1967,Z1967⟩,⟨(R u88 Z2881 88),(R (R Z6865 u44 44) u108 108),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4440 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1412,Z5292,Z1412,Z1412⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨Z3158,Z7082,Z3158,Z3158⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4906,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5443,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R (R Z7377 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5065 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1774,Z5604,Z1774,Z1774⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6705 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3765,Z7688,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4222 u39 39) u103 103),(R (R Z7821 u44 44) u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨Z1309,(R Z5204 u84 84),Z1309,Z1309⟩,⟨(R u8 Z2048 8),(R (R Z5791 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2947 60),(R Z6911 u74 74),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z476,Z4526,Z476,Z476⟩,⟨(R u60 Z1432 60),(R Z5335 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7148,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4928,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5476,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2523 49),Z6524,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3574,Z7517,Z3574,Z3574⟩⟩,⟨⟨(R Z1011 u24 24),Z5088,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,(R (R Z5628 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2768,Z6746,Z2768,Z2768⟩,⟨Z3858,(R (R Z7713 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,Z7720,(R u1 Z9 1)⟩,⟨(R u29 Z1057 29),Z5097,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,Z5638,Z1837,Z1837⟩,⟨Z2774,(R Z6759 u74 74),Z2774,Z2774⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4230,(R (R Z7828 u44 44) u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1323,(R (R Z5214 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2068,Z5798,Z2068,Z2068⟩,⟨(R u60 Z2961 60),Z6948,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z485,Z4538,Z485,Z485⟩,⟨Z1445,(R Z5347 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6140,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,(R (R Z7154 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R Z774 u80 80),Z4935,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R (R Z6544 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,(R (R Z7524 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,Z7743,(R u65 Z34 65)⟩,⟨(R u88 Z1132 88),Z5122,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1870 u108 108),Z5674,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2817,(R Z6817 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z282,(R (R (R Z4284 u39 39) u84 84) u103 103),Z282,Z282⟩,⟨(R Z1359 u74 74),Z5241,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨Z2999,(R Z6991 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z550,Z4607,Z550,Z550⟩,⟨(R u93 Z1484 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z6224 u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,(R Z7240 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4991,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5534 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,Z7579,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4147,Z7771,(R u1 Z89 1)⟩,⟨(R u88 Z1179 88),(R (R Z5149 u39 39) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1949,(R (R Z5717 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2867,Z6848,Z2867,Z2867⟩⟩,⟨⟨(R Z347 u72 72),Z4370,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,(R (R Z5277 u39 39) u103 103),Z1400,Z1400⟩,⟨(R Z2212 u44 44),Z6000,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3056 60),Z7023,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z568,Z4655,Z568,Z568⟩,⟨(R u29 Z1501 29),(R Z5413 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6389,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R (R (R (R Z7277 u44 44) u64 64) u74 74) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z931 u84 84),Z5037,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z5579,Z1753,Z1753⟩,⟨(R u60 Z2646 60),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3735,(R (R Z7613 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R Z7807 u64 64),(R u65 Z129 65)⟩,⟨Z1254,Z5179,Z1254,Z1254⟩,⟨Z1972,(R (R Z5762 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u88 Z2886 88),Z6871,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4462,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R u60 Z1417 60),Z5303,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R (R Z6074 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3183 u61 61),(R Z7094 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4913 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,Z7490,Z3528,Z3528⟩⟩,⟨⟨Z991,Z5071,Z991,Z991⟩,⟨Z1801,Z5613,Z1801,Z1801⟩,⟨(R u113 Z2726 113),Z6717,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3794,(R (R Z7698 u44 44) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7728,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5104,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z5648,Z1850,Z1850⟩,⟨Z2778,Z6775,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z4246,Z7838,(R u65 Z227 65)⟩,⟨Z1330,Z5220,Z1330,Z1330⟩,⟨(R (R Z2079 u72 72) u103 103),Z5807,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2979,(R Z6958 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z531,(R (R Z4559 u39 39) u103 103),Z531,Z531⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5358 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),Z6152,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7158,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z780 16),Z4953,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1593 93),Z5499,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6560,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,(R (R Z7547 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4091 u39 39) u103 103),(R (R Z7750 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1140,Z5129,Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R (R Z5682 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2836 u103 103),Z6833,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z292,(R Z4308 u84 84),Z292,Z292⟩,⟨Z1375,(R (R Z5250 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2170,Z5855,Z2170,Z2170⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7009 u44 44) u108 108),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z556,(R (R Z4623 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z5388 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,(R Z7246 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5551 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6616,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3677,Z7583,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4156,(R (R Z7778 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u88 Z1184 88),Z5160,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨(R u88 Z2873 88),(R (R Z6856 u44 44) u108 108),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4391 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1404,Z5281,Z1404,Z1404⟩,⟨Z2232,Z6008,Z2232,Z2232⟩,⟨(R (R u60 Z3074 60) u64 64),Z7028,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4679,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,Z6414,Z2475,Z2475⟩,⟨Z3491,(R (R Z7292 u64 64) u74 74),Z3491,Z3491⟩⟩,⟨⟨Z936,(R Z5057 u84 84),Z936,Z936⟩,⟨Z1759,Z5592,Z1759,Z1759⟩,⟨Z2660,Z6668,Z2660,Z2660⟩,⟨Z3756,Z7619,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4203,(R Z7814 u64 64),(R u8 Z158 8)⟩,⟨(R u93 Z1286 93),(R Z5195 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5769,Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R Z6883 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1422 60),(R Z5317 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2313 109),Z6084,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R (R Z7121 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z682 16),Z4917,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6504,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,Z7495,Z3536,Z3536⟩⟩,⟨⟨Z998,(R Z5079 u84 84),Z998,Z998⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨Z2743,Z6722,Z2743,Z2743⟩,⟨Z3823,(R Z7704 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7732 u64 64),(R u65 Z24 65)⟩,⟨Z1102,Z5111,Z1102,Z1102⟩,⟨Z1857,Z5657,Z1857,Z1857⟩,⟨Z2782,Z6800,Z2782,Z2782⟩⟩,⟨⟨Z244,(R Z4256 u84 84),(R Z7842 u64 64),Z244⟩,⟨Z1342,Z5228,Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,Z6968,Z2991,Z2991⟩⟩,⟨⟨Z541,Z4584,Z541,Z541⟩,⟨(R u29 Z1469 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R Z6168 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R Z7169 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4961,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1639,Z5515,Z1639,Z1639⟩,⟨(R u113 Z2556 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7553,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,Z7754,(R u1 Z45 1)⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨Z1936,Z5691,Z1936,Z1936⟩,⟨Z2840,Z6837,Z2840,Z2840⟩⟩,⟨⟨(R Z296 u72 72),Z4332,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,Z5256,Z1383,Z1383⟩,⟨(R (R Z2185 u74 74) u108 108),Z5974,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3045,Z7014,Z3045,Z3045⟩⟩,⟨⟨Z560,(R (R Z4632 u39 39) u103 103),Z560,Z560⟩,⟨(R u93 Z1492 93),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3427,(R (R (R Z7265 u44 44) u74 74) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5021 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z5561 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,(R Z7587 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4163,Z7785,(R u65 Z115 65)⟩,⟨(R u88 Z1231 88),(R (R Z5166 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1963,(R (R Z5728 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2878,(R Z6862 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z357 8),Z4426,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1409,(R (R Z5287 u39 39) u103 103),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6032,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7035 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4716,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),(R (R Z6422 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3500,(R (R Z7370 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z962,Z5061,Z962,Z962⟩,⟨Z1763,(R (R Z5600 u39 39) u103 103),Z1763,Z1763⟩,⟨(R Z2677 u84 84),Z6694,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3761,Z7628,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z165,Z4218,(R (R Z7818 u44 44) u108 108),Z165⟩,⟨(R u93 Z1299 93),(R Z5201 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨(R u113 Z2939 113),(R Z6900 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z471,(R (R Z4522 u39 39) u103 103),Z471,Z471⟩,⟨(R u60 Z1428 60),(R Z5323 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),(R Z6100 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,(R (R Z7138 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4923,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5473 u39 39) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩,⟨⟨Z1005,(R Z5083 u84 84),Z1005,Z1005⟩,⟨Z1821,(R (R Z5625 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2754,(R Z6730 u64 64),Z2754,Z2754⟩,⟨Z3829,Z7710,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,Z7738,(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),Z5118,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5664 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2786,(R (R Z6811 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z263 8),(R Z4277 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1355,Z5236,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u124 124),(R (R Z6985 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z545,Z4595,Z545,Z545⟩,⟨(R u29 Z1474 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z6200 u74 74),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,(R Z7202 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4980,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1647 88),Z5526,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2576 49),Z6588,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3642,(R Z7560 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R Z7767 u64 64),(R u65 Z67 65)⟩,⟨(R Z1172 u24 24),Z5141,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,Z5700,Z1945,Z1945⟩,⟨Z2852,(R (R Z6841 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z300,(R (R Z4340 u39 39) u103 103),Z300,Z300⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R (R Z7019 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z564,(R (R Z4642 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1496 93),(R Z5401 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6380,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3458,(R (R (R Z7272 u44 44) u74 74) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z907,(R (R Z5030 u39 39) u103 103),Z907,Z907⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨Z2626,(R (R Z6638 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3718,(R (R Z7598 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4176,(R (R Z7800 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5173,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,⟨(R u88 Z2882 88),(R (R Z6866 u44 44) u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4442,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1413,Z5293,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6058,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7084,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4907,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z5445,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3508,(R (R Z7378 u44 44) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R Z984 u84 84),Z5066,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),Z5606,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R Z6708 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,(R (R Z7690 u44 44) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4223 u39 39) u103 103),(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z189 u72 72)⟩,⟨Z1310,(R Z5206 u84 84),Z1310,Z1310⟩,⟨(R u8 Z2049 8),(R (R Z5792 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u60 Z2949 60),(R Z6912 u74 74),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z478,Z4527,Z478,Z478⟩,⟨(R u60 Z1433 60),(R Z5340 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),Z6126,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7150,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z750,(R (R Z4929 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1567 29),Z5479,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6532 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7519,Z3575,Z3575⟩⟩,⟨⟨(R Z1015 u24 24),Z5090,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,(R (R Z5630 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2769,(R Z6747 u64 64),Z2769,Z2769⟩,⟨Z3859,(R (R Z7715 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,Z7721,(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),Z5098,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z5639,Z1845,Z1845⟩,⟨Z2775,(R Z6761 u74 74),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R (R Z7830 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2070,Z5800,Z2070,Z2070⟩,⟨(R u60 Z2962 60),(R (R Z6952 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,Z4539,Z512,Z512⟩,⟨Z1451,(R Z5350 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2326 109),(R (R Z6142 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3310,(R (R Z7155 u44 44) u108 108),Z3310,Z3310⟩⟩,⟨⟨Z776,(R Z4939 u84 84),Z776,Z776⟩,⟨(R u93 Z1582 93),Z5488,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3593,(R (R Z7532 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z4056,(R Z7747 u64 64),Z35⟩,⟨(R u88 Z1133 88),Z5123,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1905 109),Z5675,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,Z6830,Z2820,Z2820⟩⟩,⟨⟨Z283,(R Z4288 u84 84),Z283,Z283⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6994 u44 44) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z551,Z4608,Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z5383 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z6232 u64 64) u74 74),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3341,(R (R (R Z7241 u44 44) u74 74) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4994 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6606,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3671,Z7580,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R Z7775 u64 64),(R u1 Z90 1)⟩,⟨(R u88 Z1180 88),(R (R Z5157 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1950,Z5718,Z1950,Z1950⟩,⟨Z2868,(R (R Z6849 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4374,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1401,Z5278,Z1401,Z1401⟩,⟨Z2229,(R (R Z6002 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u60 Z3061 60),Z7025,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4659,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨Z3469,(R Z7280 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R Z932 u84 84),Z5042,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z5582,Z1755,Z1755⟩,⟨Z2647,Z6656,Z2647,Z2647⟩,⟨Z3737,(R (R Z7616 u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4196,Z7809,(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5183,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,(R (R Z5763 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2887,(R Z6873 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨Z1418,Z5305,Z1418,Z1418⟩,⟨(R u45 Z2305 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3195,Z7096,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4914,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,Z7491,Z3530,Z3530⟩⟩,⟨⟨Z992,(R Z5075 u84 84),Z992,Z992⟩,⟨(R Z1812 u103 103),Z5615,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2731,Z6718,Z2731,Z2731⟩,⟨Z3799,Z7699,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7729 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5106,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z5654,Z1851,Z1851⟩,⟨Z2779,Z6793,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z4247,(R Z7839 u64 64),(R u65 Z232 65)⟩,⟨Z1333,Z5223,Z1333,Z1333⟩,⟨(R (R Z2080 u72 72) u103 103),Z5809,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2982,Z6960,Z2982,Z2982⟩⟩,⟨⟨Z532,(R (R Z4560 u39 39) u103 103),Z532,Z532⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5359 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3314 u127 127),Z7159,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u16 Z781 16),Z4956,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3615,(R (R Z7550 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4092 u39 39) u103 103),(R (R Z7751 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1146,(R (R Z5130 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1924,(R (R Z5683 u39 39) u103 103),Z1924,Z1924⟩,⟨(R (R Z2837 u103 103) u127 127),Z6834,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z293,Z4314,Z293,Z293⟩,⟨Z1380,Z5252,Z1380,Z1380⟩,⟨Z2179,Z5864,Z2179,Z2179⟩,⟨(R u60 Z3009 60),Z7010,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z557,(R (R Z4627 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3395,(R (R (R Z7250 u44 44) u74 74) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5010,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3691,Z7584,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4158 u39 39) u103 103),(R (R Z7779 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1186,Z5161,Z1186,Z1186⟩,⟨Z1957,(R (R Z5725 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u88 Z2875 88),Z6857,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4392 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1406,Z5283,Z1406,Z1406⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7030 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z579,Z4687,Z579,Z579⟩,⟨(R u29 Z1506 29),Z5433,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u108 108),Z6416,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3493,Z7349,Z3493,Z3493⟩⟩,⟨⟨Z941,Z5058,Z941,Z941⟩,⟨Z1760,Z5593,Z1760,Z1760⟩,⟨Z2666,(R Z6672 u64 64),Z2666,Z2666⟩,⟨Z3758,Z7620,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4210,Z7815,(R u8 Z159 8)⟩,⟨(R u93 Z1287 93),(R Z5196 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5772,Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z6888,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4496,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1423 60),(R Z5318 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,(R Z7127 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z696,Z4919,Z696,Z696⟩,⟨(R u29 Z1554 29),Z5462,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3538,Z7496,Z3538,Z3538⟩⟩,⟨⟨Z999,(R (R (R Z5080 u39 39) u84 84) u103 103),Z999,Z999⟩,⟨(R Z1817 u103 103),Z5620,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2748,Z6723,Z2748,Z2748⟩,⟨Z3826,(R (R Z7705 u44 44) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,Z7733,(R u65 Z25 65)⟩,⟨(R Z1116 u24 24),Z5113,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z5658,Z1860,Z1860⟩,⟨Z2783,Z6803,Z2783,Z2783⟩⟩,⟨⟨Z247,(R Z4258 u84 84),(R Z7847 u64 64),Z247⟩,⟨Z1344,Z5229,Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z6969,Z2992,Z2992⟩⟩,⟨⟨Z542,(R (R Z4591 u39 39) u103 103),Z542,Z542⟩,⟨(R u29 Z1470 29),(R Z5368 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),(R Z6184 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,(R Z7172 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4971 u39 39) u103 103),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u88 Z1641 88),Z5516,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2557 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7554,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u84 84),Z7757,(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),Z5136,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨Z2841,(R Z6838 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z297 u72 72),Z4336,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1384,Z5259,Z1384,Z1384⟩,⟨(R (R Z2186 u74 74) u108 108),Z5976,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7015 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z561,(R (R Z4634 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1493 93),(R Z5397 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6358,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,(R Z7266 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z5562 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2615 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3712,Z7588,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R Z7786 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1236 88),(R (R Z5167 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1964,(R (R Z5730 u39 39) u103 103),Z1964,Z1964⟩,⟨(R u88 Z2879 88),(R (R Z6863 u44 44) u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4427,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1410,(R (R Z5288 u39 39) u103 103),Z1410,Z1410⟩,⟨(R Z2239 u108 108),(R Z6036 u74 74),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7036 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4904,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z5439,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6424 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3503,Z7371,Z3503,Z3503⟩⟩,⟨⟨Z979,Z5062,Z979,Z979⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R (R Z2678 u84 84) u124 124),Z6696,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3762,Z7630,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z176,Z4219,(R (R Z7819 u44 44) u108 108),Z176⟩,⟨Z1304,(R Z5202 u84 84),Z1304,Z1304⟩,⟨(R u8 Z2045 8),(R (R Z5789 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2942,(R Z6906 u74 74),Z2942,Z2942⟩⟩,⟨⟨Z472,(R (R Z4523 u39 39) u103 103),Z472,Z472⟩,⟨(R u60 Z1429 60),(R Z5325 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),Z6114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7145 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4924,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z5474,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6518,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R (R Z7515 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z1009,(R Z5084 u84 84),Z1009,Z1009⟩,⟨Z1822,(R (R Z5626 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2757,Z6737,Z2757,Z2757⟩,⟨Z3830,(R Z7711 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R Z7740 u64 64),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),(R (R Z5119 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1867,Z5666,Z1867,Z1867⟩,⟨Z2787,Z6812,Z2787,Z2787⟩⟩,⟨⟨Z267,(R Z4280 u84 84),Z267,Z267⟩,⟨(R Z1356 u74 74),Z5238,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u109 Z2122 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),Z6986,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨(R u29 Z1475 29),(R Z5375 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),(R Z6204 u74 74),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,(R (R (R Z7208 u44 44) u74 74) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4981,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u88 Z1650 88),Z5527,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2578 49),Z6592,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,Z7564,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R Z7768 u64 64),(R u65 Z68 65)⟩,⟨(R Z1173 u24 24),Z5143,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1946,Z5708,Z1946,Z1946⟩,⟨(R (R Z2864 u24 24) u64 64),Z6842,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z4351,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1394,Z5264,Z1394,Z1394⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7020 u44 44) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4643 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1497 93),(R Z5404 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6384,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3462,(R (R (R Z7273 u44 44) u74 74) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z908,(R (R Z5031 u39 39) u103 103),Z908,Z908⟩,⟨Z1749,Z5570,Z1749,Z1749⟩,⟨Z2628,(R (R Z6640 u44 44) u108 108),Z2628,Z2628⟩,⟨Z3719,Z7606,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4183,(R (R Z7801 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5174,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1969,Z5748,Z1969,Z1969⟩,⟨Z2883,(R (R Z6867 u44 44) u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u8 Z366 8),Z4444,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1414,Z5294,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6064,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7088 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4909,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z5448,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3510,(R (R Z7381 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z985 u84 84),Z5067,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5608,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R Z6709 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3773,Z7695,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4224 u39 39) u103 103),(R (R Z7824 u44 44) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1317,Z5209,Z1317,Z1317⟩,⟨(R u8 Z2050 8),(R (R Z5794 u39 39) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u60 Z2950 60),(R Z6914 u74 74),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z480,Z4531,Z480,Z480⟩,⟨Z1434,(R Z5343 u84 84),Z1434,Z1434⟩,⟨(R u109 Z2322 109),Z6128,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7151 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z771 u80 80),Z4930,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5481 u39 39) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3577,Z7520,Z3577,Z3577⟩⟩,⟨⟨Z1042,Z5093,Z1042,Z1042⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨Z2770,(R Z6753 u74 74),Z2770,Z2770⟩,⟨Z3860,(R (R Z7716 u44 44) u108 108),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7722 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5100,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5643,Z1847,Z1847⟩,⟨Z2776,Z6768,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),Z4239,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z221 65)⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨Z2073,Z5802,Z2073,Z2073⟩,⟨Z2965,Z6956,Z2965,Z2965⟩⟩,⟨⟨Z519,Z4547,Z519,Z519⟩,⟨(R Z1460 u84 84),(R Z5354 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7156 u44 44) u108 108),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4944 u39 39) u84 84) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),Z5489,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3594,(R (R Z7539 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R (R Z7748 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u88 Z1134 88),Z5125,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1906 109),(R (R Z5680 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6831,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z290,(R Z4296 u84 84),Z290,Z290⟩,⟨Z1368,Z5245,Z1368,Z1368⟩,⟨(R Z2157 u44 44),Z5848,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3002 60),Z6995,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z554,Z4615,Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z5385 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,(R Z7243 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z800 16),Z4997,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5540,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,(R (R Z7581 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R (R Z7776 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u88 Z1181 88),Z5158,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨(R u88 Z2870 88),Z6850,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4378,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1402,Z5279,Z1402,Z1402⟩,⟨Z2230,(R (R Z6004 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u60 Z3067 60),(R Z7026 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4666,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1503 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6406,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3488,(R Z7281 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R Z933 u84 84),Z5047,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u60 Z2648 60),Z6660,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3738,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,Z4198,(R Z7811 u64 64),Z141⟩,⟨(R u29 Z1261 29),Z5185,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1974,(R (R Z5764 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u49 Z2895 49),Z6879,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4471,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),Z5308,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z6078,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3196,Z7104,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4915,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6496,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩,⟨⟨Z993,(R Z5076 u84 84),Z993,Z993⟩,⟨(R Z1813 u103 103),(R (R Z5617 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,Z6720,Z2734,Z2734⟩,⟨Z3813,Z7700,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7730,(R u65 Z22 65)⟩,⟨Z1091,(R (R Z5107 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1854,(R (R Z5655 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2780,Z6795,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z4248,Z7840,(R u65 Z233 65)⟩,⟨Z1335,Z5226,Z1335,Z1335⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5817 u39 39) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2989,Z6963,Z2989,Z2989⟩⟩,⟨⟨Z536,Z4564,Z536,Z536⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5361 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7166 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4958 u39 39) u103 103),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5510,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6568 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,(R (R Z7752 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨Z1930,(R (R Z5685 u39 39) u103 103),Z1930,Z1930⟩,⟨(R (R Z2838 u103 103) u127 127),Z6835,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4326,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z5956,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3012 63),Z7011,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z558,(R (R Z4630 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1490 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6349,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3412,(R Z7251 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5013 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5559 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6624,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3707,Z7585,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4159 u39 39) u103 103),(R (R Z7780 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1200,Z5163,Z1200,Z1200⟩,⟨Z1960,(R (R Z5726 u39 39) u103 103),Z1960,Z1960⟩,⟨(R u88 Z2876 88),Z6858,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u8 Z354 8),Z4402,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1407,(R (R Z5285 u39 39) u103 103),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6020,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7032,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4703,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6418,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3495,(R (R Z7355 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z959,Z5059,Z959,Z959⟩,⟨Z1761,Z5596,Z1761,Z1761⟩,⟨(R Z2675 u124 124),Z6680,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3759,(R Z7622 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4211,(R Z7816 u64 64),(R u8 Z160 8)⟩,⟨(R u93 Z1292 93),(R Z5197 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5774,Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z6890,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z455 u74 74),Z4518,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1424,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z6092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,(R (R Z7130 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4921 u84 84),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6510,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,Z7498,Z3540,Z3540⟩⟩,⟨⟨Z1003,(R Z5081 u84 84),Z1003,Z1003⟩,⟨Z1818,Z5621,Z1818,Z1818⟩,⟨Z2749,Z6725,Z2749,Z2749⟩,⟨Z3827,Z7706,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7734 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z1117 u24 24),Z5115,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,Z5659,Z1863,Z1863⟩,⟨Z2784,(R Z6805 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z261 8),(R Z4266 u84 84),(R Z7851 u64 64),(R u8 Z261 8)⟩,⟨Z1348,Z5230,Z1348,Z1348⟩,⟨(R u109 Z2115 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),(R Z6970 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z543,(R (R Z4592 u39 39) u103 103),Z543,Z543⟩,⟨(R u29 Z1471 29),(R Z5369 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),(R Z6192 u74 74),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,(R Z7177 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4974,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u88 Z1643 88),Z5521,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z7555,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4128 u84 84),(R Z7758 u64 64),(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),Z5139,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2843,Z6839,Z2843,Z2843⟩⟩,⟨⟨Z298,(R (R Z4338 u39 39) u103 103),Z298,Z298⟩,⟨Z1385,(R (R Z5260 u39 39) u103 103),Z1385,Z1385⟩,⟨(R Z2187 u74 74),Z5977,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7016 u44 44) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z562,(R (R Z4635 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1494 93),(R Z5398 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6374 u44 44) u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3455,(R Z7269 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z883,Z5027,Z883,Z883⟩,⟨Z1734,(R (R Z5564 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2616 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3715,(R (R Z7590 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4174,(R (R Z7797 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1242 88),(R (R Z5168 u39 39) u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1966,Z5733,Z1966,Z1966⟩,⟨Z2880,(R (R Z6864 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4439 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1411,(R (R Z5290 u39 39) u103 103),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6049,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7066,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4905 u84 84),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6426,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3505,Z7373,Z3505,Z3505⟩⟩,⟨⟨Z980,Z5064,Z980,Z980⟩,⟨Z1773,Z5603,Z1773,Z1773⟩,⟨(R (R Z2679 u84 84) u124 124),Z6704,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3763,(R Z7632 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z182,Z4220,(R (R Z7820 u44 44) u108 108),Z182⟩,⟨Z1307,(R Z5203 u84 84),Z1307,Z1307⟩,⟨(R u8 Z2046 8),(R (R Z5790 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2946,(R Z6909 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z475,(R (R Z4524 u39 39) u103 103),Z475,Z475⟩,⟨(R u60 Z1431 60),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7146,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5475,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6520,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7516,Z3572,Z3572⟩⟩,⟨⟨(R Z1010 u24 24),(R Z5086 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1824,(R (R Z5627 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2763,Z6743,Z2763,Z2763⟩,⟨Z3854,(R (R Z7712 u44 44) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R (R Z7741 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u88 Z1122 88),Z5120,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1868 u108 108),Z5667,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2792 63),Z6813,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z272,(R (R (R Z4282 u39 39) u84 84) u103 103),Z272,Z272⟩,⟨(R Z1357 u74 74),(R (R Z5239 u39 39) u103 103),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u109 Z2128 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z6987,Z2997,Z2997⟩⟩,⟨⟨Z547,Z4599,Z547,Z547⟩,⟨(R u29 Z1477 29),(R Z5377 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z6208 u44 44) u74 74) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,(R (R (R Z7220 u44 44) u74 74) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4983 u39 39) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1655 u80 80),Z5530,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,(R Z7565 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4144,(R (R Z7769 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u88 Z1175 88),Z5144,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,(R (R Z5709 u39 39) u103 103),Z1947,Z1947⟩,⟨(R (R Z2865 u24 24) u64 64),Z6843,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z340,Z4356,Z340,Z340⟩,⟨Z1395,Z5266,Z1395,Z1395⟩,⟨(R Z2210 u44 44),Z5992,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3051 u127 127),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4644 u39 39) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),(R Z5408 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R (R Z7275 u44 44) u74 74) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z926,(R (R Z5032 u39 39) u103 103),Z926,Z926⟩,⟨Z1750,Z5572,Z1750,Z1750⟩,⟨(R u60 Z2637 60),(R (R Z6644 u44 44) u108 108),(R u60 Z2637 60),(R u60 Z2637 60)⟩,⟨Z3722,(R Z7611 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5176,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1970,(R (R Z5753 u39 39) u103 103),Z1970,Z1970⟩,⟨(R u88 Z2884 88),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4447,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1415,Z5296,Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z6068,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7092,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4910,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3512,Z7383,Z3512,Z3512⟩⟩,⟨⟨(R Z986 u84 84),Z5068,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,Z5610,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R Z6712 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3774,(R Z7696 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4227,(R (R Z7825 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨(R Z2051 u39 39),Z5796,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z2958 60),(R (R Z6925 u44 44) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z481,Z4534,Z481,Z481⟩,⟨Z1440,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3304,(R (R Z7152 u44 44) u108 108),Z3304,Z3304⟩⟩,⟨⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5482 u39 39) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),Z6540,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3585,(R Z7521 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5633,Z1831,Z1831⟩,⟨Z2771,(R (R (R Z6757 u44 44) u74 74) u108 108),Z2771,Z2771⟩,⟨Z3861,Z7718,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29392 ok29392)
