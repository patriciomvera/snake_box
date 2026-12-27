import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 57349) (lf 57349)) (node (lf 53328528777233) (lf 17046683664) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548349) (lf 1130511268139532302) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348640) (lf 96767089836054) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 13745036271623) (lf 3359083) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920724715757726105608) (lf 783712101364776988) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127007083520135) (lf 1130512370469748792) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 13959299104) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 11745222791) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 139649252048936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 91268592222216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 129753513033766) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 756688302966505488) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 1008906378532094006) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 8560226075896518934540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902398014) (lf 127556503011396) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 9371702677753190219800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1130537656821645332) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 129752439291926) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3277175) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447385737) (lf 918820090991345692) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 1130533262130511942) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 792724804888477732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 82814444134824463330082835) (lf 819754099167117364) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 9371864818334892130348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 663625) (lf 1153029265873731592) (lf 663625) (lf 663625)) (node (lf 16443547861) (lf 140750643134532) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301653) (lf 85766202163216) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 14227767360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 9529720846) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 135253218738246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 138004279394336) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 936839987327189024) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 107212584452112) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 139648446742556) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 1130534363923857512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 1153022670682914852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840616371656237074) (lf 117658683621440) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16308953267) (lf 1008901980485582894) (lf 16308953267) (lf 16308953267)) (node (lf 15034097868) (lf 1153049057083326472) (lf 15034097868) (lf 15034097868)) (node (lf 17114783975) (lf 1071984266475061352) (lf 17114783975) (lf 17114783975))) (node (node (lf 828746454143238280) (lf 810742494416699408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974313) (lf 117661971955796) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 96766955618324) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 135255500439656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 6346436651858344083484) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 1130533259983028262) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 891813885987192864) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 810737553325326360) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 819747495453573160) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 747672307484590088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 1062946280223637542) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 14228414548) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 100067638165556) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 90169349013516) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248886969) (lf 8707800052675719594040) (lf 17248886969) (lf 17248886969))) (node (node (lf 103364630315148) (lf 12214255632) (lf 103364630315148) (lf 103364630315148)) (node (lf 516123) (lf 1130531058946473992) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 140749300727828) (lf 1826911) (lf 1826911)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 702645109048705048) (lf 53330676293657) (lf 53330676293657)) (node (lf 4094074925) (lf 1130533258372415502) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 1071939182068498454) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919941079177) (lf 9371729701549977747484) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 1130537659237564472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 140751447654432) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143082831881) (lf 774711505823563816) (lf 18143082831881) (lf 18143082831881)) (node (lf 11142328850567594819598) (lf 810742495222071340) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747471) (lf 936845488643768328) (lf 7449747471) (lf 7449747471)) (node (lf 16309182643) (lf 1153052357631524902) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 819738698689216528) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 112162400469046) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 127552744914956) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358887615) (lf 135253084520516) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 94568200896536) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 10066550806) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 96768029392928) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 10469507100) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 140754334302278) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261412394) (lf 91270471270436) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 117659287601196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663569) (lf 114358336749576) (lf 663569) (lf 663569)) (node (lf 1103514964915290292) (lf 1044949474571255888) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619751945) (lf 1008892084880637968) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953558581) (lf 1144031961552699456) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1071953477867782158) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 129756331606096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 918817891968090136) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 17181925408) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 140748628738080) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 10939269136) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 774711499179786280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 792710509358055432) (lf 7181279307) (lf 7181279307)) (node (lf 1067481769849749676) (lf 8560181053094384680996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235091) (lf 1335360) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 112161863598126) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 140753461706862) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165338640520) (lf 810743593928343568) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639145) (lf 139652339056726) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 936830091722489876) (lf 6510321741) (lf 6510321741)) (node (lf 3490067) (lf 135255768875116) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7822176177757792567324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 101166881923128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1062950674377408544) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 954852741401444376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 918826688061112360) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1044909887320227848) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 140749300875302) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309074) (lf 14362632278) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 1144013269854847028) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 936845488912203788) (lf 121510330671253) (lf 121510330671253)) (node (lf 135256306679992) (lf 134152767569976) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651824268) (lf 116553870213136) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 94905178124558540946620442) (lf 1130484879725854732) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778327) (lf 1153022669609173012) (lf 778327) (lf 778327)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 9371648634557661675544) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 81372115107860) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 828759098526203926) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 98966515908636) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 16845930564) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274537) (lf 16375513120) (lf 7047274537) (lf 7047274537))) (node (node (lf 44532435656717) (lf 783720904101576748) (lf 44532435656717) (lf 44532435656717)) (node (lf 131403519221927) (lf 819749694476828716) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322848423588385046542) (lf 1071953477465128968) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 64328208916533) (lf 1062950678941237304) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14429642899) (lf 1008889885857349648) (lf 14429642899) (lf 14429642899)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 135249326424076) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 9003074065242245660740) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 95667712540696) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568160) (lf 11812167712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 11006148640) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 112160655638556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 15570108443) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 11812503588) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 100066497396790) (lf 1220629) (lf 1220629)) (node (lf 11879694504) (lf 98967723868206) (lf 11879694504) (lf 11879694504)) (node (lf 5436448785) (lf 1153035862943596552) (lf 5436448785) (lf 5436448785)) (node (lf 65427854778423) (lf 140751448440912) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 84626873552489231146975240) (lf 810740295393411088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 112163608428616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 129751902421006) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 17181573200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1143997876692058136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1130512369127571492) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1441824) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 112163272884240) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 783718698434543656) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 8781289765007005958152) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 963880284506996808) (lf 86321931657349) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 828739301008474124) (lf 16309215443) (lf 16309215443)) (node (lf 17249001717) (lf 1153029269094957112) (lf 17249001717) (lf 17249001717))) (node (node (lf 221195) (lf 1144009971319816208) (lf 221195) (lf 221195)) (node (lf 12416622745) (lf 1130484879457419272) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 1071938082556870676) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 17181884534) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 9371702679952213475356) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 138002669371472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 140749836845088) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226315) (lf 10201096216) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707655931444491223180) (lf 7527172394363048755240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 792723703497785352) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 1153022670817132582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8265096207105371308084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1071953477733564428) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1040507) (lf 1153052358839484472) (lf 1040507) (lf 1040507))) (node (node (lf 14899396750) (lf 918844280247222288) (lf 14899396750) (lf 14899396750)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1153035863748902932) (lf 17114603743) (lf 17114603743)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 756688304577249304) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 96766956363796) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 107762206408726) (lf 942181) (lf 942181))) (node (node (lf 79791760605869320014209030) (lf 3309941) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121808009) (lf 8264961085922410414108) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453641) (lf 1130538759554515012) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257833) (lf 140753058463776) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389081661512728588) (lf 1144008874291871788) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 96218744414351) (lf 954857684640202796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 8560117987306438590472) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 140749837828152) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026202252887867526) (lf 774704900767711248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 13422362688) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 738668406630514702) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 7527082313574408159256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047669792) (lf 138002668584992) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990851) (lf 140748494503968) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 3154485291) (lf 117658213859356) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 16846323828) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 140749300858916) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801155093) (lf 12215148598) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 8264961095818015064110) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 134149546344456) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086115580952630) (lf 16376004724) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84122774184073) (lf 918826688060915728) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 116561923440716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 1153052356020912142) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1153052360450097232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 116558433779736) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 1130504672680280102) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 134152230699040) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 1597456) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390292645) (lf 7379508369780556333096) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 7674512142180183867400) (lf 59928820162629) (lf 59928820162629)) (node (lf 909415) (lf 828759099599945766) (lf 909415) (lf 909415))) (node (node (lf 117108257235077) (lf 1144024269602144328) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 7379517383576880857140) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 1062926485121400844) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 8707755016679445807160) (lf 16577798329) (lf 16577798329))) (node (node (lf 85837127537679366701088780) (lf 12080021520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499755) (lf 1130512367248523272) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 828759098391986196) (lf 14832804045) (lf 14832804045)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 7527046286976412385308) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839052807) (lf 130853695873134) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 1044943972181000224) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 9371900844932887904296) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1153011673687425032) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726417) (lf 8781541983078813581350) (lf 7315726417) (lf 7315726417))) (node (node (lf 10256632912558071889926) (lf 17046986878) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 101164465455116) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 114362363281476) (lf 2056427) (lf 2056427))) (node (node (lf 18143888220177) (lf 14227767312) (lf 18143888220177) (lf 18143888220177)) (node (lf 1466539) (lf 1130534357749841932) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 135249863294996) (lf 2089183) (lf 2089183)) (lf 3391789))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 6198808653873847435288) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575925) (lf 1130512367651176462) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600452128) (lf 891795194289324054) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 22541129293831) (lf 3195245) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 7527055294175667142684) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023044231) (lf 16845832248) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 1044949469739221024) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667109314694) (lf 10940022812) (lf 95667109314694) (lf 95667109314694)) (node (lf 11142328850567594852390) (lf 7822203208151649861676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 8560036922513145774088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 135251071254566) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 774702701744422928) (lf 10268893319) (lf 10268893319)) (node (lf 65424633159703) (lf 12214337590) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 8707800028486463782924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14093884496544365527102) (lf 129755526299716) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 6641602569237720039448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 1130538756333289492) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 130851950936086) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3342711) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222793) (lf 954848888547180572) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874249) (lf 1130534361642156102) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 6789149506826970382372) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 98966985769012) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 8265096202707324796972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 108860778528776) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 936857585956028486) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619768329) (lf 900805692213133328) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 1144030862041055296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 1062927584633028622) (lf 1007709) (lf 1007709)) (node (lf 3318163) (lf 17181491270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 8264961083723387158552) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 138004547862560) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 11140382752) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 89620666875920) (lf 13624270987) (lf 13624270987)) (node (lf 15772000427) (lf 6420241649148895789096) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 1130534364192292972) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307497500845) (lf 107763145932836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840616371656237060) (lf 123156241842240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16308920467) (lf 11677466670) (lf 16308920467) (lf 16308920467)) (node (lf 15034097864) (lf 1153052355618258952) (lf 15034097864) (lf 15034097864)) (node (lf 17114783959) (lf 140753059053672) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122707067016) (lf 94562295316496) (lf 84122707067016) (lf 84122707067016)) (node (lf 101717107974297) (lf 123159530176596) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967398977738) (lf 828743699054985236) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3490065) (lf 17181769832) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 6715371533333206204444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 1130537658029604902) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 936849882931986464) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552966797) (lf 819744752580083736) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 7379517376979811090472) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 96766150311944) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 1071953479478394918) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447573) (lf 954862082686713908) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1153011673955860492) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753999134952) (lf 1153035866164822072) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 120956816359564) (lf 1144014369366392848) (lf 120956816359564) (lf 120956816359564)) (node (lf 1007679) (lf 1130533257969762312) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 7305739396888977145876) (lf 6510338135) (lf 6510338135)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 7526974227183351070744) (lf 53330676293649) (lf 53330676293649)) (node (lf 4094074909) (lf 1130534357884059662) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1098960780235374614) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 6715425576528734748700) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 1130512371275055172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 15570108448) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 918841537642201128) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524510375) (lf 8264952087519248678956) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449698375) (lf 11812274184) (lf 7449698375) (lf 7449698375)) (node (lf 9224480056519836713138) (lf 936849889374634040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 83567178874896) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 9371864823832450269238) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 17181474884) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 9371720692151699734552) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564847) (lf 16845553686) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 828752495148040224) (lf 1925351) (lf 1925351))) (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6789194545579406164104) (lf 1144000075715313692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 13959299099) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8560036937906308562980) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 9371909854331165917228) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436448841) (lf 8560226073697495678984) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 1062963873080770640) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188949) (lf 10469212176) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772813353) (lf 15033172032) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 107761669537806) (lf 614427) (lf 614427)) (node (lf 3482023) (lf 130855843250256) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 954846689523925016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 1130494776941264932) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 101166881374240) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 4496818192) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 876619) (lf 8781280757807751200776) (lf 876619) (lf 876619)) (node (lf 130307833036972) (lf 8707755005684329529380) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 99516339626131) (lf 548928) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 9371864819434403758126) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 738667307118886924) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 140753998577782) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338624136) (lf 95661806960656) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639129) (lf 139653010145376) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 9932374036) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 135255903092846) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7895963154052764991516) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 138001058758712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 1071957873766367264) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707914) (lf 963859940656201752) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130303739076749) (lf 1008898681950699560) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1098953083653980168) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 7674674288259443916838) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206549) (lf 11812306956) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753999036600) (lf 135252279214136) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12819030159) (lf 123151745286160) (lf 12819030159) (lf 12819030159)) (node (lf 1564861) (lf 137998104789004) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 107762072190996) (lf 8523604055) (lf 8523604055)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 6420223625954293252120) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 1130493676355878932) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 936845489583292438) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 79790579942186610048679940) (lf 3178869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 9371756723147742019612) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1130531062973005892) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 16509747232) (lf 7047028777) (lf 7047028777))) (node (node (lf 44532435656713) (lf 819749701120606252) (lf 44532435656713) (lf 44532435656713)) (node (lf 105015240155279) (lf 100067101294636) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182422974478) (lf 140749300629512) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1675403390463279188) (lf 1071957878195994680) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282159239) (lf 10200743952) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 17181016076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 1153051260133146692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 9371729699350954491928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 101163324604448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1044925280483049504) (lf 1990891) (lf 1990891))) (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118009301034123400) (lf 8265096193911231774748) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 16846225512) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1044931881579905060) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 900827140072210486) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879678120) (lf 9371756733043346669614) (lf 11879678120) (lf 11879678120)) (node (lf 6510223433) (lf 127552476479496) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390102) (lf 15570698344) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10330428900450345598996) (lf 819747494782369808) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772715033) (lf 117661166649416) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1153049061915164752) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 109961363914776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 16845668388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 127555160834080) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 123156241842192) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 95668786282536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 1152999579059339272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735147) (lf 135250937036836) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516339658901) (lf 13423108168) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 936825693675978764) (lf 14430134419) (lf 14430134419)) (node (lf 16577896681) (lf 7674737348549831868472) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 819754091852234768) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 137997836353544) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 1098959680723746836) (lf 15101305045) (lf 15101305045)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 6641602571436743295004) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 2056368) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 13153894432) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973579) (lf 13087473688) (lf 1140973579) (lf 1140973579)) (node (lf 8707709976289488486540) (lf 109962437656616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960662733) (lf 6789140484234552836104) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976937) (lf 107763280150566) (lf 7449976937) (lf 7449976937))) (node (node (lf 30238247673875) (lf 15033720928) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1107982274752593932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007723) (lf 108864805060676) (lf 1007723) (lf 1007723))) (node (node (lf 14899724438) (lf 13422362640) (lf 14899724438) (lf 14899724438)) (node (lf 1564851) (lf 1130512367516958732) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 127553281785876) (lf 1843423) (lf 1843423)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 7379454317788934766616) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1130504671472320532) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 8707745990788493377558) (lf 827427) (lf 827427))) (node (node (lf 79791760605869320014209028) (lf 3342709) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289445) (lf 100066027552796) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 13288128539) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1071986461069115424) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389081661512728584) (lf 95668450885678) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 131403384971407) (lf 11543248940) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 1153022668803866632) (lf 6510223437) (lf 6510223437)) (node (lf 1675403389523623988) (lf 13154779204) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1253401) (lf 783712100156669968) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 954875276826345536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 96766552965134) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 8264952076524132401176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187618913452064) (lf 262171) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990819) (lf 96768163627040) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 1597475) (lf 9597722763) (lf 9597722763)) (node (lf 3020251147) (lf 9371909845535072895004) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249747652) (lf 16846340214) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693645) (lf 7305739405685070168100) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 100067235512366) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 135249057988616) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 16510222454) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 954855485616750608) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 117661435084876) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 675621310113693716) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 129757942218856) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 1130511269750145062) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 135251742343200) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 139646432993296) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 8264952085320225423400) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 81372987424776) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040495) (lf 936845490657034278) (lf 1040495) (lf 1040495))) (node (node (lf 117110136316053) (lf 13691543628) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7527091336166825705524) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1098955282677235724) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 1153030368606601272) (lf 17248985321) (lf 17248985321))) (node (node (lf 85837127663781805736280084) (lf 1144013269854748688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499739) (lf 1130517864806744072) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 11812372500) (lf 14832803997) (lf 14832803997)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 7822194192156302082076) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 138004682637422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1071965570347876384) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154239495) (lf 89620667170844) (lf 3154239495) (lf 3154239495)) (node (lf 25841409253391) (lf 117659019165736) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 792724803009429512) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522370640) (lf 114360350015526) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 84023517546404981246148614) (lf 17046683715) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9371954894725486215220) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 8707800059272789360708) (lf 2089087) (lf 2089087))) (node (node (lf 35736342732825) (lf 1144030862041055248) (lf 35736342732825) (lf 35736342732825)) (node (lf 2056371) (lf 1130537656284774412) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 17181081620) (lf 1843297) (lf 1843297)) (lf 3457325))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 155655) (lf 155655)) (node (lf 35736342700049) (lf 6346382606463792283672) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362575917) (lf 16845488142) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457250336) (lf 10066591766) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 40133315338247) (lf 3244397) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318121824421) (lf 8264925057125391384604) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789314) (lf 1130533261190987832) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 1062963868517138464) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 10469531676) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328842320922066958) (lf 95669054717996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747527) (lf 1153012773199069192) (lf 7449747527) (lf 7449747527)) (node (lf 16577880275) (lf 17181229094) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282175639) (lf 783709901133381648) (lf 12282175639) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 1144014369366474806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 8781587004781436207116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 115457101795695841518534718) (lf 130855037943876) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 774702703086764056) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 82471626735638) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 17181098006) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521225897) (lf 963856087936139292) (lf 128105521225897) (lf 128105521225897)) (node (lf 12101424440460528091144) (lf 1130537660177088582) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315742795) (lf 7231871364596804927524) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 900818892459933748) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 116559775957036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 794705) (lf 8560181037701221892104) (lf 794705) (lf 794705)) (node (lf 16443416757) (lf 13288996934) (lf 16443416757) (lf 16443416757))) (node (node (lf 31338296188951) (lf 918820090991050768) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653869361651826838) (lf 1008923970718318656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 792724803412082702) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 9003056051943247773766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546759) (lf 100065759117336) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 138004682096672) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1044926379994693664) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820592747806859) (lf 98966985670672) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745452171) (lf 6641602578033813061672) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1130537662727225452) (lf 1663051) (lf 1663051)) (node (lf 130307833233612) (lf 8707745998485074772004) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86321931657363) (lf 123158389325888) (lf 86321931657363) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 1144009971319963694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 8781289767206029213708) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783927) (lf 1071986465498316908) (lf 17114783927) (lf 17114783927))) (node (node (lf 101165338640532) (lf 11543085072) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639157) (lf 139652204838996) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 882786895388737556) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 130857722298476) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 756690503600504860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 1130538757541249062) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 12348489760) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 89620398735384) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 100066832859176) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 828737101985218568) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 1098975077242667046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1008905279020466228) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 792724803277864972) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153056760913526968) (lf 127555697705016) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 120958896808084) (lf 109955995140112) (lf 120958896808084) (lf 120958896808084)) (node (lf 417835) (lf 1130534357481406472) (lf 417835) (lf 417835)) (node (lf 794719) (lf 7674674278363839266836) (lf 794719) (lf 794719)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 1130538755930636302) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 1107967979624333334) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716705222823) (lf 810733699129049116) (lf 101716705222823) (lf 101716705222823)) (node (lf 1035945575395639430) (lf 1130517868833275972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 15838576672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18143082815497) (lf 11275624488) (lf 18143082815497) (lf 18143082815497)) (node (lf 97318524510351) (lf 98967589650476) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449665551) (lf 1044931879700856840) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 12349472824) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 918817891967762448) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 116560447045686) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 130851279847436) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099734106302) (lf 8707908145663846449220) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 6715398552731947221016) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 137999715434528) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 882795691481792544) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8560118009301034123428) (lf 109961632350236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 16846028880) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1153012775078117412) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 97318457409704) (lf 123156845821996) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510223437) (lf 8707800026287440527368) (lf 6510223437) (lf 6510223437)) (node (lf 65428660084791) (lf 1071971072335528016) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759285257) (lf 1144000075715018768) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 1144037459110920256) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 108861181181966) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 134154378182736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 1008889885857677336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 138000521789476) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 108863462883360) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 109962102112272) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 94569274638376) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 9002641686692668473352) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 114360215797796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670547) (lf 1597504) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 747674506507845644) (lf 16309199059) (lf 16309199059)) (node (lf 140204310192311) (lf 7305793459875714990136) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 918829986595848208) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 137999849668635) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820749) (lf 1044916484389994516) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 17181818990) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 8264898035527627112476) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 138001864065092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 1098979471933243424) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707908) (lf 1008895936929988632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936768500368374268044) (lf 11274813480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 140746615422984) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663150) (lf 101166210285606) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1044931879969292300) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753864818872) (lf 17181376568) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 14966513807) (lf 524304) (lf 14966513807) (lf 14966513807)) (node (lf 1548467) (lf 1130494775330652172) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 108861583835156) (lf 1040479) (lf 1040479)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 6641584554839210524696) (lf 1400995) (lf 1400995)) (node (lf 103915929829532) (lf 1130494775867523092) (lf 103915929829532) (lf 103915929829532)) (node (lf 140752589652176) (lf 11812388886) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 79791760605864921497911300) (lf 3195253) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 819740898383806492) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 1130533261996294212) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 2097184) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035172900632860393480) (lf 11544059948) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 131404458762415) (lf 9371765739143089799212) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920488879407054862) (lf 7674674271766769500168) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1675403390463279156) (lf 1098979475960266808) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14429642887) (lf 1143997876691730448) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669463) (lf 9371954895824997842998) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 1153049057351761932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067233) (lf 114362497499206) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 6715425574329711493144) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568160) (lf 138001863180320) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1071946878649925664) (lf 1925315) (lf 1925315))) (node (node (lf 900812294652502148) (lf 3473791) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8560118009301034107016) (lf 116558702215196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 16846258284) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1062946280089419812) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 954863182198366262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 819750793988456494) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 129751499767816) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086116386258998) (lf 15839133804) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10330428900450345598984) (lf 92363272028176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 135249460641806) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 8781713142954398154832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 112160387203096) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 1130537657895387172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 129754184122400) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 1335312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532865973856059404) (lf 6715425583125804515368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 666607513789169672) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 17181212708) (lf 909419) (lf 909419))) (node (node (lf 117108525703317) (lf 13422362691) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 9395503116) (lf 16309182611) (lf 16309182611)) (node (lf 17249001705) (lf 108863999754296) (lf 17249001705) (lf 17249001705))) (node (node (lf 18143888187405) (lf 98960341893136) (lf 18143888187405) (lf 18143888187405)) (node (lf 833265998702641304) (lf 138000521560072) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305037) (lf 140747420729364) (lf 15101305037) (lf 15101305037)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 6715389547731715719196) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839069255) (lf 138004279984232) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 140750642249760) (lf 7986798631) (lf 7986798631))) (node (node (lf 25839664226311) (lf 1144003925751349272) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709974640019669132) (lf 8265060171711282511912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 90169080578056) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976913) (lf 8707745999584586399782) (lf 7449976913) (lf 7449976913))) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 140749300662284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 8560181070686570725444) (lf 2089211) (lf 2089211))) (node (node (lf 14899724430) (lf 13690830864) (lf 14899724430) (lf 14899724430)) (node (lf 1564843) (lf 16845471756) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 129752305074196) (lf 17114587351) (lf 17114587351)) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 8264898033328603856920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 1130512368053829652) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 108861718052886) (lf 942183) (lf 942183))) (node (node (lf 92919001325703) (lf 3211639) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 9371765730346996776988) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 16845946950) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 140753461166112) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389081661512712200) (lf 11678277678) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 131403384938639) (lf 109962706092076) (lf 131403384938639) (lf 131403384938639)) (node (lf 663629) (lf 107761266884616) (lf 663629) (lf 663629)) (node (lf 16443662549) (lf 1062957276011003972) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143619768341) (lf 810733698323546128) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 13690830912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 828740400520101902) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 130855172161606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 1007648) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 828753594659684384) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 139651063988259) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 123155772080156) (lf 7181033515) (lf 7181033515)) (node (lf 936859236700815496) (lf 2097403) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 101166076067876) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 9371765740242601426990) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 17180983304) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880279) (lf 2097328) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 11274616848) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511056563710617616424) (lf 123158993305676) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1728715) (lf 82473304375316) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 130857453863016) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 123155503644696) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 1130512369261789222) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 17181311008) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 734172511369134104) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 98967321215016) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 82472499068936) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 11812519974) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626117) (lf 13690830915) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 7822239241346715402292) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200348022960848916) (lf 140746883858444) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248985273) (lf 114361557975096) (lf 17248985273) (lf 17248985273))) (node (node (lf 85837127663781805736280076) (lf 100059853537296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1007677) (lf 9127026696) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 1062946279015677972) (lf 14832738461) (lf 14832738461)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 94568469331996) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 138005085290612) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1107994367903711264) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448974183116652550) (lf 954852741669879836) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049810471) (lf 123156577386536) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 6789149491433807593480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522337872) (lf 8560226090190170095654) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10268893331) (lf 17047249022) (lf 10268893331) (lf 10268893331)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 108861046964236) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093884496544902529118) (lf 8781587035567761784900) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53328528777241) (lf 14362001424) (lf 53328528777241) (lf 53328528777241)) (node (lf 2056363) (lf 1130538755796418572) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1153055654958497812) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522861))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 286727) (lf 286727)) (node (lf 53328528744465) (lf 6420169582758764707864) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362575901) (lf 1130531059349127182) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323032608) (lf 1044917583901622294) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 40133852209159) (lf 3285391) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716168335525) (lf 95667980976156) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 1130534360702631992) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 1098992666072973344) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082831885) (lf 13087506460) (lf 18143082831885) (lf 18143082831885)) (node (lf 11142328850567594852366) (lf 6715425585324827770924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436399631) (lf 828759097586679816) (lf 5436399631) (lf 5436399631)) (node (lf 16577880243) (lf 1153049059096592422) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429659287) (lf 810731499300257808) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 9002947933666353479692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953199) (lf 134153572876356) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 7527046284777389129752) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564855) (lf 1130512368188047382) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 747687700647411744) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289417) (lf 1008892084880932892) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 1130538759688732742) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 7305658340891777351716) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 954862087988478004) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 9371900847131911159852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223377) (lf 8781541966586139164680) (lf 6510223377) (lf 6510223377)) (node (lf 134705544077493) (lf 13960085584) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301641) (lf 954848888546885648) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 14362001472) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 11812323342) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 127557308317776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 9371765728147973521432) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 138005084799008) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1071947978161569824) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 100066497314832) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 6715389554328785485864) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 1130538762373087342) (lf 630859) (lf 630859)) (node (lf 130307833233580) (lf 108862657576996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516071190675) (lf 524323) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 9371846805035894243374) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 666609712812425228) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 140753327489132) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 1144008871808172048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 123159664394326) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 891794094777696276) (lf 6510321749) (lf 6510321749)) (node (lf 3391763) (lf 134156257230956) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 7527028272577902870556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 101166881374235) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 1044936275599491104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918820095354028164) (lf 107212584779800) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812916909) (lf 900812289283194920) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 9127067656) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 1107982276497424422) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822122132367603810436) (lf 1144030862041055299) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 12080119860) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 91268860657676) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134904) (lf 130854232637496) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 120958896808076) (lf 112155286831120) (lf 120958896808076) (lf 120958896808076)) (node (lf 352283) (lf 1130537656016338952) (lf 352283) (lf 352283)) (node (lf 8523620447) (lf 101165002326036) (lf 8523620447) (lf 8523620447)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 85772107743256) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 1130485979774369812) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 792724803948953622) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 8264952078723155656732) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 13153894427) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 15972810784) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 13087604776) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407054918) (lf 1062946278210371592) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 64329148440629) (lf 1044936280431722552) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282159251) (lf 954846689523597328) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 9371900852629469298742) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 134149814779916) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 783709902341521432) (lf 125905424130181) (lf 125905424130181)) (node (lf 2089151) (lf 137999849668640) (lf 2089151) (lf 2089151)) (node (lf 1892547) (lf 891802890870751264) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560081976655523119240) (lf 7822338307344378200092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 140751447654427) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 828759099465728036) (lf 16040943819) (lf 16040943819))) (node (node (lf 945853788350218387) (lf 1144013272338382900) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11879694508) (lf 139649520484396) (lf 11879694508) (lf 11879694508)) (node (lf 53331750395921) (lf 9002947931467330224136) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975031351) (lf 1107999869354557520) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31338296188937) (lf 774711497837576208) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737953558569) (lf 17046683712) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 127552879132686) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 135253889826896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 10201071640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1130504672546062372) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 114361021104160) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 109955995164688) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 9371720700947792756776) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 78074452492296) (lf 13758980235) (lf 13758980235)) (node (lf 130307430383788) (lf 127554355527716) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117110136283283) (lf 139648916504640) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 9371900848231422787630) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 96766418747404) (lf 14295916691) (lf 14295916691)) (node (lf 9372058511608756486326) (lf 107764488110136) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 221203) (lf 11677319184) (lf 221203) (lf 221203)) (node (lf 12416622761) (lf 2056219) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 1062930883167911956) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 17181868148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 138001998282822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1107986671322202144) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 1144006672785080360) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 8560118003799113007142) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957885309060) (lf 1144031966183538774) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 9371864822732938641460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 1062946278478807052) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056315) (lf 1153049060304551992) (lf 2056315) (lf 2056315))) (node (node (lf 12751913102) (lf 139646432968720) (lf 12751913102) (lf 12751913102)) (node (lf 1548459) (lf 138000521592844) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 8560226080294565445652) (lf 15101321431) (lf 15101321431)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 6715371531134182948888) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 96766955577364) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1107982275423682582) (lf 843877) (lf 843877))) (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222821) (lf 7527091322972686172188) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874311) (lf 1130534361507938372) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 1071984262045827104) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 11543273516) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403519221903) (lf 918828887084367916) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407022094) (lf 101164197019656) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1675403390463148084) (lf 1107986675215024184) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 14429905047) (lf 756690501989793808) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418967) (lf 139650191573046) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 675618011578810382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249059040) (lf 8707800060372300988486) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 810731500105793560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702560) (lf 138001997414432) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925283) (lf 1098968476816801824) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 9371900838335818137628) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 16846274670) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 1071953479344177188) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 1008906383028650038) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 7822239238048180518958) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 130851011411976) (lf 5436416017) (lf 5436416017)) (node (lf 13798700558169410289718) (lf 15973351534) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428900450345582600) (lf 900812289282998288) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953542169) (lf 139651399532616) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 17181032462) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 1153051260938453072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 8265096191712208519192) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 138000521805862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 130853695766560) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 548880) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856010252) (lf 810740296198815784) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 792714907404632072) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 1153049058962374692) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 819754092523339828) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1044912086343483404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 8560181064089500958776) (lf 17249001657) (lf 17249001657))) (node (node (lf 85835946946058649289785356) (lf 954862082686615568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516157) (lf 1130511267736879112) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 792724803814735892) (lf 15101304989) (lf 15101304989)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 774704902110019612) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912925767) (lf 138004548419692) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 13288128544) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973575) (lf 810737553593761820) (lf 1140973575) (lf 1140973575)) (node (lf 8707709976289488437388) (lf 112161460944936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 8560027915313891016712) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 108862791794726) (lf 7449944145) (lf 7449944145))) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 9371909858729212428340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7674674273965792755724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 9002902928456405270596) (lf 2056435) (lf 2056435))) (node (node (lf 122058542596238) (lf 1144026463994478608) (lf 122058542596238) (lf 122058542596238)) (node (lf 2056383) (lf 1130533258238197772) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 130851816718356) (lf 1827031) (lf 1827031)) (lf 3375405)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 16845537300) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 127553416003606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160357) (lf 900805692213428252) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1130531063107223622) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 140753998102560) (lf 15638012073) (lf 15638012073))) (node (node (lf 1543675923) (lf 13087653934) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 112161729380396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 8707745983091911983112) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 1071964475265761348) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 819740897712504848) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 1144026463994478656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 891790796242812942) (lf 761939) (lf 761939)) (node (lf 3227907) (lf 134153707094086) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 819738699360550936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 2056224) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 891803990382395424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 89620398407696) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 9371954881531346681884) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 1130533264412213352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429720636300764741676) (lf 8560118002699601379364) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83417800140907063963435012) (lf 1144014371850010678) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 954858784151830574) (lf 12282388627) (lf 12282388627)) (node (lf 14027423944) (lf 8707908112678497615880) (lf 14027423944) (lf 14027423944)) (node (lf 16577880247) (lf 1062977067220303976) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 1144006672784883728) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511025036863824265240) (lf 139651667968076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 747678904554356756) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 134155988795496) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 16845684774) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 882806686598234144) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 783715955561054232) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 9371756729744811786280) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 738665108095631368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 1044931881714122790) (lf 909359) (lf 909359))) (node (node (lf 117108525670533) (lf 13691805772) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 8264961099116549947444) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 792723703766220812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443580601) (lf 8560226100085774745656) (lf 16443580601) (lf 16443580601))) (node (node (lf 103914386137229) (lf 954863182198259728) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 16845438984) (lf 516139) (lf 516139)) (node (lf 1008927826794610844) (lf 1071953478270435348) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 9371720694350722990108) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 138005219508342) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 140750776483872) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 9371954888128416448552) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 7674593206973476683784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 127554489745446) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 702645106632753168) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 918834384642506806) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1153030365653811212) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529086) (lf 1153035866970128452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 35736342732817) (lf 15033171984) (lf 35736342732817) (lf 35736342732817)) (node (lf 1126004373065187498) (lf 1130494775464869902) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600452128) (lf 747680004065984534) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p31533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28fa884c12302c9441e6b68d690dee35c2882c5d30c1d1b3e01080d920151b2e36786230d951fee44687faa207078c091900a8ffb20a43fe510181fe0cba87fc66f0d2943f63a88572a1f70ae418350f98cca08fa87bc5630b8543d605d80e4a1e70fac878c5f303e943be2ea90d284d3109c2158268a1db175c86950eb884a0e727fec3070ee23ff243fc81b10fd087e1068037059e087a874c12302d5439e05d8102a1cb02ec07450e38db63d22870c5bb07fd3cb67958f2d0de63ca2811d0230b85437e10990dd8d1209a286dc103058202ec17a4615888e174c2ea84708c2718542d78612a1b317dc2c950d7870e22cc407c8a5101d43561038205175537fe6ff820b040e080450450d38be6183a868d0d1155207e452750d1840a07fc50750cf8176039a866c54d0e1522564548894a1970854160802aa1930dfc12850c7803a18fa862c10f1d0d430e220806908f5225e3f18887112d430610986850c7d42fe37787b08fbf1f7c45487b299131bbc43b4c2199120d24610484b914a212a85ec04708dd42ee38483fea17318fc3bb87050b8542de00687dd114e1e6285ac3e9103a22bc40b47e5841a1f9411150b3883610ca229c43f08a542c64538830a15f38a472982711c7542b61bf8ae2a157083410f50a9821a044c6b450a78eee1c042e150a58692192401d8220a1170efc3f488a71021400e09181669f7307cc217842b0dd939f60c385f703ed03b62fc842f0f2103ae075801101d939ee21390029cf338bc3004e4d8bb2116427f4e3f8c0638be21b8e0390d221ac4124e018b8e17f26ffcdff141a07fc5264dff83f20814553416f8db63ee20b4c169002605ba6d0c211008a198c1b3829d047902d620981e0816702d400780b29b3f01b40594d9780a211aa510c6af09a5284e05f84e701d107b603d81ec8fa3180c3c1879d9fe22182246c865073322943e841ed88921644343848c810b10b484740838cae11a2040c65905161a82003c05b00ba017c02c80850102020c0868d971b3e380c7268e3f00ae0c3c1098c370f3a19a434486851cf6001c130839903d91e4e324821e83db07b40c2879314261b84510400780ae412473c800700020a148458e2e8f3b015c8248e790426001c000826504d20a141cd8e2f1cfa1924336879c9b2f043402d805d00b2015c2248da11b2e37fc700830f0d16123482b85f7084e07ca845c6490f3b1a5443c879d0fbe425410f4da1821a01746d08e4300ae415c3458449032e12326d0d08b021a017402c8e43061e3682851c5610ace170a850c67f04cd4126109867f05220992004c0090002412284fc7250ed1427619c839ea13701440b55099a0fa204a84bc8a710ed4256165832ea127048c0cc5091880a3fa2847c7750f25205644388148d930b8c364508d894e41da845c10d1ca14226223821100a600aa843c54b0b85421625487e6a107197427c8470a10313bc29f4899a1021a523d1c7a31131420683e8878a0ff1994029846ca0fb22a43ef4a158752285283dc4ad0fcf19f483b47a78f4e1f9a824c6470d2a412422a50798b860fc40f444878892121a83bc449091141d6341868b064141be224906ea0e70d7433187030e513fee2f387710db6145c3c188419ff62102838c77504d21a143448792a0df1a2c244506d8d12099a835c21304d141a629d860ea0cf175c7f05065857e0cac1925063882610ea830c15f029a00aa82fc14902b200aa21dc5db087541762ec8570a0b71124246505988921a2c246505784261a2c13450558baa14ec27f50538a9615da3dcc89f0f7120f6457883c8f97221c3e54885913e2212405c5d509fd1ebe3d7880a905b22a441650518d16099a426c8af1099413e3ea88628f571eac42047f991561fe242ac86b10a91ea63d488508fcb20bc42f87e4a09b1a7c2614fe38bba3f8a3c6c7750f19412e00480010c8e114c34a9049905a22a443c50478d561b1a456c8ad0df5411615f8320a08718b431986e6a083188431186e6a07f1b6c81c903d8dfa22b645688af111140ee0b184670af1222e3d5888aa0731dc42f686db0ef940de1fc8328a06b037c0f35033842a085c1ff5031857e0bca7f4c7710db63fa2817c4cf0b85402620c9008a05b207c3eac8ab0fa91f0e41281190f5b1eb43e1502b881e0afc1958225205213dc1775029844a103c1765027880a2c72812c10103e9408e09581f2a043207c404c8ab1011407e225844d0b8540762a48584a037038411882f4a0330ce480bc2bf081e0ffa80ac1310365404e2ce8feca0231044807c15303c9403620782f505e60894198500b83ce078c208816aa0130cdc1c35007878e0722802c15b0395400e0c281f2a00319842374fff8fba1bbe45387e88ddb1bb431586ee90df22e421988278f5e209a403c7af100d1e6e3cd886f0c3d3ff67fb87829ff7223445a4ff9860e3fde45a8803911a200a3ffc8af0ffd3fd6091802a9fe7152c2b94ff1915e22b27f7c3ed073d3fb62d085149fd7103c1774fe9883a17b43c18fe7886e3f9645688af10393f8e0718fe18826079a3edc41b080e073421b80cd104a07743d687da9fbf073406681dd1fbb04643ea88ab0f7d3f6e2928fd98bca180a21dc15503c910e621d83d708713f5e0e685cb080e080c0ed4fd58152072a303c6df0df91816303859d0c093f4e1d884190871) (ReplayFast.packedGroup 6 0x21ee344826490b3216443d50cd868243328dac2c70c7d46ce392872308e146c62b68470a35f18ac36240bd8d6202f416451ad8cf244e28d5c42907fd410e821874e87170e2c0cc483180ca20c28d4c68320b5469e2e98570a34b10bc8d1c5f903e946862ea84fca33f191c128519d829e04ba8cdc6450d2946663268454a32f195c2365195867604ba8c9c29500de02ba8c8c33f025d40ee81d8eaea31f17740f1518d8bb215c42de84fea31716e43075035851e01bc81a518987960e8a8c3c5f303e1460e2b69000a2f701c4243517380e23fea8b3c5f903ed454e26780c498a331442e1514f8ca61a82275c0bf09d62882894c65d08d9449633c86a10f2a4102887c7950c253b2e37c8ecaa0e3175c0f1503b9d6609d47505035862240963428264a0131a2c2454ffb8cfa122a7efd01f22cd22be02e91249157126c89448a7881a3f7a450c67122e5223602e9152910f14947fd4881842641c23edc1ff0fb521d6223918290e701ac8bd461780ca185a435c069229d1e4e106879290d306bc887485f8bb240ea0edc1cd03b521762ee9034843b083410e4223841a088a110c20d044107760e681dc83af07340eb41d9839a076222bc43f08ad216e1d4900884a7083c129424b841e092a23dc44108f5093e107824e849b083c1264829885640923bfc7710efd1e163b887848f031dc43c0477d8ee21df23c1c7710f051f1641487c48f9321ac3e4412190d60482421c86b10d1206e43588428f4b206c3d247a190be1e8241cc88d107120d644688348feb22343fa47c1911a1f023e3c8ab0f8d0fa645583e88f3f22ac3cf4837915620da354c8af0d5120664578818901b22bc4064859910e22823ccc8a70f311aa644086a88c3f21d430f485790e6187a2d6c85b0b59206642b85ac8f9321742d647c790b216b21f4c81907d104863e481208f3f1f1c090400d8f3e00323ccc79900191e863d0800c8f4b1e9400651858d061212899c06922650e9622483a4a24311248904269842609a287cc21121f143363bb90cc843f192c10f4a2188962882852c27b2149365e2238d96a107111c8414083888e020a040c67f01011c2e3bb870a85930854164478b8eea1e2a3c7c7750f1d1e463ba879084cb084c13242638426098a269c44b09a508fe108823e847b084411e4239842208e211dc21104750986109826088d7111c2354471888e11c2359c7790d65122e224848a868b085c1a24557889a155a11bc211046d11b6223846c88d3111c234506d80f241b28aec68722b9412603a904881db1dd4076505780fa415a83fc44720fd460e278846ca3030fe41fa839ea2ff152c2c9517d82fa00aa8b8c5fb0f2d367e0de82a31b3d0946338820f22e2094217bc06f04260a3c187826485e30bc41f782f6a2f70a8c055517980e2416a84bc68320ed1fa633787e9212e43fa8bbc331202e0cca80cc4252031451634286e68fe7206c3f9483184ea45123f4c20f08821fa4418825108f60dec2bd819887130e241ff439186260e428bac5f501091f462f387d090a316b44288584a2e709d404d917199121a528b7c0ab22db0044081506d84260e6c83646cf8bba1b3a8b5c863109322ac4245169a05a10c28b3d0a70b8604ac2ab505980fa416287bc1270b8515a62b490f688ab10fc22a5165841e09428a2c20f0ce2451286ec1050129229603c821307364372428c851114a216a8b1c0bf0b85458603b905aa2bf157442488ab10c617f2356c6ad0b8521fe35586c48f6f21fc3db45898b1e16228aec44900f61644245515b8bb215ca8acc67d091311240388488a2af19e435048a9854e1a82441c8a911054556326855b0e31454e139908b86fe422c04d4817915e205c1f451518c661baa8a7c37d2265453602180aca2971a7c0565051889219f42588488905f084c82847378e6e20bc3f950a18e960e8a44fc1b9016115e610990a08aeb15d42d885788f771d2c2cc40fd913e1eec07e446f888e11ba8a4c5db03c5451e31186ea8c3716f42dc85928c2f186c30b914586fa09421c8c30d07fd0d8e1b1835907fd026e107809a871b0e341c8912e82f7047c0bd5049861e41228a1c2f9020516262c485c2a28306340e4513f8e7618fa89ec4a90d4120be40d88a284cf084c13347a38f4620ba864c20f00ba026e33a90c881330264000809aa27710fc01a8454a2731aac37550938376424a89bc7870dd91ce616383fe8e6b1ce430e8734a26b083c33a838304a144ce107867704a144c621785f903e544be17282db07fd44b632186948de31a043a786330de142f61e7832c8b37112425590bc8b3316642db859aa0df01f4837512b8a96165a800c4472001448e1c19122a25343fc02f887d012e1ed642f87b4874b1a1c038848a87470e8c1f983a4a24f010487250a5841a4292891c20f22451fb607e87ed113e1eea892c20f04e6093c85f8096a24719c40328250890b112424247cd910e1f32890c07709110de6115816306eb0de41f68374a23f174c88ec5ef0c1d414603e9050a237061c2fb8596a23305542ed8572913b14ec88248718c3e1ccc43888a91139445e5b39115880610145865113808202ac00c80e8a2233994887c1ad1b9533ae675910f1c6609e4733510f84fa09fc7154ceb99d2339413d8cde99ab3354675834f19bd4436108804b046d442e1dc83ab076a)) (q (ReplayFast.packedGroup 6 0x48e62129238a6d317e4217878ea50316bc2db872525014d9e0c2842707394d9606781dca27f1d0489f5167885e459a95ec06f051e02ba27cc04505324af2274c4e909f2170a9b1c19720d54d86345905b0bee09a613481f2a5ef17a42a492f70b054d7e0198649115546ee02e91baa67312bc99c51b180a246c29aec4b722b14d6e0368123037206629acc6830dcd4d5e1a78220a6ab003c83b535389de1b2a9a8c4ef0d894d3e01f86512155431e00f90c6a69b4d344c3813713394d3609e813912fd4d2e3238452a64f129c9935349894e4d1e277907ea683012c9a0534580a64af28aac2e909ee03aa3d1c7a322a94d0e0dc80aaa683197c175823aa67f194c8f8533d8d021baa95ec2e3257944f633e913ca677196414d86a0a6730104057533787260982904d209047a0d942b944d789ae206299ac7430b254c8e32e8047096a4c8a999c67f229d4cc64cb89b901a626ba997ce031fb54c0e0279302a65b19e4373532b80a24422994c05f08f54c9e32e9322a64b19b434a532389de11b2990c34b06fe248298fc62b0d994c761bf8ad4a6371f7c049531989ba1284229417b80b6067c0bd531786ce08e298ac0d303b920e628d85c901a6077441c92a4a627197432d856ea62317dc3a581970b2d203e21a880f10414c3e3bc86af0b854c362ed80c30176170c1f881e6a617172c92a51db82c6476a984c203041225fa983c191032a00aa982c54b0ae14c0e1b692dea54b172495252f3857203e49795301884e17dc0cb81f29753178c2f38ba8a5ff130c25e867d20b54bf62e5820125c54bee213818503dd4be62fb818703e14bde28888538f56214a97ac5f7030e07ca979c4230dc23ff2978c427032607ba977c5cb04024b8c976d04f0c014bae29385e525d3172c10092e3209e180a973c60502321f163e2886ca5cb037c0f442d78b7a16e42cb42d385ae0f6416952e3881a03340ee4f8f91f608044644f7f893e12746a04d219efe34842518f8e8abf15242af52e182a60dd296fc663047d0c9e3a185f50f1d0c8e19383f506454b760aa9148a57f104495f52db8a92206296cc25507454b5e0aa8570a5ab062c0e452d38d7a147495152d18be21e542168790a59f175c80852cd8dc20c1a965c4331fca1e027fcc6e11ff21e12964c0c703c14b1e95486130baa14fa962c043015d4b0e03a8260a58317c430852bf82a6078295ec65f0475201e18388070a294aee09392b98e0a155a95bc07904c14ad62e9924aa567108493852b18ffe0c1a957c6dd06054ab62108780a5570ae416a52a98be21e5430852a78eae1662952c4c709c14a8e20e86db115b17b445652a188664a7e40e8ff124e1097612e90eaa53b1e8442b529b883a1e0294cc3b5216549c62f692709b7303e46dc52978a3617f294ac8550b094a4e2398592a5230ed4219528fa04a0e8a946c74b0b2d4a2e19c8372a5131974237528784b20e72942c6db11594a0e2de8500a503056c2b9527f8bae419c0f2804901ae0514015527d8d0a098a93dc5d703c949e67f88782a4ef17c430752758a9e04ba939c26f1dbd49c636d8782a4df0bb432f823ca4db054c1b9526b844a0dc2934c54b0b29499e2638514a4cb462c280526382b60dca91ec6252479498629f8612915b22b43c150438d02410a92fc5f31cf549763438484a4b7210428752598bda131c92952578dc21e0a92ac13503b5494e3c188410a2949462a5856ea49f05840f247c98f9222da926c72f0f01492e2f78610a49320e426f52478ba618428abd04122ad491633f8262900f201c422483990721f6242ac855116d490e34384888f9f1f543e7524185da0b0c362523f80a244a291ec6330d8948ee0278236a473095418f52378bae079a91ac07b090d48ce32c9231808a08ea8b9c4b122e544f632b913ca13347e41a59098a45f195432b8f90a45b16c42b28fde9feb01cc7fa522b8cee093a914c125068941ae03a906aa44f025c0038098a44b0fa44008306a44717c43c7522180ee425a90fc6590d4146662ad9198a04b01d4812521d8f6a21f490dc6710d2945463169150a433012c11d52078cca481a14fc04f053d1c0e3818344a42f013c331836d04794856026846aa42719940298470a4231ac4164520f806a025a906c1270aad482e3358694a1bb00bc02c90dca4130a5c1b3823ca40f014c237520589c6170a901c2ff237548062538874a3af195c2598874a30701448c14875809a21d2145c28b23ad47be32b91ee853f0a7c32c91ff86ca08f2842c07d210947e61a591f8a3fb01ec3f351fb8ca2114a8f9c67d23e547e632782208d67133435951f786720e828fac221213342641df51f3895a44828f8c67d0d4147be254846ca3db0b641ff51eb80ca0df48b251e98cc608f28eec03f0926477411051e78b5e165a8f2c62120ed478e0c0812ea3c3196411d51df87a21da28eed07d10f243fa8edc7250ae9476602282f0a3af19fc32c826704ca08f480c823aa3ab199411e51d387ea0bca8e8c047096a02ba8e7c66504754736170823aa39701b40de80aaa393011411b4899a14a192444c505180e241428e3c42707fd471602384b7015d470e0a98411238317740f251bf862e040a8dec31721cd46ee3388277049d450e33b80690dde450c127506b863a1a148355025863a40928dcc427074146de30087c710c5) (ReplayFast.packedGroup 6 0x4ec6392815b06e9468e55e84071fd20212832c6810e9d2c8e2029402810b02148328529165a470c5de86cb05a7150435e8e84810b50fc5e5842d157a101c8328b2d019a02143df85292761021659680cd12ee25cc1e887d50ff22c8c9b2937d25c62ef45e185c50e4a4a042ba857306ea19942a6821905a60b4435a82b7275e44fc0425065a87e2f2c4bb897328ce10b4a1983d120ca1c8ca1891a2a0cb10b483293fb8dca1b8c9fd543f87a250fc19c8bcb08521d140c283a0a87f50fca2d8bcaa897031c06881e90bba2ef2a1fcb3917962af45a9943f28955136391822d06e9512e59682b9019a101c1e884370fb6207c2e787d50ff22f0c59182d10e4a5132a1fcb3917262af420383d1086e207440f88230ffe1f544459365177a51fca1f80c703ba173c5e1872506ea4e642ba8225176a13c4a258afca8ff04c40ad81db0b9e2f0aa1fc3d1287625dc4b9943f0d6a1b0489f93b5a76a4efaa1fc40f16a603e436f830706120adca1f9462a8fb506c9b2547b819a353aa3cc22b06dd51de1158374a8eb10b4372832128e71a249df4b238262056c5915471885a17e480f863f28221b941944b2383b6075c2e780cd164551be29885411cc5220621785f924fa22049df4fdd819e3f729d8d3b1023151b615e86d7060d51ae1988e4aa8d30fd417a54678eea2f2aa32c40726c9518e57e824316a55186368872b277d517e2d88594a4af17b492b545d809a15c2a2dc42f0bf250b2a2cc06b00e6070aa2bc255073d468ea0891a2a89714dca2553b7a76e22e2a2ac18b08fe16620a1c7c1104610c20a0c14300060502a29c47525ed51462d885bd0a05513e0ad833b2871513610c8374a8970ebc7315449842e4ffa807c40f08564afc80780d701ba16bc2da8829286600aaa23c5291c9d5116213818507421cfca0ac7792829510e20782330e460dc23d6c7ad023545f60c1917ca88301ac05753f781c64fdaa1fc22505e950f621793b0a87708cc3918374a87305f493a5437839650d60e2806d015d44662a59118a8670cec80b5065885e1dd480b833b057e17e407693bf0ea250c4a08906503ed50460809410a86308c40ab8374a5cb057497247fb8ff61f62a17c0ef22cd50b6a1392bea85708c486742fd85fa205aa14c4592609509e0fa80bb27b5509603c8264a84717e473d542187fe07d4a0fc0c127b550760a5815d0055506e8168436a833170c26793da91032294440807522cd505e44080752345451e3109146a82b0b0c1ff445b8d86116aa09c0ef2825095e12b80a10561504e294811aa82303fc015540f828e00aaa06c4c109de12faa05c1f320460662a04c33d0e15501e34d93fc8f471e8c8cc540586e20dcc027823aa807106421b54018cb6194c3b65065a0ca41b419451758e8645d29ffc33b00554ff639187688ecb1c8c3b253fb881e405c819833d0c7d4fe60778114a7ef17740f453f582b64e62927c5dd0822493c42e81e510521b3c9f9c14b00551eb63d68824a7e30c849f383248593133426782c8a7df0b1419453ed809a130a9f2c1e527ca079a8dad033236a0ffa9f5c04b23c10e562fc81f3072a423a59cc41b16714fa603b84bea7cf01d413353e5809203a29f1c1e703ca012487252c3a05a10e26cdcd9b15d62d045c092c3048638ea59cc41916714f860878d4ea7bf0cf41ff5393a7260dda9eec3ff20660b0c31f53db83e607d40398102a7b3436c9ec807709814f6603590daa3db103c1ab91eca7af013423853d5804206629e9cfff04414f46382863ea79f13dc2a053cd80d6459a9e5cce304c238ea8bcc4c322f212ea130c06f04c14f262a093c78a523cc29e2c32f1cb94f0e1998e5ca7830d5c1ff53bf8bf210bc8474085810a4ef6372863ea77703e428f811aa707176c9c146b385861aca9dcc70d27314ede4138434a76b1b4429486faa767104c07182f2a76303bc8d153af8dc61aca9d6c32b1cb94eae3a29368a753209c21b53a7874e10e28e6c04b23994e96208924ea747103c0b080e303d14e860ad8574a73f05849cc539d845a0ad29cdc6d10605116e22d8666a73311642ba53978d3e1db29cac3bb0871097e31f873f04be0e7a9c9c3f905e94e461ad82f4a71f0bc417a82bf06611cfe39f87490c7d4e363ff881ca3730ce48dc538b88220792916c5bd24591f463b887d09073103441c51dd8ca24772367c0110d9d4d862119256a03b178c80e535780fa4d82992c64526494c2e3279356a5af152c96b52a58a364a92984c1fd26154bce2f692f2a4db082c984526b882249b292ac40b24a9489e0179226a407103c935477380ba480a1c5c129071504860e781208d531dcc354479f839e1e7a9c4c40d26294936210924ca67301c499c51fb807e47ea999c291266548ae034922aa62f198c98b522f8ca648ba8ccc03d2331493e2ed924ea36319848d851cf80a6473a919c2a12465402603e9008a1f3014c87c53878b9214b430153158ba24c529c2c5f30c214a162f3852525094e0e0f281e7017641829c0c15f03d143ae12a90eaa49b17ac926478f8be210a43c7537f880a10c29bec5cf25c54d962e89364a6f71c942b9527f882649fa9bcc427067206141e193778e8a0e829bac5e30b9618029b9c52526d94dc65fa85c2a6df0ebc21c528f8bf210bc84783cb030a4a3c8b3536d841218129b5c79d0f01))) (q (q (ReplayFast.packedGroup 6 0x147c2638806843b109c10e51c78672471aa63c1611fe53fe62f68ff8a98b022c57e42c985920ffaa61c04302cd53063fd82d4a8ef1a74158529d82ae51da124c41d086d091e1248247253952fe03580aaa97b0cbca5dc7971cb94b3621180f9259952e62fb819703ed52de0d88b2c9a0709ec76f4cfd965a033455e4cef99fa33bc13d8d02a96b16fc2da8570a87750ec6728e3d04ee399aa59c171036552c61d88e4aa95717e480f54878cf2521a939c51f1d651f663ec87c11d6703e408c47cf8f9e06da750c5cf2955366e5a080f91b3533c66788eb324e63432678ccf104ee09f475052538bda494a93ecf4924fa3ba2a57c339084a0ffaa56c5cf080e52ae09b81daa95314c4a53c5411c9d06260c4825ca94b344c774826f1d7133c6678827119f5528e31786350dcd528634286e8a93f17dc0ca81f6a93b16e406b80c4a813154439e871f2811526e0768757277d5266724837f1ce1525e36d8e9ca79b01b49e64e0d82ee3832a4ac1f300e607d2a49c40f02ba03740f054918156523402181e0a91f16dc0f9548d808202aaa45cbd518d609fc63a548980920bc2a43c67b211d51ae03a92f09a8301040564d059a8234129d1c5db27450996344807504c9519ea33827904e6389aa33cce104da337aa1dd43b04ea09cc674543b9c8a09fc670541386b60ffa9fdd13921b545be035916e9de33bc468282791d594eee207823102ba0dba964cf6d1c4a4a1e0d38d3ca1bf0ce43a2839e8fef1b743cb87f69dcb1a7c1584ec180da06620d8c1b11755346e3e0811a912714dc5da48818026066239ac5f928411c5603782668d233cdc79986f31e6913462478694870f0ad4156806f21bd0a0e021837483630a0c1e7828312ee25cc0428a5d081e06c41d88b930672480ca21871f084e505431f873f04b60e7a10ec193250d06c621c881d0ffe0e1c5a9841b050608944bb8973010a297439a840f043a0ce4901944306de1c7c0ae814b036201fc0468bb50d3e0ac4120825904b6432c015863f01ae13443bc80c507fe03bc21483090dba2f2a10ec439103a3fc41c38b5308360a0c112808514ba06c403f808d176a1a7c158941724e22f2a0d8c43910420e6441187c105060894135873503a60b2c1a381b11e32346c76082a7051e3dbc77886490ce208743f0907d0f7221e434a848f0a6e047408d8f63016e00dc2a284d501a906c61c38b53010a297439a840f0f2e4eec09881b102e2504c8b343878506021452e832b1c9625dc4b983b1288a2e4a141c38725922d4c20d808514ba2bf41dd8439103a208c3ff87f506622d4c52e8afd011625d44b88347078a46d414082830d22192438a879729111c564408e5d0eae1d7477393bf1dca1bfc36887150606224c15e879aa593021452e8afd077610e440e8ff1070e0f145c9841924e2021452e8afd077610e4410839910461f04045897712e61cd42079467179610b4a19948727ee2ef429892c902390e1e0428a5d15fa0eec21c946b291625dc4b98735288a2e4c20c88210732208c3e0881d101a021452e83bb0116103ca338bcb085a405ca198335290e4fdca1d8bbd0a62046c077916702e20e1c39593bf085a4feaa43c13102ba06c4a089486a8d7297457e83bb28d5522e3bd87971ce1522668982611dd1521e0b89166a90b10ac80b548381ba0bb2a31c6e128c552063a5819707414eee9fb93bb1779350667c82711a8151fe291811aa8c703e418454458672510c80c8777290150fe20c83b108691cd639a8abd24d7101c7f443e5901a1ffc0fa81f301de05c4180c30107ca0e1239acbcb0e6a39441e2926b0eea10b4a198085085a17e441481f303ea06649d6c31722e91cd639a8bcaa55f1e5c9d64735a4d61dd480c926b0eea10b4a198085085a0be42fc882903e607d40cc857b22ea1d0c9b183171cb638ec725837f0e6a19d452188a307761fcc126526ba55e0f3c1e283311cba49ac3cb54178bf210bca0b52af97964abc1128085081e1dd42fc842f03e640cca31943f06721d141ff944324060dbc9df839f05861c9438f86850c7e005c0b3543f881e4abc1128085085e17e40f9946303ea01cc59c9417288a06643a1943f1c9638ec72d837f1725518e19d812306dd50fe2fc842f282e07cc0b8943ea88b10e421b8407288950fe042943f14ba0ec45c95445941a0ec454c543f90420e64112808514ba2af4a1f807f011a0ac434f8bb4a87f06c46728137054e427c5e152af979617e421781f5255e0ce43a293bf204a0e7a957c33124d7220471d91b5a8c62e4a8d1c74d211d1fde3768e9c85a345a40eb4085810a10744b98977234610440a9943f165a1014a2583d1288a0ce4935836f0e461c7c10c82d116a6109412f87790c5646d2168c2b9255e1fdc1685445810a468ca1f8b2d02a60f442028b93083a10dca3f881ca87f0f448d18153287610444bb8973287e0ce4a22548186724064212877904bd50fe1e891a302a610449fb8bbd12ee25cc042877b17261e5c298943f044a0dbc1f983f9067652045a9832b1e6240a42a280d701ba1a7c12b802aa9034fdc5de853112ee25cc36e947f0f7a222437d86b505ea031c06b80dd023200ac077818303dd51fe7f8924d28062f1aa1fc15308224fdc5de853117260f4457e83af0a823d8aa01c18703894fe603f93f8a55f1ffc9b38241255d) (ReplayFast.packedGroup 6 0x10bc3ba91a501de0c1c15b83ff0a9a5062078c08516f21fdc4009417023a0b2c042840b12ee2d4c5d58b93083e10dc40e881f10461ffc40687d5111654049b28bc3177a52e409293bf0da204841e980f10ed21a3c34f88930df903c61e9840b083e10dc411888b0f82207c40483a9066e25d44b8870d0eb60d4c1aa8219026604ec158807f01522ed429b86fd02361e4c07880f5216d04865d5840b083e10dc40f88090faa207440687ff104a0ea419b897512e217e4217808514ba54948d281f307ca04d492a80c9019603bc0b8953506aa167ca36885b0c9e048437f8246824b10bc3ba90330bf21d4409283ff282a0b7416c9506824b17643ba854d024a13342e154b98bb2107c2fc842f0eea03b49b486d10e56216c0b8916701de0c1c15b83ff0a9a4c3c99e4801810a2de43fb840b07921d149df86d116a62eac20d8437103a1ffc40081852967459ca5c83a290032eac205841b086e20841cc87f70bf210bc042951514ba07cc09a94b28b4f11642a143e9860e201c40085a707d149ce3e09272aa8308a436182f0aa7f09043688304aa7b01240b2553b8e12154c1a247f78fee2bf2a9cc341073d54de1958255084a41129dbc41d276d1c2e25780ac8aab1554385553590120cdca8a8350aa6715c42b9872108d954ae2a18e88a9d310ac31886370dce53a28a5d14b05554abe215832b057e095491c833f2a5641123fbc7f7255e0472a98c34307fd54be31886370dcd54b6010801301cd54aea519410aa5313142e15527aa022f0aa92c40b03ae04d452e5523880e10daa90c6d12a2553962f594e4a8fb101ca3e47f796a61fdc5e54353866e0ea41a9551f88063fa2559c139156554761d48b92aa3717dc89547d9880e1f629c6d38d06091f6606787d926c954661db916924a952e607794b8aa2b54545bc55178422084c156551594ba0edc5d547d98a621f62a89c4c70a3e1452a88c22701c20bc2a87c04101cd53e60bb90d6a9b30cfc1d054b984820c129fcc5290a1d1f0e3e18438a6ff1cac98ac3c9073d354e2a08d52a5bf0ab496f82b2a5c703b418b91a4a34710a48d14c198cfa18fa60bcc1718320fa2955c427297133f6a1e81188ff74aac3fd9314870b1a7c15942bba9b21f5a08ecb2d17562af467e8afd29f210340e6897512e202145bc93f917260cdc1d4841926fe207440f8823101a1f543e092e303ae168c0988135026604ec40b8a5d05720aec1e98529023a046403f8059038e1e840b887f1070a216c33a824ea7f310340428b7907921d149fc8439086e0edc20d8a5d16a6061496c53f9881a02145bc881f10461f543e081d7026204d452e8185038e4fe48b354f997561034a7c550d867e43aaa85c317065d15362a7854d06894dfe20c937ea4230c6c90852df808a4b7a86bc4210e5e435c92647a5826604ec3d2528f8e8a4a3a184c2ed0cbe0c22a84c65904790c2e18591808613011411e430586120f7c18255078eaa1d4489f84650ccd203e407885aaa0b1c8438e92bcaa07195439455018816173c09e81da824b1cec89f834508ca04942ba54ff808605928eac17d0689408602991d486a710c48108352a9fb01ac08154c5a98a2d7c1da8b80a98b0eac1d78b64a7a7004c00d80aa8e371c8431f47178046005407346198e36186438b53bd883a49c295ec6e327792206152888101d1404e007816699d30dcc0278370854b006400780e88363010495e408599d206c49e9897312ee2cb42948bab054a526c04285f9234a1b4418b80ef1c9e15049278cfd157a404c08c544b885653f29e9cce9085606c45968bab080a3fa45e585f91052512ca6293d3172553160d88b2d175633a42028fe91796469407785f9105214a40428a5d12ee25cc20c83b126fe398c41185410f824fcc67e8118a8972eac0428a5d03622cb457e94c507763394a4680ab1aa2010c67e8411289548662089218a9fb5244080806d03dd53ee2d781f52977449c0e553d384aa437a90cc15324324afa152cce905f206c41a3879729760ccc14682a505460a5c1358e491d3233b471c91bb0c9200cc9e954f99fd22f2aa7bc421115953d616280d922a553ce20c8430a0271ef4453883d202553c62a594ef88b2417212ec19304b953b63cb8f18a9d7196c36353b7a76e1e0aa74c21504260c82a68c36f29a208eaa73c65f0d8d5396397878484bf0ce4391871f04bd1ce63bc8738915b1b6c29488aca9c7152ca70c5d908b215baa6fc62b0d8d4f7e0c9818f00554f2e8438079063d4e6e2ec8ff2a17b1ddc9ef5087864a0c7c6cdc68504cd33a69cd83c503624e6c85e8d9b27360f3c9e54ce18bb2421a66fcce919c209c466f54dd885e509aa6dc00f02054f2ea6291b5279548460609210a98b531452e4d9ba73606c404283cd065a366aa17c171285d4b962ee841125c951e6208815d28f152de7f294b1880a10da9cdc1b1296e2d4c1978b2d17560ae4042841b080a10dc52e881d0ffe17e4217939b29622e4a9cdc74521be423c120939aa9b30e640d953f3a74a10442ee91c310ba1b3c9f954b796a65364a5b53f3a7e64e2aa6cd2f31795535e38681310abd53561d88e64a903109ca4054d38bd64a56397924d0a9205dc94a54c78e4a176ca635219a9a248641b754d186de198c1b954cf8d963952a66c427073d532e03d8198a993108c07c86e10bda)) (q (ReplayFast.packedGroup 6 0x172c2e48ab093cb17244fa49a3934627941008a9e9347082c10189a2a98b53144da820114c953161058203132d52269df842f22ba07ca9eec40f27b9520e2e585c7156951de1f9812ea81f0124a07544d84260aaa9ebcf951f4e126c69453c19c560b3c73451ab8cba11a2777c65d27ad3afe203840514f93aae0388045015d3a8e022944086c30d849e04d198eea0ce48d54cf7962227749778a9499e706e40f94cef99ee3464679827104fa33ba68cccf704fe09d46774cf399e609dc7514cf799ee3464136827919dd3466777826f1a3133de75f8eab04e633daa23d447289a09c413e8d00a89b33d413b8ea8a88f3b3c699826f1dfd49b62fd926d1bfe26840fe898aa7c3393c9f08ce29dbf511c76c8edf04fe33eaa23d4471a1a09d4683544784ee09cc78754218c5a155aa00c1870b294ffe1368e28a7f7033c53b53d5880a24529e3c411275740cc9ff83fea5af210c301518185fe3cda81fcd6b059e3ac2815c5c90b8e2ee2807c3bb076226ca29ac405138912960468535094940363d684389ee300649ea48e7840e239a38dc71d0e353d8e9c4902d29611fee06986bd0ff537c682f81ca9aef176c96b4caf8bb6079a536c3c904aa460491c490184520ffa078c0f11e790bf61e7944c848f089ca4142358bb615c2078c2fd24fa0bf421785f901e21dd411a8e7b201e07cc97194170826091c4bb8900928b03740a881e092034b8c21785f903e646940769369128a37c4114423585fa10bc2fc80f10eea08d4a4a81f3048e0e5e21793ab064e0662123c4130252048c89781e0846b403c17e4229872e3dc2090c419048d03c617e8caf01e237fc48093d11aee08a453685f91cf603b48d2906b26d21a0421781f3292a1cec090801127b608d495e412182fa1a048be9411207e432c05d91390c4640340904235846a3d8c67887590d36453ca4481ca9ec708d49e1804128020bc2114cd7701e24f444808dff05fa17e473d80ed234a41ac2179369195e0f4c39d8f6305560acc114869f257a150c29494271a1342a46844f6381e237fc6bb80a90a864f1a6bbc2fd25c60cc46578d771be34da407686810bf210bca4a91a5081e08949fd4d7781e20bf497183311bfe0f4c480842f0bf207cc0be8e7b01da46948359369195e1dd48158f71225e251416f8df105621a7c3a985430a523b346bb834b1b0e34be0868d2e9aef35dc0868d149be30bf407880ed26d24b8c6ff8901066232bc8d285f91cf641ac21781f302fa3dc44a282df20560f4c05481b90a8614a47668f63069237c29e8c8ff03fe250a4a2c3d3085e1dd4819941507fe40fc89f82d9014651da480c90103fe2512078c0f11cb94f2600894daa78706f40f95381a7a63b0299ec04501554abe80f93d10b8503c6078826b05fa49f69718330a36b12fc2a1503fa8224cf2815ca8f03fe2d92807d2e3065d3dc60948706995f3c246574a6d95d607fc5364f09957a07fc5d547078e0e0d12657c0f104d64f0a17ec2fd179515362f680f90a9922b620e88ac85fb1dc49c082fd074e2eac0ff8205083a2af452e8f091fc6418c5de8bc30a6217347b8842b25ea15042f69271098e2f1c65788b10a921f1a7b8cb530dba0f2c1e98331236a49f2784c41d165a224e20292a085fb4e04a23897712e62eac0ff841d157a224c2949271115a22e441382fd1fc63dc4807854115fa3d8c78494c485fb25dc5968353080a470c2198b7907520ed45c98afd25f6508417e4893a7022eac0ff8abd083a2d4c36e88931fc62ef429880f924b13dc69c081ff065653a4a7693c91fc62404957852915323cc41d4902b151d3c2636d818525f63c24a768f49204a3ba481f83a29e131b6c18783171e120e8c7b8903f84ea1cac81f52af86560614a9b82fd04aa0e8c82092af0e7e1aaca8848858bba054444254b982fe5432437c86f2499508610b942091270cbc4495447a7022eac1028a5ca8430fb419f885d28213fde7fb8304a4c71c949315419831601ac0e453f7808207029c6c41327ed4e065e5808516f2547c5d550b984ee3ba285bc5db082603749c04d2b84e234aa618c42129c92ace09a8ab291271bb4871488581be078a1f2c33f07c9203e40e88019fe24ef23fbc2a51a81169e34390b88b3f0ae4a64454d8dc2544a29bd30305610f961e490ea87170eb41aa4353977a1af459640f181e22bf2183c3b72586495208ec541288d03c6078811d0656394217ec255078e4d9a078c0f115f9048611e82f081e32af40428b790fee17e40908e7b234a03bc08e80f108020b2c1e98bab167210dc40e881f0ffe1f54a8e93651c960b9416f82e71aa238ac734821f0c961f8444286bf28da2d4a090c0f108020fac1f687f705fa1fdc5c9812116a50bf68d280ef010a1d141e493bf073e1b441208bab16a654549c690b2848f0ea440740f58bb2140c2d3850081e32af45d580f116a6106c2038437103e1f549b28bbc81e303c40428b7881e32d4c5d582470fee03c42038b39086e207c3ea881d010a1ffca0b81cd1726549c6188e3b066e0bf407a42478fee2eac0788b53010a101c20d8437103a1ffc1838185078e1d1412343078bf210bc3ba9515292a07cc9808e4b0716508216ec65f0d89091e8b380ef048d0ade010801b0205091e9df953f074508663a1912a824b1d1484740f181e22af207ac5d90bf2) (q (ReplayFast.packedGroup 6 0x57160d68c1eab8722bc17c832eab83190c45555bf862e1bb25f4c02f00622fa2aded59917bd56eead78be4ab73566434782b329ce56c622795b10de632d233bc073092a19dc02e887710fa1bbc85891430f6a44cc23d8021241e0dec2bd819b03312d1e36d8b46a9471dd4a514c878de6321a98cc02f0c864c62adbc4dd08a5539e3bc94e6ab6b1de4ad9c77526b156c664e8c91196e1a0cac255af8ef21bcc5f194e785c6539a907c4a1241d56b6659849b17bd56ae5ef8c9d092a3242ad4cc9d09263242ad3c4af2241567e2dd83f703e5567661b8069185d566614c8c72ab0b1de43bb8211088e199431f55838cde19c462e535d996a4c8c6565287a40e14ec90950858cc255ea80bcf7127b53bc635e89f49c4f191c24990fe86b70d6c914489f99be09f413b8e26857704dc15d8ea0912b07fc9b247d18dba1f423f2c6510fc9088e01d864f0445204e2079017282a1baa408c06d0086227a2c7c7550b1e5674acb82911e091876ac28fa28b1f1d543a991932b3a163c135848f0cf63e2c7e786172b0a34f47d180352b064574712837d1e7a426499d8ed48b1f56743aa959f0b1e3c1414a90852b31163e3aa959f0b1e5664ace8617854e3cf22c7c7550ea656947e78813091e4574712959d04d6464c30c867b26ba34f476a81a70422481c83f85590c2e0d346fd8485088e1cf42c795a70c7d185e1be83bf1022187437786169027464c3aa848f22ba38941be959d04d618641a5864f26ba3bc423785590c3a4a1c1df461d9026204444a86ef0c39569e26685689de300b40288ef1213156963aa8cbcab47163c92e559fab3e56741539596ab3f568c3aa91d71b265674acf95a11e0a1d543a98fcf2b3a464c02e802f04d65694049810d1d295696017826b0f6641f48fc8ed505363cf2ad1c7551a79567e3aa959f232556861488f3cab3f34f40d78e94ab3b123cacdc6190cf61a82acccd3d1f4612647d84ef19a7a06b46fd4cf99de209cc1368cf89bfb0d241a58dfcab0b34f424a8f8aa7d7133428051eb80d602b2861c2e1239d22a617093ea912f12e445447198cee430a30ec7190c3a47aa30cd2cb112e18643aa8fa28c331d543ac8f6d0eaa1d4c7e787550cb21a7430c92cb0cf61a6c32b8f8b2b0a1f743778f3d1daa00fc059833103360be484c922b06f61c54782559185f248aaac2c7550ea61d6432c86570c323e2cac28ed5007e3c648fc8f38ab0b1d5432c86570d3a18647c5833305964d3c76a52cb8cae1d547c587551a7a1d543ac869b25963db430c869d0cb21d4c01a84951daa560c7e7909906f65642970c4751a45464e3ac87551ed937961a78de48c331d543ac869b0cb21864ac28f6d1daa09b4970804323263c12970c6570ea61d547c58fcf0ab637ea8acce2b1c7a09bc67246198eaa1d4c3ac92e10cae19643208618912f1a6c8ac46199daa3e2c7e78f6d007e0d2c30c88970445565e3aa8f3ca5c31a743aa8f3d05960cca965c69b17321a7434d8af30eaa1d4c3ac869b0cb21a7496583b51ed94b2e5b58f6d15e60ebc5c3872b0e961d1419c8bb325c22edca2185eb0776107481392caa5c30dd419c8a53176e04c4a2192e1083a3afc556941b24be2ed2a0dcfd70406506aacac7d510c63f6aac9c5d5255156467d1915d105e38941be8f04ab1f175430852d7a5ae4a6aac6c26d19fd562e2de85b30add56262db860c9d6b09e475a536b8bce4daaac3c5d90add1f963f2845693e314cc29c89f0ab0b3db476a82791a79404e00d9012ab0712540d38fa322ba3892ac0c5d324a155fe35e8accaafb225c30c455f8b8e178c2af916b0bfd55ee2e98ff2a727103c1129392a627004400780a51be11ab698986c50ef21ab2a7cc33729f155e621585f9234a07cc0be9410aaef1bec4458866aaeb0ea4219478d885a1e32ab9c67d090955c6980899eaadf102c0ed50df878a437aa5cc3d3272d4d7e13e935ea73f1c949cf43c7878e52e294ec3cd253950e60a49438a75f0b1c9d752578846495aab6c5d327094c2e01d930aa613102c9844555868615523f4c0690fd12cd62108b3483bb101c0ee52798bce49e43004b3d883a106c20c8b3caad7347424e8d32a303369c8c08edc8f7706343dd55698e9e1da29d8c3d1276107768b481dca3c7051c8f1554d8cae5532ab3c8630c055596345863e9ddf13ec7775563a0da164aab0c27d04de3bf2aa2d5431a3a5514699448b8c42122a96bd2d7116d4dae9b58602a4f349e4430555f87e60fac1b8555d8bce107471f555b8c0a55667018438aaaf049c0b3554984225522473c20b11cd50ae20782ef28560bcaaaaccf106c231d45ea827718ad554e20e87d0a9a303041ff4def8b9626aa6c0cdef03aa360219dc0130676053ca68519d8a9e4672aa8cce31ca609dc71d554f89423de2a0ed41d03c95536026846eaa97101c0ee5543aa863e0424a8f98aa9308541775547aa863474aa2c4931a45550e24d84a11ee52e6e2e485c7173554d67868d0b04f23ac28f1c55323c5549e32a865906e1549632b846ea7c3171c5d04aaf8b9617242e38aaea15321542c14d09a7c234248548111199154763ae8376aa2b1044a24837306e20844a0e550d8bba13f2a83c21104260ac2a76c4191cf109a634488a504d15136108944ca33b0cec8ce51e38676478a98fc621263d53968e78576a9b7) (ReplayFast.packedGroup 6 0x3aaa116cc6d045a191c14f920b18f508b614f803110f220b463b934117de00e49a584d505ed016e3b787790eea21ec996887b00b631d43ba95bf1265016e43d8af11816016c27f82f7045a11cc01886f918c209dc5f182dd0ced2bc602d84ff05ee1be463b49a98ef20ff41fb87750dce1bb4342831e9267141c603487b8a0a32da364c7790cbe1b2216ec04500d612ec057422d80b608b427f877910f60b7464a487b80b608b4646887b0df2324a43dc65900b608b464687790eee084437a8c970cf2528c31f476f80b632b226dc06b03ed08b602d822d1959136601c95b685ef1de416e422d80b613fc17b84d909b61dbc11648518a0a330a3b7c0310cb21dbc9a091cd18ed1dbe32c87790d8a2fda38cc5bb07ee20440f946778a0e3022116c03100b611cc14f822c85ef00c402d84ff12160a7c57884730ef21ddc10884bb0cb224ca116c4bb15e5016e14f80310cee2fec60689a91922320c65d805b04fe09d45ef8c5f18e61a2481a82f7196e1434602405b990632ec5e786450cde1dbc8cd887910ee21f441686ef21621ed4116805b183e2f7c38c8c5f00de1a2443d87790eea1b9c65b850d180a0c3c639471980d220c4128871918560dec2bd935a88a709fc579405b8cde00d489d805b2652114c2a485e9098e17344284c0d8cee32ec65c875119792fee33b8cbb0eae32f23d1c50b103119de64889a90f462fec01885bb07ee07d475185bb07ee07d40f98031196e2f7c8128c5f04ee19dc71349a9935232ca450c39f04e642b23d1cbfb135211cc14f80310eea32cc6488cb7097e01144508da119721bfc8208c01047a307c1a387a29143191c14f87790eea320c450914518bd228603488a098171de43ba831129412fc65f88be29803013c8ff4bff997e539c63a4bfb935232cc3798cb529ce31ca4d4c65913521a5c3ba87790dce32dc10887770c7e1b6c5fd4bfd84e643225fdc77512f92fc6a738bd4935314fc4548c7292671a5c31f436d8ef21b1214fc9a906da561433d867f006240841a3848f240e24cc4f5829f19762f7c61f8c8318be06bc446436d92660db4ad548a9806217042da94e71152140a27fc0310b8216d427f934109f92fb664e8bdf093232b24f5c5b50b7e4dea4d4c9a912660db4ad68c9e93530db44998bdf093632724c8cdff24da26444f581fb13512f6e331907e979b1414605493387ee24cc03585bb12a301b40fb49338062011424780ae8d9b3274659849726b90db6247803106da3aac36646f18ada31d2331c0310b8216d49a290c30a010db62d6866309461bc4ac28683196e199401886f306da4d1465a46f1ab6a325c3798c9529ce31b2366c66317ae56143418be5091e15b45f086f717b656143418be50062473c332856d17c20ff41f8934910ea56bc17946638b5a12841088663091e1b343bb8779089218fc3418be52b5e2f52366c0311d55198e2d684a1091e47940388bde8b5b32cc2b6c2110cb2074202dc05b034e483a27dc7790eee1124ab2439b8ef21dd48a2436d8ef231dc9a88c70850b1bdc63d403180620a14639429b8eee1dd4344839b0e9d08b62499198806300c414b8c72806308b40188cb2845b1a64108865903a20a6c11687790eee561431f8c6f0b760fdc3ba83fb0b7e324424a95a5073e31fc34f895912661cbc2c98950845b00c4acc8be105362f520e8c7790eee112460c4031806256f20e7c04b05c24392018c0312b321a3c1598c832b3e05c4135876f045a1104337805f09360db401a86471c4e22ac43c887710fa06bc41686ef216244ec229847b0b9a152426385e9039e16b43d48585219230ba0e7c1cf03a22f3410787a086db126c3378c5b09f632641b6849b00be19bc3ba887710fa1bbc85887b5049e459423d82f906f615ec3788c970a1a300403990e717e230d40d7922689f7432464484fa845b00c41168c9089f719c41b6d12d29ce3252116cc832b3e09ac32384a109f608b441688790d2a486cac181ed18c908b613584a10c8e08b43da887d2436317a116c26b19060db4250822d0ada318c8cc8c148adb0174ae2920e845b191c250913b0ab209acacf8c8309f60844027812318be0174907819b035e05ac1168c370ef217042dd85b50892169c65d44fb8942191c336869510ee1bbc8648c5e86db1284323803504d61de43bb866309f619b434a887910ee21f441686ef0f6a44ec22990c90ab21354394822b044a0db43668c1518c206b498c809717da01648728bfe89f7198c25086470ef217043bb85bb0b6a084464e84490c7e169c334869510f221f441687b5227613ec2ac836d0e5113ee6328c2300ba06b490740319906566434782b32b7256f42b6959f0062048c1358c5f09f622bc321864529ce3312457c02f0936486c455887d03361ed43f490dd00e630122b6c0310ada570a27dcc832b321a3c15995bd09f622bc5fcc1af187d13eeac286430c8a2fec66282e109f64c7a457c26b1906566434782b32b7256f462f849b00be11ccac286692b3e228490d887710fa1bbc3da824f01320be407c88af0d020cbc17182e117ee1bcc5fc48af8d1a2ff46068073237900c662f95c509365614334826b0eea22bc0188c1e915f22ac45786430dbe0be437694e71985570e24d84732b0a19a433280530d1e56643bb8471240e1ca4260822506da13c45f48c5f2b86))))) (q (q (q (ReplayFast.packedGroup 6 0x10f4aa1848f0c5e16b424a861d1f12198c148933b1de63b0c5fe80330fd641f48fc85851f0d198e21e85ad092a111c78d461d887a111c224858f2a8516b62238449087a550c2c78447089210f4aa185ad0b0a3e7a2d6c4491f4210f42238f73006a18bcaa1848f04d63c94148933b1dee3b1c27f8bfc8b4f1d8430e456d807e1f9221ec449088e10f4aa385851a6510f622492e112da18bc2248d391a4615b431a844d0b4e34ec2c985f50dce34dc37f86730c9a10f436d88bd0daa21c22d3c4470892551c2c78d328b0b1d6c30e44b38bea12ca2b6c4471a3913d627b82e901d113662ec85dd0052005c0b3890712ca23cc09b8c11088e37142248dc70baa25dc4b685e30a92073445d848f0b8a10f429284771b9217fc2af84f309ea21843268dcf1a8e213440c84d90d4a161441586ff0f35159e7ed85619a36219a284c6350c5e1b9c36d8c448a0f17cc2e1450588961134304860b0b8513fe7ff91f889b710ac0f944b38892113499a4455819e4922229c449088e1a7c05484be871f1f5c425855c87131a7c05542dd8eea17c480f429f80824fb20a0c1d503560502142cf3b0afe385213fc38f0711024e0828092845b06f476041a79b4e342c0848e50816313bc32d84690ace158435686090a79025601f8454806300c404a8cac80b740843929206806300c402d902101621c94018805b204202c41b38c83242e481c90984b50966129c27884ef17be32cc64e8cb517d2571413f95c0816300c402d9021239e02c43328c010b6a16fc2b9928724264e343ba879707a2264462440b180b602c490384b31966016c0589207096612d4ac281a717e21da434082dc834f016c058921309e213bc90384a7096656140d3827f197232745fa8645005e2fe445541a7990a08b43b440b19906016c05884a7096612d41f8803120420fec1b9814f02b656141428c73218632cc5ef827f0d12287c0d38cb9193a317c5fa8c2b0c8a22ba142c05b016212cc43d40b18062016c81083f107f60dcc0ad9585268e02c46598285213e00c4059829f08a6016cac286810062473c9a383fd07e2199443a95bb05e50b763798be4850b32cc642909f045b1a0464340b18062016c81083f107f60dcc0ad80b32b0a0a7c64183fb07ee19ec33f839f17be02c45718a1b07622b9a058c67f04e6317a04ac0b10062016c04a95850d021a1c16e822d268a0a12116c8511941025604a822d01621a3c43d805a88fb11f42c94095845a025402d8665006216d42df8da10d910bde3078796845b146402d92130cc631ca058c09500b602c425b803105ba32fc9a28c7481630254369851900b600c48108053240e2f6c1168c6f05ee056c058806b1352141a17bc3f107f61c941b9422d80b6481c83f8095006219942df8da111410256116809505ee1bc463742f7845a0254637805b2b0a1a0c142422d812a0b7402d8031268a32842b695b1197d025616e851900b656140188473012a2f6c9a288510cf2130204ac77900b6111c3bb8665012a4304ac2867f050a0bda04acbd509b6017c16e805b2b0a00c4810829f0eea31dc62b934117de00bc1168c75050a16b404a87b10dde5644376422d8cf208b226dc2dd0062043c63b934117dd0b7627f850505ba00c402d91cf0d6a0ff41f884db05e614242d389a88a1300c402d91cf0d6a0ff41f884db05e6142428385a78062016c8108053088e0fec2df82110b4d1426369850919451b4e018805b09563aaa284c4db0d6a00c402d91cf07fa0fc4179805b0ede12ac018902100a6111c1fd85bf0422142460185a780d602ec055908922fa503c09745058062016c27f9585204215b433c8505096e481c059815b13d5141e2838bcc89b713fc28c805b2b0a2f6c26d84b70ada19e4282cbd90a0a2f9226dc5a70062016c81085190cc6484c5ed958507e216ec1fb83fb0da61304931909f0e921d1c99e938109b521ee018909f2041169e02d85190cc6484c01890210cca111c3bc85c10b7616d410885a710f513fe02d95850df213fc37a8c750cf231ea27fc07f0a32016cac28bdb0dea22a4260868309fd22a633c8cb6914330048ad487ba13e1b4e02d866500a600c42da85bf24111b2660085728b5b01fc1fe83f72aaa522a27fc6f90dea330217bc505198108b62828c7a80b7016c17b856d18de0bdc02d856d045a146427f87790eea1b2465086f50da50bde116805b0b5a327c17b86f9194116b62d6887b11420bdc3bc95b319850bde116851909fe0bda450c6f7045921ee2d6822d0a3213fc65f86c918e916b665986f904590b7637c8be0845b016c656887b045a16b464f82dd17c116b62b68bd909721dba116c87b195a016c2d68c9f045a1d84654422d80b6228434b805b1902196411687790eee084431f88d118de196402d8c8b006222a48e6890b09ba2fca468c03104221ddc3bc86590c7e016c645827318de31744549049239a300c5f984dd020a2342450c29f0062228499d8c6e914332041fb83fb0cf619fc65388a118b916b643d85ac926701b49a1487b90f6016c64e487b90f656d465b487b995a1bcc116476f808a00c42dd83f72882254405742dd80620b72116c05b045a3284a738c6e8da74cb4651422d8ada2ffc3bc877526b208b4a738cb48cef1b4c3cd422d842208b433b84fb0cbe31da33bc03118ae09dc5f882dd895e) (ReplayFast.packedGroup 6 0x17424d8033094232ec64e8c912b6a32dc01d8773049e448c60282f9185601cc197908121b500ee3f5907d21561bcc16593531969000e2dd85bf120e0a8c0cd81bd037e0cc4199859705f20b2c3f487eb0fde41f43e690ab0002000c01d8c23181e0e0c0bc47e9a456093c032917b184d19de00b82710ce216ec1fb87750d2a21e443b907d0dde2f340fa81f300e6367c5f3930b17a2048c0dd87e917b256d48908be50c6219dc4858bd700a250425e6c271006646ec3c98b4785f24252578cc5f051a16ec1fb81f503e601d4187933692fb1d744bb496592ca32ca17bc2f7197925de01886490c8a31524b6cbdf094632b217bc5bb0b6a1dd417b44f78ab213da33bc03f20fa08844168095041a10fc3ba870f0cee2eda4b2c761197925360188c57189a09bc5ea490b8dbe2d1a483c2a3016522f686390769003010c03681b901591fee09390230c2f0fac0f2450b8a4e3f620ecc13703b111361fc83ef06dd112633d92cb0d4108d62bf8e76802f1fec4a6861712fa241c11a8016804b149c71f401f884e06141e191f6802f185c45e8449004a25dc226896d12ca39dc45e8017089a242c30b801f0b8e15247478c3d1876142c8db4617804a185c4bb47a39002218211ac23511791df62f587710a92171c2fe88611fe221343c0877d0b020f843d14ae78a72556a571d4b1104a210c50dc5390c0925f600b897d083a179c4f8c4070b9639e24f5c403076e10d24d4c74b10f525be2f3853312bf13749b048bd917a1fea3c5c5f10f1522f600b88bd12fa005c2fd801f0f2e525a45ec02512ee22f44a649598116046a4abc5e726c125462068ea0927b3c4475a8d0e923f3414137827d1e0d20e681d883904da340a487c5c709b9242e2f385e312dd23ce36d8f4491cf03bc97348d9859e3caa468c4230dc203e492948c18062314a41cced904e23c3a3fdc02512ed1e764218e008dab07f436a93088c6b3f8c2a0462f883610da26cd5770c0912ce90d8c890499114e7bf8d20888f10343fd40298d7a20e200fc6350c5e1b9c0128977002f2534460802909661e7421785f908a617ec0f9817112ae005c26c8540802f18bc224801f002e111c8bc83890979230622988bd91ce0824460487b87924b62229c4530c2f253410588d88897112c0764453929a00a44ab8453096625b42f18617120e101c2e58e79083222f230bc7750c2e17e443d46178c2e114c259896d129a257c48785e3270e21b4413936f117b4a3c49e48bb8a5a27c23e7cea1026e1f3a457ce03086922a621783269143172c10088a690f7177480f48518bb215da15dc1770575212e213818523ed20ae39293a08f3b1dd4a55423582aa08d2226c449089a1e72183c1fb060d08d6223844d04691f9621792f48faf0ce421493768f6310bc9ed479d8bee50023a4d02d03b51bc61e7822506e91b5682786048d4b544c41e87d28cc7519c8ac463d876a10e231cc42921bd18761e881532805142639585058bce4a6a26ec79d0bf9112e3aa93be81cf039c6ac42dd854208f2083c107199604246a24107821a041c66840258896443c22595930049039e687810d1add009631c853f0972005c22582dd004a039c3ba88d90a0a14246ae84dd12bd142600b802501ce14248d2801f004a040c9718d748a13236400f8025021a041c669810325c6344a26ec0cf120d0b762eb82dc889718d431786e70c721a3c01484dd0a32112c4ab897d12be12e42f686db11b2198c352863d0a121872352cbe50a09198e74e8d430c7b042437e95130c4f206c447444b89ba18d431786e70052112c22685d50a76256436d85f3196e170a26ed0ef12fa1b6c22386350c5e1b9c3138017004a1b144af851d1f6a3df426e8d8521da039a31cc02912ae112422384bb129a14ec46c85190c7225f420e895f098e1b6c92980ef01f243c4215891e8c730b7400f80250bae182c48391a501da07fc8df8e5c8c3b141474e46178052255a142c2851e4916162f7859489ff1bac08186df01f236a227bc4d508ad10f62f9809b8bae1842014c447087a198c31c80290b0a0a9c30e40298136198c21e86170051026e331843d00520aa414a82a1054e18e413584470eb61d5478d8f0d1d623b7479c8f3b007e01a427f809a805300a42238639091e13dc2498dab0c6a18bc223863d0dce14347c2463d8a7e150c2ea82dc805300a427bc63d091e1a947e1436d8ea203b2014c01f004a040c31c84930c7a111c247836d1f0a0c74014436d86da111c31c84930de63e0a279c42b25e90db624784f309ee0db2364c5af03c913ce36a86c909e6198c21e848f0896113437887490b851dbe3cb8e948e9317cc2a146f18c6a189c1f883fd006232cc36382a705d91b5631c848f0892111c24995a9088e150c2828f8a8c7b112422395a919650db6313836d0c791b2631a86270d8918f62a2850524c118e622484471ee6198c21e86c91f2a12747cc82a71e4900a631e86350c5e189c014801f002e18e401285430a7e040c37385d5063651c2369c37f21311b262248c9d091e3e8c352c5050a85198e00b801f091e02bc21e461d9e4e124478d45858b0a3de42498fa68b0b125c2488f80887b123c31786270892111c21e95430b0a1a822d6d16b0ab9169e01991f88b0b111c224843d2a8616142d3843d0892111c7aa84951e9d161613584470892)) (q (ReplayFast.packedGroup 6 0x4d9c05640098ce215642478459113200248cf48999cbe38b444c8dc49223077c6aa49098426005400e8211004616d41f88c2d185e31040f293e50c9219c40dc84d5015a123c128904b2b3a12ac61a464b9cb2008c00a8395003a00046ad80e517ca39b419782111c6e311c10a8217084a0ffc0ef8dd3069224aa1cac3c9000d092e6278e4a800f0ccc72840018c6e18a41088001000e092c19686c718c5092e1258007049b469400e80230205092e00380010c96008c21393db0b76178481984010496253c979891a849725e41098217083a10c440e8ff126fe1e02003c0010c96001c31b862904221b1c19983c92781001ea748425000218a410982150422001c63190470641001ea1e864b0002316c21282112782001c18b8394800f36641678da28003314c48483c9084e001c109864b1c7a08447158c530c6e18a410b837b073e0e7412587dd0dde44cc730915d0d8e0002125c03721561e4c3278e670ea639b2003c2110c9638ac1098e3d18a6242431b8629042e0dec17c842521d60e7c00387eb20fa087c3638e68800f44cc126824b1cc219c4003915d1cce12c4672469581523b92325cc5512290006488848f121218dc318821304220dec3a2869f12321ba436e8e9b1c6a391c74b864b0ce2000434a4c5598aa109c10a8c59042e31741ff4c639caa31861678e2898bb0334481841111de24ac1db894898b718dc31486c698b318dc3148211185a1b1c1678c4298ab0e9c109821726cd314e728826b0665313e109821127fe38ea626c51d24cd312e56291a4989319f48b04c3d84aa427261bc0d1019e29fa613cef113891f1608d87c50c05308e2e9845920aa16f42b84c2185121c5260dc15b2af5306621590f08d4b1a949b24c158bd2148c609c4750a2d1ec62fc87b0982310ac6034c058f2a3012607c1f5292a2592606c5e317e5302e2a981910b2d30262b9932b0add000643c887720fa1bbc855800122c9301e2f990f1002e07ca602c5d725810e061c0837d1dcd300e70b837f1c1d2ffe07888d297fb029404f802a97f7191c02e8277243a483a5fcc0bb0092005a5fbc1f507d6079a3c7c7450f1d075e09a83b72586075a5fac077090d1aae35586830c7d024e85390a30e51016602c802f01252fce2e3860097e315242f1858297df17bc8bf4017802e3fd25f6c0172af12fa600b931297cf005ca0e4be5802e54525edc01727b92f6600b944897af005c6f84bd1802e4eaa5e7c017278d1c6e00b871a979b005c9ef4b6d802e45f212fc01704bd2d6600b92bc95e7005ca824af1802e4fca56cc017249d2b1600b941092db005ca224965802e4e0a45ec017227d21d600b927e8e7f005c39f4719802e4c1a366c01720bd19de00b90608cb7005c865463f802e18fa015c01700550e6e83b862b09a50b7602282dc82f3011c23540b18cda19ac6634095806230b2001c09502f202c433b800300620fc41fd8c531906192413d839b193a43fc43c907d214a307c8c18371197225948fc8ad900662f7c1478c72812b05e4058867700063244837803118a6320c13d86490eee32748ee90ff068e259443c882d20fa02548fd934f0ab21ca432d86bd19690e6e83780b082f302c433b81790cee02c4837868f193a56b436686f3073632da0bcd06f2b5102c633b868f000632f4018871902f20ac4578896d18be320c45e8bdf00620ff42e083f10b7616d41fd85bf0942314c65c8c910cc2460c058887506de307c65a82f526e20d241678ac4917b00c434782b117be00c41fd83f10e1a0dc438c849b18a63274019896523f222f43ee915d0dde20c46154af18cee1a3c001803102f20ac4579871980622bc438c8c4e95e300c413d8275189525f6a1a80b290230ea4a7943bda48616520bcc677000632f40bc88c1077a567a3f4d0f501e90ef601883fb07e220041b787191906317c60f90a506921f743f186ef102a0ef41bf875119750ef662f8c8307ee0fec8998c9d22ba0e7c1df83bd13a6081461f41798062314c33b80032b3e1c6434785b50eea16fc6418c5f12ca19c43b4915d193a01a48ee8c91008e05e40dc8573183e4a248528cb50fba1bbc12786f305f21bb465b471984f609c462c4677800632f46598c730fd20a9c3ad88110e3219da4b2cc83069632e2408ccb3197a31cc3f482a70eaa000c3ad881107f600c41f88371118222f61fd83f7073e320c62f88bd1975204601883fb07e20dc415383fd0b820fdc2da867f03621c5499986a105ea0e8432b88110a0619dc65a890b96da1af458647e98fd22f7a45ec26d26391fa60188c53196631cc65e80030fd20a4445e890b0eaa32ec3aa8cb907f60fdc1cf803107e20dc46418c5f06960dfc5ac490b99661d6c65e48bd996631cc65e80030fd209ac45e95ab17da475c3ad80330b8216ec2da85bf190632e464e8c3f26e247e402f81af021a4c6a45eccb318e632f400187e90d3a1ddc33e877911791fa60188c530fd216ec1fb827904de316482481f48fd31d6c01883fb07e20dc46418cb906962b723b9c03118d631341a58c7c8cef00c433b8c4f18aa0d34609467798420d2c1a78c1a85ef00c46268bef059e31da14ac67f052a1c520bcc06d0159000e0018964807701c499c83d31a81000e6398cbd05ee23044be875d0eae2bc433882710cee00ec0018bde807709c4338803107e2) (ReplayFast.packedGroup 6 0x1e3c49c84191ec6563c4ad402791fa009c1d388c702ce103c4bc896911de24542f58941076224e417d872b083a52dc3c048c7920625e44b486310c76497c3a789390e5e23540ff8e92804f240c01388c7119b07fc46a48c791fa0f44318863b24be1d3c737893912d21cbc4bc402791fa240c318863b004e1d3c1e288bf11fa059c2078915120623f40b3840f002a008c48480cd11a922fe0fd81ff117d009e47e8903080e007401382fb033223340fd88c711ea238c475842b249a30cc46f48cd91fa009c00e82fb033224e44b4897911de1cbc70648c78be607ca17dc213078a0bec1d148c5a65e10e244cc1712261225e105850a873b526474f438184d618a41098015003a085c1088023112e066c1e99517289a1a7c44c8347276211bc4628be52abe0dd40dc839d118e565c1c048c7802a008c07288f911f6231ca3d8912918b084c108875b0ea63ba475c8f191e963c841bf8651007e47d244cc89707a6545c34f8213042e23f446288990eb62372462c7550b1e39745ff820b1199226647e889707a6545ca268213118a06e41d18381118e24dc1058898918b23f444b83d32a2e1a7c4768797182e3944492893f1252082c462492584223c546ec8eaf069e24aa47dc8c703fe23e2476c9250ecd237672e8ee91e322ffc7a5820b06fe4d9c463489798ba313c1e788fd132239744768c5d11fa237444b8e5891db1d6c3ae9516912f317447e88dd004e00540b28dc1112e15641088e2904d60d3cabe930a91bb23ec46e820311d931866318c611ab1317600a801d004631741e7951717ca1d6c79e4c6198c2353a632c7611cb9317647e8e5111de08244b94c178426085c2149314924f34f4712819f1bf523de2f7860c91d304e460b48e18eea10bc8194897912e2384474489791ee225c4934c03883639e2492c2112326163c4928dfd1d710e0662e8381180638421c0c38307023b6262ecf170702385a62dc4b10b2531563aa839e91ff3abc683826f1db1238662a88e091f723fc10481fd11f523fe47f81fb1285315609e88dc90d321a468b81ab19b521a643481a91bcd254e4a981a3035236f24a9ccdb033a337238bc6370c52085410887170d8a0bd247ec1171291225e09a88fc85f7084c00e8027042e53340cc411785f6045c00a802711de24ac44b8165120604d44a985d3255225e4a9786db1ba1254e17d8027022e00540b28952912f175c954889692a724ac08b88ef12c204e46e542fb85f6254c4a4892b0bae4aa41db840312f2107462e4c339fca42ca4a9c2fb128325240fd8902925f0fc40f2480f9426170a17dc8ef022f045c17d843d12050bee3ca82fb129224ac4bc8403083a203c94848979256547c4bc4117912e1e544bc811724d6252244fc5d524c913fe44f8cdf1c8a09bc7194117912e1e5417d811711aa07fc491894f0be6497c498870d066e24bc215833109fd24be97a81f3128205c486b489785f62354309889703fe252244bc6310c52084c1088e391c9209c41378e991cba225c67642fb921a045e08b894907a6235431b863124be31bc4958939123a100c1d48337083210cc40e82fb1206175c95489790dd21b747b342fb923a084c00e8023039a07fc6198e3d102e0bec0818d9c859b18dc3148fe308261b14aa4411792920f4c31b86290d8e045c92f9115042224ac48a893908320ea419b8f111d5e10cc6338c69059a42d244cc2130422000472e8e4b1c7638a43ad87551cb24c8472d411792920f4c46a821304220cbc6328795125e0ac4054800300fe445410a82170be6497c2158c1907fe4bd40f980ef082a4d6c2eb90ed03c6146406381170f7a1f047f88823113210742198c55127f0ea449c492f865e18dc31486c707a6005410a8217054e1a7c0e481cb000605c462d842b1832061c86983ff0a7e03bc28c841503be05542378503098a254a44cc92f113224fc20c843292a7254c4b4945312c131961e98c6b054e3192635c3d30c5218ec63544ff923618dc318801d004613fa637c3d306565134a7480a918db1e549634c6b8eda55b43944c6583964e1462dc015004e316a62ed2a9254225e262dc5d30bae05b262cc3d3015d31569de892e98a7174c9544c4f8426005400e82112296545a623c79511513106318801d211930d61e4869f0ed130be2e9860c91ef04dc09c88f6985b02340db49118a76183244cc94f075224fa386c3ab076a24c20c6c18d2141169e20581fb2a3112ce2558592872b207485942198bea08620b3c015004e085c108837106de1c940b340098a76184a000c213002a007410b821100460dec000800704d60e54004870d0b4e109c1ce889917ca0dd407281b91a963534056864f091e353c153832f1aae0be433884b2913324ac00a8023042200041ca8009122203940038899084e085c109839f0e1a03a448c93970e8a1e5a48cc53b21d924466a5834b1aa122662d38395113124260728d508b4f00241ca80070422084c15582b104d6085c1bd869f065e1094875839f22ba39947218e77042244cc3f5907d1c62169c6734009884e0022325c015004603948e080e88013192c0008015004600240728d548013084c1ca8217073a0e7c003826b000218a400a8215003a18ec011837b0ea6541c4848bcf07fe1ca42ed891103c603a444c821304223a2c0048e429133084c10b8015003a))) (q (q (ReplayFast.packedGroup 6 0x52024b2c41d24e221044b24a6d8a3a494a427c92b109e160a4bcc84f12e721242ae49658bda110422186db27f1115621f8443112a174422a49618db614a4929495ba77a1b6c92d49118baa24424a7c5d520d125261be8ef6865317dc93441b781160ee40db430b84aa0f242128a6d06160ca24a1c0f90836149c10585e5108a38fc28583d9256221824a0c62903ed234627190f72135059e0b385a111a124e682787909263209c7e9492b888611143e34929865648e248fc5f30e1a07ca48ec4ef23551fee3fd85c2922b1014aae490d9f3a15fc71149039206345c1378ebc920709b41398cf491fb00740b2816b01ae32ba47cc04f2a1123be15f832887e70fcc81b48e5a4e214a481e4001800231ba3ccc0010f31238e0008bf891c300045fe46ab80021aaa46ac001182123260008c069187000462548bf8002303a00bc001002d22f60008bec90eb00045f441d1800207423e8c001129d1cfe00092ae8e3700045eb471980021c6a386c00117991ba60008b6c84bf000412f46cd80022d6233bc00115e5192e0008af08c7f00044b0462980022b12155c0011251092e0008964842f000445e421380021cfa108c0010e31045e00086cc80cb000433b402b800221d2013c0010c7d0076000802a802b019489a40018422007400a821300020aac13586e9004e045c05588be822f092c0138213042e192c1cf81170c51192e0138629084e045a314c0011e19092e00082130556084441c87550dd1009e000864b04963c3401383eb0002084c15582110c9620e437482170e19092e01389490c960aac000840f0c52092a013c6e91292009c470470d98aa1c32325c3d10fa118a632586288fa31ba41558001042608443e888bf8ec233c23e8c1bd11fa1ba48988796822f0aac08b893107662392374c0011e7918ee201955c859b1d0c9df42ab9292243416682aa8703108c7fe42cd80020b341c046318bae4472155c2ab00023942155c629121a0004109821112823e3c46488e5128617cc31882ad055623f431b875b0ea64da4a7488be8c6f557c67983748c633e3c48a462991f2230a229d32f086d009e47e92cf004d10c669084531f6612846984315842a1d6467c9192849b3c1476a826f1a79085648f8d051d5a09dc76b416788461f4208bc3af0776238a011c5271d11000646a8949022e093421680011206059c0ff84070b9614e48d285f9062e423c2f287451c7e106449c40019292045c3ba824d085a235400a8215003a008c5e7903312561004209831512e614e41058001127210641d48433104a210c3024315822e1dd4126842d042a008c00e8015179e23f2126c24d022f252446a86370c6218a431d821712f231c4218891d0dd21b744778c451d3a0c545ed81170f2d23be4778948886325e44a486370c62084c10a832b0856243437385290bda1b6c9de8329116a03bc3d5888b189a1bf44ad868f1fc610c447cc02711f131c64a488d527aa25244bc8fe911df082c102897302ce23bc967811692374694077900c91c323843cb48bf8c6e18c4375891b003a008c07688bf020636e22f8c42d0be1192e20881530c964afa632cc652aa131be2ed86771fe531ae41795628f33040407f802b179a0f9208fc2b3008a0ab2030c11f00c21e62364c6c903e531a61a7856c98bb01cc62e4c6780fa425a631c6651801317608181eb29a1313e03582a72389310605f84e71441163e3b3858f0ed90d9e1b391e8987b004c0078198982f5654a8048d991b235a212fc3c504bd23ae29388ea981707f49ba403b895e00ea0ecc5cf03b12ffe1d694f897cf16dc916428b80620a2a47bc5d311ed06361e5818c9267010c4994ad98bee302a4b6c1fb29591f5e1e287d6912b101c44a4223869e088a3c7c7950f1d0b7632c82dc89f7084c27d46b38d821aca4b4d495281525868e18ad891033dc4440425f884a097a4a7c41117cd04862018120927f00c48f649378846518a494c3c512d924962118ff8924717e4a44436180620d82490c53904161812422c41b0b3a168428a8807108a0f649d448d3a762473c41548af915e1802461c8c3004e080c4694789885a0ffa18ace8f062a1e24a97491592860f3c47e43159cba18dc31883150dd5244e2e881dc92131f54431850a91f710642f28e3e91f34f441058f8e91eb101ca0d48ed8a4e3aca475c0f91141237e3ea8863270d1e4620593648e1b1c3449183af124117c62f88790919b3f74a3241d7880e075a45fc91b0dba253a3e8c5390fa11c5e2e58fda8863084c1088e471c6a09c474b43278dba495c1218ff682cf25cc013c4310e2e009c48188fd02ce0fac45f81fb080e0c9c3ca88cc864f0c9c46648bf8e2e23ba218c717120622fc47583a71206101c47e83c51272106421888fd0e2e009c481881f0faa237c2e9872524a22fbc62090d291d7009c48184070e86233438b88bf1205237e4b094ad11dd1c5e38b80270c6e18c410988fd07a2063462392f5030e10ac374891d12f224e436e8e6b1c120df472348cd9fd225e238bc8fd07a2240c0ff80270bde18c410892f5030e4be41f5842b2abe072438b87510b32165c2d895a721a51c5e01385ef0c6e18a430885d50e2e309c362832f1e8d0bee9df831722cd009e48188cd11fa009c17d840f11c1237636f8806918f0f0461e42fb804e24542f889030f2a) (ReplayFast.packedGroup 6 0x48c83840e3885a1dd415f93b306564e34071841306b60bd431290bd009e08f21adc41301c64e341ff835b05e92f762eb8be897a3103c9c980b586620bca030c0b500c11e9605a87a4801b02d40064857816a215a30fc0b50c3d1e6e05a879a8f4302d43d04871816a21c257dc2c10e192bce209895c95e30234a3f497b8baa14ec93b4979855202ca4bac41112b90c1e1838bc692d70edcaac49218c5253d2183c9fd060e296c5d3896b179210bc3ba8539040a17944b98b511242180c4ba886d080610144138b7516523f4c80c8b90924327f45d3830714b608142e38bc112f22094421892092f32e9c52d8439076e4e945ba49758c0638fc4368419104e2e4421c874507760edc57d88c716e925ce36f894292d7081438b8fe90b8e1724201840517822eec5ba93a3165125960d68fd6914350cc80c8198860f27f46ff8a5b174e2ae42e584070a7255741838bc916ea1dd42fc842f22624694a4a80ef11422ca4207896516a20afc07f82ab12cf30f45e849658a72172c20385e5120921062a6884124ad059e293816692c710ac60c81f302fa18a24aec5d7246e0794024893a92ab1074449494b882248dc2eb938b02ba24ec9f18881230d24ee213891f017643c2496c6e10a36496248bc41d1fce4d82465c2bf2a6e48e436880ef189904a609488ca920b106c71f48cb80f2066238bc5250db6554a180c80d0ffe1064121830089bf1a1c48240b58e2e02d41f184de816b02d44a58407122e10da38bc8251086245c05a87171195137e48b80b51196172c0e685e509bd24ae39294e2922f232c05a82031295241682d81ed11e301dc8b348db8e8e1cf401348d7830e08621e3c0a3078e027400e424b83be057c0b088e3049601dc19448878bee08440fb484f8e4a4fd22d6c62903e9137e49585252acd11fe06c80df003911562ed81950422019457944459246164a220c3d31fa910fe21d83eb25e90f6e2fb93a50a96176c1ed8ff303ca15c40f1872107d60fc4230809303e602fc10843db8bee152c0a6815f02c24c34108801d08fe0ca20b0c5f70a96176c0f881f517ee08441fb9162816b02d44b584450882232c2f38905129623c4104816112ba172442783db125a0e9c1d88ac512750586104841d0bce1dec21f896309be04c40b084551259137e2ee942912a910fe2ee820915e210fa22ac3b713d620744108ff1073214140d9872b02e2546a222c94b0882232c2f38905016a11544b5844509be258c2e383db074e500a26fd1191aee4e948318dcb1d2a43e44968e310eba0d2473244458bce04c40aa8963087f10fc22285c70b5a2fca22ac8cb0416235a221c54b2621110605a897b129611544ba896b0e86235c29c892110c220f49df86d10882110c2f2850e8917154c0c8814b232902d6482848b11b6115421f844511ae25744ba852f0bc6172405a813102aa258c2ae8849110d02d622a89750b92178c297843f088625944a5820b0bfe218c41b84df01a202d448b496588aa25d42e485e30a5e10fc22180c709be20dc443c863110d236e24588db108f055421d8885108d236e46585e312c6235c8e185c71fc624b448b840911b624ec4a58935841653b246dc5c70882110c97d80ef0a4e14443d58867110f17fc105894a908f4b741f680d928721ba400e83eb28b207ba2c1c42b0c5207ba245c8f1091624121edc44508861804423886107ba0f6c40c448b9196160c2458177129605c422088db126a44c4213896703de1074077888691b7082446d889911ad236e9d2892c91330edc573484f88060edc423c445088622bc1f083e3236d160e4658583040e235a2c1c8cb0bc6110422285830f52219429286048b3701948a444a98f2e03c2245c45512ea226421f859b191e22642cd85590af611042548c9b09162f744b98c3a895322642cd83e111b617ac2208847109e12a44b28cb092e7171c21f84450882068c0d4897917e125962e3843f088a1bdc93c8783035225cc458484f8882326a423cc9b09562f722cdc5c70bd61dc421f84450886259442788470aba06748db448b80e2122c2cd48db8b8e22642f58771087e111446d8c1112ca213c4238c0e982310fc6478cab088230442538c9a9823236c44c85c70bd615ec21f84450882326c8af819d246a30a246dc8990b8e17ac2ff88611876259244cc899119711544ba48999132081c46588da981f06742ae48cb8b8e08242f18441226205c45f887a910ca17f429388ca91331154222844112ea25ec2f18bf310c2213444c858292cb111422187710bd6206222ac4551295213e2228441109d25564aa897a92474694910892292b7045c00e84670ae125564aa852112b5233e00185c290a7214c2c34455919e11546368964919f1154467852118da236c4adc5ed0882110c4ad4c07890a121c310800f08d92ff6236958097f301ec83b4bed8d0e44825f4c41320ce035c0f280dd11a92f6e235846917af003c8f24bcf8a7e43b25e6d11b0b2a1d1c8904a21a26225a47b88a2096db011c03880ac92cb25944bd45cf8f2a03b222ac45511ad04860bb812088ab252c4b285cf0a7625744a585cf0a3211544bd8c0512092d662eb841320ce238c0f245cf8b9e43b448245cf8b9e235a579c4612609173e4a585cf21de25722e7c53108a90e3e2e78137071e25b2578c13102724e2c4964ac58672)) (q (ReplayFast.packedGroup 6 0x35c0f4463584321d0c2fa854b0b2601ec2ed94c7216e104c161814d11f90b0e20981e48047150401140b5816a1f9465840b599621d0c2fa93bf016a0d7c6428195212e0b0a1afcccb0b3102d66588413226232140f08cb10e864efc2fa842f0bf644c465686830c6a06546428ad90eea104c7f180b52362426c02891ef0ed20d6440940b58e862b649df842f0eea0d7c34f869b096202d431994090d8a23e49c7435f8986010c32d816b06c60ffc1af8768995b3214161ccad0b2502d6261904d0d36324c35586cd058602d2665d3bf2442459a663c6af198b030c2694cc38562484c25f4cc1876e10e265ec82510864e1a0c6c7bb20de0632562c3c5158932ee28d898c996f264c4f589d899630c9c3b7c5fb0edd32be2d891e6995b16c47f046c387f24e42360c6c30d82009a643cc87003932ae2e389f899535424653d021097d328e15f832b05d932861e7894a8ac315843024c9f88e2484c32b865d27b1326e0189412966b10742118b34990b035c6424c99844e015264bd09b008612fa649c6970d36009a4a0c42b128132462a88596991f0e6c2e14c8da61e1aca645c54b0e32236c644c4652b0d321e32d9152990b03741084247857e0cac1234c81884228fa63dc48d22da05aa123c413048d204620188108317062c63d4b9181ae2e42385c0710e1531fe1fa94950cb531f62fb842b03ea07cc0c88628921f0074a2a8757121d31ee0c0801c93ef146c4fb4c758cb60ffa487c01d11c24b52193c5f726020c9c2098fe3121e10ac15f81f503e603fc10880dd292607847f0804f0b6a0bd41ff923d245124b6211892c921f31d448789ed0412264a125c4130bb63f8412581e498ef035c06285b31fc131d64878c71840e31561058a4e98772104524490f864e3f8c61d8c4b0e564be4980890f0c3a03bc97a84170fca315450085e70f0222d445c8803104e31c44e489d31362090c370830498e3100c21983b518df0ea44d94c55939627bc49689e698770c9c1058c3a9897215c97c81870b322b6488d80770b62007405d8fe0988b01dc00e4c3b8fca2ebc7f18c23973a21045a1490f90ae4be40c385f707a6500c0e49419028a02a400e80bb1fc216c42ca92430b2d0c9e193842b25ea49b23cec207141d187e3d3861e864f0c9c93687e5030e243c105820115562a042f383d3039202a429c8957184622dc3ce8aa2921f49b40c387e5064e0f4c0e480a91346308c61d8203133626b448789a69877272c4f789e9121f179c4ab8533121d308e0c385f724d2490c8954327a60249b4a6287e525f203bc193820b04022aac54a8c2315010c9e936930125f203bc3f294c51876266c4cf8327135930ee93692f901de1f94a629301040627744e58c2313dd30a63708ff724ad308e12185e726c21b747fb448d8036003c0b541b7891a06da084cdb3021234da608c6db24a52fce29d845909791e6e3cd8876825304a418f4b9181ba0072270c6bd09c12dd639d86cc9213459c41dd4f50e191ff620285390b92034435e8b75270e1694270883b104e1ff44844b75880a218c43687f9104e242616a83df2961224e09c81b285ab034435e82d48e0b1b7c87d444d8e0a04ac2ab421d8782089419c91c7089a08749dd82c102960072364d1091b8517c62f280f90dbe3132223c42b057e104c42b840d0b0618a4374949d03e910360be81450d91050e5d389091652224c55c840d13fa07fc60889fd028624245948bc711262ae422385f116a1111e0ff844717e5224e4848b2902862f1c9678b75174e497c5c88419075230144498bc8981f1af437d48a78b960804a1e88a6978f24245948ba7080a2f1c4fe820b028630445e38b29181e4bac55c4c0f978e2e9c4b98b51080a082c2fc8e7b117a2e442f28885083200942e48bba97d3090c1824909974e24244fe8be91846303c5e48bdd24d62ae2611c1ff17ba2ae2607c1430be224225f4cba7121227f45a88be91792303c55c81ff080e30467f48bc8981f3f8c4208bba97d344c48d28b59157207fc5f48bf3ab262eea484c909178e27f429c8143174e2fcc1058fe31572172c203955d1792179471f8419128a2e425f9cbc713fa2e9c4b98b50921327f40a18bbb178e2e9c10585c912e62d445f98ab9121222525f9c857117a1c5c5e44bf18baa182429d88ce9783011c0e541139b0e356c0898ccc8be310b43ca92230be21b8c10b8619117a137c6368463014a12fa5d9c3eb284d0a7e14f90ce94b7160c2db8145232125160c2928f0e8a21ea42bc413128916ae3d0885685bf16ac91242d985b20b7c1ff494b844a0ac43ad8374908b18b431983818dd64efa0a1cba713fa0c1c52d88450702252c0a180ef1831050e4228bc11fd22f244bd878f17662e4457883b10832050a5e0c407080a2ae47f18b28908b08145d3438187022d445d3841b1296296c18389fd01f214a436f884517e22ae42038437103e208c3ea87c112da552c0ed8af117662f04063813118452fc67f193c487032d444fe8ba701f21b7c5f88bc90bda3fa41ec838097e31e54183494b94b627f45d3820517760c1c4a58ab928fa107420c8bc90f1e2e424a5c9fd060e296c5dd8ba717e22d441028bdd18322ca44a580ef01a22dd428f83b70f852fc61028be910822f225f4c7d91572106c8d2913116b22ca406894b124e6208a1adc1991102) (q (ReplayFast.packedGroup 6 0x49a2523c4f105e128b67868f3304ea3b72481c1cb236212fa1c5cecd071634541378eea871709e4ac6427392060e2c13c82731d51240e4818eec8e8f1d1c30c86a093bf3d741368efa929747f42c948bba222339a451c5af0b72140a3d7c621235d1e9e312862d0d411c9e8f885988bff51442c945459b963a442ad8e7288fb4904178445b8b9229521c5c9031a010e263aa84be86a312fc6548eef05dd0c9e853950285e716fca9d83fe84670b0463b4231866e04d41c541b7827206dc2ff4223827217fc1a887af10d902d668d8e9880470c9c74a802313da45c405a842d0eea1dec15f847d064e0b2c2bd940922ea1d0c36682330e462e7c34d94071d26116c2fd85390a823b347438e8306c61bfc3368dc90e66088c3d388a2816b02d401189ec816b17ec1c48231016a1f943cb4231846211f205ac5270bf602d423e8797290617d43ba8ccd081e0c9c98091a5085e44c4a0b93bf01de4f2462e942720060bcc19883cf129601fc2b3439d8f82219c28543898bf61e5c3f2854508fa17ec1ce87430eea11f420780b50bf615041c444bb881e406a011c72722e211f4a04802322ea1b341198327057e103c2fd91a5062e0bbc17693cf09751d362fd85252a55008e0118cb08e4f0c9c74a40238fca11f43a185f50eea008c2078327260246942179131277e3174a1382f306620f3c4c9835da9aa2782179c3f9081e0bb4179835706ba46b43b446c38a4a337a1cec39d0f2d177e2fd85410977149474043898bee469489893bf00e64f2466385df193e170c2c588bb071212ea2a2c3270a8919ce343867b098118ee3938c88888b152c2c9807b225508c62fb87250a96538c8ad85d92b0e217c0018569191a3412011c47d04620c9c2fd863b088a1e5c3398022888b10ac2fb854b0eea4694a198629088a11848ed463b88fa08c456280b5064e17ec1ce8b3d0f2e19cc31d84071c5e0c9c05a847d046217ec1ce87970ce6536c285467388fa1c9419385fb29c6149ca95463ba9b614e456085e70c76180a1cec5f70e4a152c207877504321d0c8d2842f277e164c3418c5d284e44e41fc86c317a108c61ce85270b960c9c28588670f8221b441388630faa3f5caa580c70ce610ac15f85f7080e172c23e840f064e2b144ef8c7d03ea08c407782ed062e10dc21c955d023645d420c81ad148d19ce193839d0b961794203847d158a19cc59e80248ce7172c285886d104e218c3ea8861107a179429384070e86351c9df86d10ce625b421b8943083228b2339c4371286106459b439d88fa103c3a6842b057e42f42fb8673016a0c9c2fd8ac52906142c436882718fa07d411880e105da0bd418783170d8210e48ba8747074e1e5c1ce8a9a8e9b02d44b98a868ce702d455783270a16218441e85e50a4e11f405a85fb0a821d343398cdc93bf10ac8f183d1030e39f431480ef02ae071c03f811a8ce750248d29175063a1b3472086410e46083c3398e868e9b142c430883d0e9a25cc38b8a888c7721847f8863a8e9b17943a191a5277e03bc4b986d12a262a0a31dcac112ae2a1a23ec47d0c7627b2288c5e5098e146c288463b93be1d342a580b508fa37bc19393110c7621b4413881113c1277e23e89d88e9b1d3419380b508fa26ac524886310da1f54413950110224c044ef4a49816a11f41938a419bde3f6a3a6c47d016a267419385e51bde18ec4308863107a1f547eb89d70a4a1c5c6a389da8c770c9c7ed447d9a8629042a5863b08fa02d419385270bca1d342e5850b10c2218c7f8883d0faa1e44ab79309026253c4524911b0e564c446a38b7f255a2da2520c32708fa18ec3a685cb0a16218c3ea950117411d3605a847d155114162fa85048c7711f45b345058e9a35148d1447d8a4e14146a180b5064e11f42e5850b10c621b43ea8827112a3f5c40881310c76152ca789311171118ee2e5850b10c61f54436882710224c24a808861107a17945208d470c7633e2520d301148111f66a180b516de17142fb948329b6152ca718c8d191611f438c4b6f864e02d4282850b10da209c4089301153514166a583270b96142c43187d51fae04c444a8861107a3fc42fb85e51a8602d46a681871a8e353c2a5912b29de1cac2828b6e9a9f172c28588630faa21847f893bd19f1351e8d280ef1a8d35362e5850b10da209c203930116c250fc51e46738af61dec3a191a5277e3a4c07786d10dfe145428b84cb0ce621c26a5c0b51521351e0c38743277e35162cc86d108e6145a6a1cb9f13da149405a8b9f064e27646a18def0bca180c431886d0faa209c7eb88110faa54046a2854b262227826a2c9d7031a277a6a1cdef133a1794301886d104e2044ab84d318b962aa2690c5cb0b8e2a8a68dc4931cfd341626782111a07546c645c747191533e65be8bc52a022b02676c5e725ad337e2a18e80979b061c2fb8bcc973f17ec2a18327173d33763cb8e88973f14e47404b69973e2da43c88aaa99a7011c89444458e8611122a2c5fb0a8933464d0950113a9220e20389aa8d7f220c35f4ccd8e861e5a231c463097d0d7e3a1835e990f321c06d801c93af4d344d3898f026a275a656c40312091e263ba82bf0f1131be6568c6f136132b61da83af13a523f628d89f491774f2464f84bc8c6b179462645458a8a22ec74040b59962104c05a85db216e086431a81550316) (ReplayFast.packedGroup 6 0x17242f182090c022184436882710c61f5441e85f10a5a4e5436a8899119629ba44cc89524aa276236ac6d5150e32b454846d5880e241436a45f190da209c2f88a9b10222a422f8c86d104e218c3ea840724aa50fc5b0457d8e4a1bc2297c5f9085e507c8d243dd93da081c29785fb07831504740425f8262057c0a681b302e22502112c1770f8907660e685491d42076409b83dc805315f4104898d1252089401485f107621ff458a40298afa0824494852f26da21b44139395005226341e0842511320ce4208873915ce0e9c5808a27058a52bc018825f06e12266112857d041224a44c68a97076e1ff458743c1844a15f4494852f26da21b4413898d078108962be8209125226341128ae707622e5a2f8c20915cd08962be8209125214bc9b6886d104e4e54014898d044a0aac10484d711322b7a112c029082615f4104892905a6050c297936d10da209c9ca8863109217244c685f1274a2c041128bc48be315f4494852f26da218441e898d152e0edc2f88b32952f15f41048ae71251282e2028403161d24a64c68a00878308245aa8cdf165d089619c83c1044a0dbca6b920291bf091c3148928915f106c5aa4029931a15f410482d3005214bc9b688630faa225446f88af12c22a7246fc7fd14fd22be0a1852f26da218c3ea8895041221b4413939514e21724430883d0bc6237c54488af152d237e494953701de5482014c98d158226342be82d311be00a42be82090b92178c30088630faa26346ad402984122aec0148b2a91bf172446f8bc90bc626b42038a0b08322e5a46fc8df179217242f188af05562d52457c339041218044368827272a106c560860110c61f5420784071fae22bc09883a706de089458048df8b92237c2f182090c02218c3ea89db261226b246fc2090b922ddc55d88df24a92a5e10485c908362a5c2f1860110da209c4f5952315252a5e5bb85a7157529e61fc83ef06e528ae57d91b8931b36842bec57d175d232e19588ca861726341854a2786720f04a3c870d21d5263636884d889af091c3cc892887bb15741ee84d68abf04e42af48fb90c23fc492689e08afb14b447d85e70b9215f247dc2d3028515f62fe886110c63fc441e84538ee2131c36d903924e2143c2be83e10f8d10d6397877c85a70b4c52a82d318e223ec104802308a617d48ba874319621b44292930117120ec420c94f3104a210c7ec85a1205610d42a59292886b32c421a881d104a20f44218fd90b3a143a4b0c3b115cd114e16988fb131a25840118cb108a640ac50585e7177d114e16988fb131a114a505c2091cf1114e2298961883a10645c54453931a23ec10482d308a6531c4b08023196210d44128843143627d24c6c02318e217ec3cb89a90a4a15041998f3092c30edc4c648fb85a62e72229ca0b05a6114c4d2802312c223ec9808a970832179429394db1c7d114e1698a0b11f64c042294a0b8bf6008c07582d311f62a844f38b17019a326c6a9445388a610645c44453880e172c229498d87622d6a4b0c405080e29e247dc1fd040e2692449ca27131a4ba450547c5875a224a169c2d3197617dc16988fb12c231c421581f50f8a17ec2a080230d7a1b2c9d68f2a92c30b4c2fb8c71085607d40779301098e28ac522896114bd28ae4c489950db6108492947c580461f124b0c42112c123ee2fd854100460b4c6cc47c59306082c512439d8d7a3562169c2d30412081c4f642d385a631c48ba86d1234a03bc2f28d57270d0b4e28d82d3041231c46d3839d0f8a1ff41ce87c5080a08242e488fb13c51f1610480230b924cbc515439d8412172495580ef0f8a367c068839d0231367e10485e5270e21b441389a9272a26fa3e2d2ab01de082401189c70bca1f144d48d9e9b4f0b4c6d0c5c904121c5a169c51b05a6081c01185fb0a821b2c6138fa885a7149416949a9832e26a2169c0230bf61b2c1698da09b4715047db4da180462c6a6cfc08b159d35662028f6307be35626cec04f055d36663658d511d09361612a82b09aef1074a584d69a4aa4e2458648dd8a5a179426388dc9abb03bc4964d5ba7122cba6acd38901a6530265dc52f1975237e2f288de9aaf218441e86348dab28c436a8b309aab1a14a124d518d7a28a261bcc37135a034c4e34a338db61b7c5194d4f8bca4e1a658c405163d326e2938cb0843b104c10e4301875e0c020ebc1fb03ad22ee43488ba8463102c118436b86d6326a3ecc1ff0fb1247e213891e9a9b008c0a14b6d89562db26a5c06b291924a615f8928918f10944634be78b7e2f9a049c6610125009610580249a8f07fca3e4d4584f642626a1c41b083a274268dc52713ed3456293898c99bb0ec466e49c381a6270a682cb0516761014a1f4cf99fa62c4a66fc41b2961337620394f296c704dc5b14ccd842207ca663c4052165329e10881f098e331c40118ca698e331c429380230bf60cbca534a2b94563f4c58a4cb18a36279a654c75d25bd329e2fd8541065e14946454195832a425a5fdc4a117f5327e15682b3008a02b2645c6cb184e3caa644c7570b2d2dbe5b7955098ef09f475c4c75994e085262ed43b243e198a383c70718e92f461a58de4973f4aac0cb831d07452dbe99e90ae96d316c42d78594966f09d476d4ac5a8a2561a557c54b1506292405640c585820312541c047008615c2524c06d00e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4265864321fe1afc43c41d98e4a076242ac41b05722372425c0291479063e0c7919c904b00a452f42c18582454a3d8c7250f47153c0a7915a8e77155ca9488be8dd7172c548453581f21f0a123c72f249a215480e421d848e082c4e78247041608744ec4381a26205f48d287e50bf21dd42ee88470f62030c2e185570c5a18cc39d8380843b091c105821d0a6a1e8c95f90110b5e509c2178a008a6b08741238203041614d44f286eb0f4627d480885af1cf6050c47d85e7252d1e8e105820313551bae30e92f91aba269229ac20b0406470c4d54247843a14d44ec821d048e14d629a8d4d07a207042f186eb139e26ac6f7840718051bae10985e312e62a1c59d84190d63172c20380248a6b2b7c29a86b1139e2c149758a868d63106c56f85351d7e10dc412884312e6290229ac3d10a69084e20783d1084e0ce44259443282a084a0e0c153257e4e2c06e80d70b5e1ba40f894fd038114d68e18153257e52ec8d245339086142a10ec21d060f08241058992843b08744c9821d12e628c2128c41d2509087610e89d9048f25cc598421d805208744e7841b0d6228041288d4d048e178c4f089f107623f4c0bb89ab10424e341cc901484a300a420d85fb0a6a10dc41288430dd626ac3d1830726da09442998abb19551e8ea638cab1fb51bae29a8437104a210c40f87d5138a254447a8c0b13f204c40a1872527351ac62f39361122e22dc2038535108626ac6a68c0d274627e210ec9730f461ac4123821c8d631e8c2fc89730a722c14453841115ce0ec41dd8b3b15a6346431c81250d62096c37548a7914e2a1a3d1c9730a722d543d1936c95bf17eca5e4abba73e27ca54bc50b13c529b6104820b130d24063ba842f01da4da48d289012261256e2ec895a946b3d0c85c8d12945744e4310904682ff05fca6c412f87da04ba513c719186924069088900944355ac6944a1780a211b250acd351f7609dc7804733a2a2451c394466d8cda1bfc39993249423400c0f94859987a4422399c8590e652816077870d22cd263619f814924e9260e2fb8ca692c30f2c8a04425884a009a4a1c1c911bf07b43b448998a42304a2d3c5d10b4d0e760fd839c90df2f3497c46d787861b5a3e4c7710a921f246184813883a21ba31ac0ef119510a60c381c8872b101c31a430186020ebc1ca41258852049236bc33924311ade0a381ca8d53014400b44c9885242748fb8d55211d051e0a3815700390af626486d70d6e0af43544479940a07fc4c144778a96174c2f98829183203fc63e806528ba166a17cca55149e11e452e847705f22264409842b146122668d2913116b2226217cc2f91252297c4208992902717cc87881f316b2237c40949298be644c4217878f188e405a46fc41d0a3a1b6c87880ef24b1232e26386db14d922fe2f492da9133283c0ff899288ef297423c8a55149e35444c9853103fe283c23b92a314bd11de3c78476902726540ff8a108faf17dc6664425884a09541e482132a711e263c483af14291e2650b83b514691b562e985728d4b287c1d78a448d0b0fbc16293e48be317c42424635aa020ed48b445f197ea17c2303ca09149604f451b45f18d0641bc19145df8bbe03440678a048bbf25fc069898287af0f5c352447988f229743c78a4f148a106452a89931a8e11dc50745c9882622fa23bc79501da311c2eb84768afb104c3c4447994be11e452e8a4f14aa15f48488a288afb264c5ee8841146111e652f8a4f24d6283a23bc5f9085e1dd451043dd8a8213021b5c789067e237a185c47708f216aa123c745277e18e4342833908521dd440940298bbe081c01489f483b3103c21383c506724a2c6748371282a510c1b58213145503ee392876c80530f74104830b05a600a41ee81d90286082407d82470afa1014a1f87fd13c115f61048cf8848f14942e4820904a2219c4458745277e1b449ca85f10a4a08244e28acd15ce231c37d83b7121503ee10480fb1a0a337c67c40fb84120dec3a293bf0da203ec31a8b0481f71724104825110ce222c430883d0ffe178c9ca852d189a181c26380fa83b30f7410485c905a60764412884304a2050a10ec96116750766169802907ba0764104821d0daa33042098789057e10bc3ba84391fa60eec5b08ae52866091c19586290af91b5626b82ab08720eec1db8adc86071c344a0421d84120c0c4e78ae71fa60edc59d821d16610c0e10486d5043a3f4c36f8302843b1dd43a2821d0fae18e46aa93be8dab106c4b98cb68607250c4f042518bc6180207dc0fb0a1e11d420d8e3f07b21bec181864304a118d628d85f18d7a1362185c5e5197907660ec83dd041200a42e482d31d7e17c455c85e30c0221b4413943f15361d149df86d10b9208243008ebf10da209ca1f8a9b10c220f428d8635120a4e540778a7d150e29bc35e830a8be307641ee802905a617c410485c91816218c3ea8ebf10da209ca1f93890a361b546b48b13160a18e412a939515991b5610485e30b9224122f8c2091a9e218c3ea9389165115f6217812922cd07661ee820900521dd42e482d30286178c300886310da1f5441385f1081e076415f91c70afa2a6c1d88ae7135515f62038895287e27820ecc1d9150e25cc4d541d98b92178c104860110da209c43188490faa218420381d91fae04c42969395120a2b4c2be8b4c8be3) (ReplayFast.packedGroup 6 0x10d20a3c347028e007a202c42111950f164f192ef15390f0e202802513f10f0605481c886f3179c20e86b086e74bac54a433d905e099c33f84c08677146421884c30a7226da0a3c42b01561dbc1e88945063e469407f8101028e0dd453c833b24661da43b687410f0e3084190829906650cee05583d10ede0c348d243258666421a18fc71f06790c3607f81010d6d062619c81850786062497d80ff028e0712163c1f5058a4382115c60310da209c43187d510c23fc4427822b159e49345634289971a49345e2425d8856513c94085ac84574bf45318a6514c229c421094b0842f30dc5df418f8b8e29620b1c745118d053e41787150d121662094c5dd0d9e1f42055c5fb015600a444383c081570d1c00f8129055602ac392842b029e058c3d8862882c71c9421585fb234a07d43cb85b729c21d320a7c5d908ce058c8298577187a523a094c12905a600a444381430bc6112c9d280aa825302ac9d280ab0e4a0d1c00f85fb02520ccc1e78379045504a60558725068e007c21585fb02520f141e787a310be160c31483251ee207d414480e50b6e16e4163863b0d8e03d2094c0ab0e4a0d1c00f842b0bf60c340948339031e09742c18629118600743cb82c5042e0c7c8368766825317ec055830d0bb21c941a3801f02520fbc0a7822b842e1e5c3d188c2829f0a24314854f029e1372094c347003e02ac2fd830d064a04a410b87970f62230a10bc74d0d3e03ea094c72508560cec2c18629118604a41158797280a085c3b243258e4a10ac2fb892b0f46000c31487ed19c10c36392885e815702ac014888705a617941928347003e0dcc20782ab0656353422d860310c221b47f8882709961dd4186433d8e460cf2265c4cb0d4a10e2225c02908b6180c43188371126177c6a892a486e702ac0148a4f005229544c987fd14510cf641286cd01d90c960558029110e17ec2a08f26863b41d48b042fd89323e62159c5b1250502ae0558e94851310ac9e581ee85073d0c63b8d1284571c24a0283f9067a41941924217aa4e5012055c347003e17ec05587970bf2469431c831d024902ae1a3801f22e21dd42fc91a5226218fc41488a101560f3c3b0881b06662dbc45340ab868e007c8b888250bf218fc2fd80ab042e1a7c3614217a2e20d1c00f85f90c7e20940559131234a03fc2fd822b062e0b349df8807187a005c17e8375042e0a649d7940d0d8508ae1a3801f104a469407f85f9105218fc898842b11ba08ac45f88c3002e2f641ba837305120fbc19087870aaa1b32115c347003e17e431f913111ba469415a82b304560c7463e93bf100e085c47593ae81570d1c00f8775226217e441488a1234a10ac40d8333114e168422594870dc623ec14180aa91f7198c62e91e11926502461e48a18856008c45048258e461c7c3a8882491d717eca0688ea85074cf414148eb8a86149472748dd879e0bf49ce80432005132e2658a50917f08ac14148a794de26f49758acc861b17e421581f5105244c407f830d238e259a443c52d1a29213e4d9924d137d04a61fc8128904b1b349df481b863a51cc9f347ed899e221a129c7ed04a5201e03d80c08efb0b148a9448b8856122c972862929ea221a123c24713111c2631286210e9d159e2e58a0e89bb53941ba44c98d3e0ad2252c8e3039110ee61394ce860b549c3b442658b8e2d3210ec4dd2499007e00f821d1685078642b8413081a39eca4a94dd18fe1c1c0f083ff277e454491442598a4e178c4af42138e120d120fec475094906b69e491ea803f007c10e8b66819720e48e48ede8183137c8d493be803f030410e81fd035a27b4207801f019610ec3f281430bc6149c55485cb0402180c43087ff02b61c943788b8304262bb2065c7e50286066c1e89379038227b49f085e31552080428588671116218441e87ff01f2149c5c186df0ace4b9c26c83050a2e1bf4065877c818306b40fe821d0991007e19c83c3030a007c68c936722ce03041328259020513262fc842f285a13244f648058a4e03e428a4241883e09022d0cedf10724f3499e453381de221a264caa911d62c6a120c2b90bca03e429390fb100e20142d08532835b07f42fc842f0eea087426483cf234a44c4a4a852f27b603bc15b93c9018606b40cc86391a32049412084110da20c1493688051086286c4f641ad80460b4c670832f0c96348493690031c96370452789ed035a159a264c1fd043a17e421783310992505c8d29131292a0adc9e4916f0332008c169864b24da2bb45b78c6523c2198a264c3c50e8a1322109c0f90dbe2fa20fec1fd043a084c5d7477d84865702109c2130efa27b2339c6730e9d1df610081668d7f210c40d8fed0bf9084e35f8aab134220940118213154a2a5492688b50f561df42a68aa08efb084c54a924d116a1eac39786e10a4e03e43be8c151546213c54f4825a5e629da35fcbaf0c3a2ea430e814302a64e2c2d78e7b0d7e104421d91c31736326c2fe46bf90c23fc49268b8283fb07f410e86be8acf149c07c85668d7f1afc5048a51131630ec4c58fe325e6289235fcbaf13da081c0b342c98b820b22265d24d147d07f60fe8029132608040b3882483fb132c5009257116e210c4c985cb03fa3f6a265c20102ce297c10085cb0a16219c44587c110c220f407c852711d613542f286df12b22bc428b851509b2)) (q (ReplayFast.packedGroup 6 0x8aa163c04b0bf60b1c197879705e71bb472e8f490406112c10086e113950b1e0a3824706f615ec2fd842b06be0bcc0c1817d0dd218a41628797064a52e41e9874d0b1e268a025c04b086906261e389a08293160c0a481c482b30044007815908ce21d438d854300824632025c14706f604a42fd81890f2e105402582150b06006c0a481c50a9e070c1e994ef015d0856215817d0dd218a438182c6809704a40a384150e421c7421585d90bf60044009800f02b2119c4ad8703296a16dc2de873907fe07d4363831909fa51442a1804b00821104649821514dd06260a3837b0af6091c0c4835f86be160c0a4854f22b50d7e215817d26b618a48ad85b703e906260a3824703120bce2c18149038506260a382470856062419b837b025205c40c1817d0dd218a4162877d064a07d41e985250b6e561c87c84f11d9a0bcc86b844b1cc50bce1a58fac848f05642338574831304a4548416788060dd20a3c18902ce1f9413281472846050c2f1902b164a2e841238b8c851304a488a820b1805051e0c481670fca0994144814716a246940778ba717762154594414785e6178c0c4816722624694144801f0b8e09940b880ef284610c429285c70bfa21b458f8b9d1712209c0a342f38bc606240b39131234a0a242e3826502e203bc2188b48851306240b387e50286178c2e385fb04ca44c40b891a50a8214942fe8861109a407439593bf062e0a2489881710b8e178c8d280ef08622e741058e4e851314942fd854119150996097838082cf10341bc828905e60d7c293820b0b42059c1328914881b0bcc5e2435f967e4bcc58c428986f20bcc0c484f302862c940978bb901a2131c293902b06be0a24458883709c10de64fc82f383120de4245845305e6050c0c492f925ea0fac9f185b101de4c0459a85e70b8e446c3958781116e210c2068897184510364e7892d13e90bce20685270bce171c2fe88611fe249341798e7b030a109c97d83cb0b5e4f8c1f6851b0a120e82179c2f31675103647e840c88a7122c1bc818909e6050c2f385c706be14942fe886110c63fc441e924d08a62e221afce7b030a0f2c1af85af02a24fdc0f1448b8312122c1bc451b8bce171c4af8b42891704bc2fd83c2881b179c2e3895f139d0f0e376832f0f2e438a097c885025e05f449086e8825f10ac2c181f3028a10342db812e86f32ebc1e1812914160de40a192f925ea03bc20b8a01041610dc41187c11a36046459780d1177d0de61e185e31a360de45008b2f177e4bec10580d111cd0f0e0c48baf0bca22142e3837906be2d5420d8a010252282c01243798b8e04a45058a01126a2e5a1afce7b030a296a179c5c71712146c4af8b9683130624592818913f24bac55a424788320f0a0c4c247031246940948379030e10bc3a182cd06be105488d92110e660bcc61a928e86f3062412391a502521054217894522ea1d0c90882f32235091e0ab824706f2050c2f18c0d10c61f54a80857686f32aa4123c2470b8e06240ab81430bc6303443187d506f2540420392ef003e04a44a28935160d0de60ab8143181a21b44138379003e100c3178a8686f3055c0a18c0d10da209c1bc8157102206244a28a9a86f3055c0a18c0d10da209c0c4812914e652c420c89451515091e0ab812913fa303443187d519a2055c4fe8c0d10da209c43187d506f2007ca80824686f3055c4fe8c0d10da209c43187d5031204a44d5950113822c8c4a289d28313122c0c485ad0aaa0de49758b188b5b06244fc45a182ce2c0a2aad2eb164d122e0c48aa303122adc4d38a7b02ae1074571418982ae171c0c48555182e122c2f38577825227549778b08891704a424587d510c6171c28589ee8aab06240ab8555003e54043ea8863027a171c2858d4311e915560c485c702ae15dc2d085c70252122c2aa87d5103e218c2858c0d028618f44d489be8aef171c2bb85a18bce168497695008b4310742f386b1025242444e045778b8e04a424587d5103e218c2aa8811152d155609489db25d62c3a245d50113b64df45874189831210d6560843514f90f1e2458aaa848f266466f899a8313171c27985e502ae18044308ff103122aa40ab8129048e100c1e38fe914fd0f1e0948157048e1794300886d104e35dc31e92fb01fe061453883c7200d091e5398a93048e245226ed24d1fca2042265d5010faa218c2e38fda891729dc9798a80886b26ac9798a868863146c26385fd10c220f4426851528c240721bac3a910250976980814282af055c100820313d906260c48a9a848f149c4ce4209933a082c54641579356082c55441478752331a094c14702ae04a42e58209274a1e746f7420982ae051c09485c714b2081c4fc4157868e007c12e81290b8a4044a41412982ae051c094802918aa055c0a381290052264a094d26d274a0d1c00f863f0252122c97285e10bf2006c08092f10286160c0b88209048e081c4f789dd252a27a2123c98b14a228fc2188a4a84130824105898f048e26520c4cab9249a2b020abc15723864afc80885af07a20d1c00f842b086a07d20abc3d1068e007c0c4831f234a22f40ab8375008a0c3212ec72511a64a7412e421d82ae02940e54189828e0d1c00f842b25ea062422581430a4a178c10e8cf70406082c4cf444b889626b410189ee889708041058aaa886b449c18644318a4e) (ReplayFast.packedGroup 6 0x11540ca41b781e6008c4f682d303c24f845d081fd0a4e0b3436887430af610bc3bd8a4f163604e42f2850b081213640db886310ce219457688090f82222c1cc89a909c21bf45c18337075a1f141118c2d06aa05c4167866d05f635ca0fec02313da4f8429382cd0da22d0c2f2850b01f209044308197107a14120a6c229087e037c0fe814d118507f642893990b7a150ca8640f382860784079850913da14e4527860510ce20d4181844f08b207f45cc430383c203cc2848303045227b429c8a4f0c0a219c3e0830b10ca0e6444585f90bf610fc35a86fb0da20e8c5c18575075a097a185c0c719f9038e2fc8775271a15f485b814d0c52242410980e309d2561a181c14303c2142407985db0bf227b429c85e30eea293c5a180f90dbe18142b086bf10c2219c046888f107a1f045cc845906e503ce0a193e10bc61804432839910ce222c430883d10c627b40f085f90a1214e428d8fe3174215244a38a4f1636157c0db81390e1e1c4457684ed098a133c28885390bc617e43a283a3022e21ec18186d1066a05c401686fb0a2a143c3cf86b901e60c2a28dc5090bba2e8452781390a724f842f1860110ce222c3e088631092218441e877517422d0c2a4855d089e0dca276c5e30a124f8430088650732219c44587c110c621245d08a4f0272157422784ed0a2308945c144ed8bba14e41d186d10df61ad428180df09d9078621785f9068e1dd4025844703c114260148a4e89fb3f8c01444ed818e0364502811889c3031c06f80d90a660462169c2d30046012a26fca4f132628a43ed8a30899704a451e44a582522a449758b0c86070cfc18143738dbe23b41b986fb018e131435a94510b85122e54d879117110ffe898817d0bf252548d287750a5e4f241ff8707108a094222dd4311179114e23f81e688974fec58b443fab1603d21f4c0f90e090b7e07c82b905be0fa2120cb8304822c6a0f1d10d2476078a21ac607081a2d8a218c487246a01dc0f7441f8dd207c2206c13502722a8a10dca77151a086c53243f98b52143a1e3c96b26e50f1631e8a1e878714b448243a38bf204921c4cba109962d9a1c0cb35168a107c5c24379830e070a1bac40325310dce2f28804819709ac065436d92a6372a1b5c5e911310d7e209836a822f0f2408b42d980620b621a2c1fb19b90d0e1058ae68677116c17c4213825a084a160c0db058100a60cd80288447171c111432584d631d218dc4ed11a106de2e381b68633325c0b542f38db62392164c6df1511051e2018146858f236476642c59de63e044188e1885073d3c7b4855b1bcd096e25281ca82ab082c3fe4147883255d208bc42d0e8a515a080d0f702d902f66a4834f1b0d012e29280bd009617ec2a0832f1e4d012e02581470202055445e92dd009a0b12080c1470096235c05e85250bf6150412d8101028e03fc08b8129082a012c21780c105060b1c05280a911c21ba41999439131a0d0c1fc947527e208a4366845f0ae90b1e08080ff022e10bc3ba81cb25fe526c230845f06360074a9886cc850704040a380ff022e012c14188bd008e0b162ba8229845219dc9df42838202051c07f8117017a012c09481cb2936542c365841501d624046848761184e4f5c4d18e8484b7469402540bd828e012c2fc842f04b6235c05e425ba5ba04bca1342298cee0db205ec52501790566a28905c817b056402580bd02521054898842f0eea08a439a4159809602f426f8158845717642b985750a9e119c4a0415982521054025842f0bf21dd40a385fb226217640c1817d0452052439c83ff0b7a0b1408b86e908ce15d43a994eb01ea13f402091b4817b012c0a18147025217ec11593bf082a10bc3ba8a2b065e454405e825122ce056415b93c9068a43d494783cb074603d412d84cd144d09460c291d4817b0ffc16480bd01e908ae02593bf028e19dc0c4c2471179056666585431e463cbc2bf8e12829317642e184cf12b5012e0a3804b028617dc0c3912b087e05640a4822b0312149ca6d872b0e9609420c4c22b028e012c0a1843f0402082c279818884a333b49b5842106e62c42115c15911fa05640a3804b028617dc0c3912b0e56152c2ca84730292179c97c80ef25ea13cc20b8781116a1eac28b86e10a2227320a4c1590096050c0a38d1b087e08ac2f2814914fd08ae0258143028e10fc50092eb158105660a3804b028617642fb81870a9616548958d030ef213342c441498b9604a44e38b21161e080449c8602809717ec02586cb0f2e05242a085391d12082c58d85391f6e1af429c8e8904162e720a4c5fb0f2e012c0a48c270d9617ec0ac852d1b45056612889e68293309c2fd87970d9627dc6d1404b828e211c115804b0bc6052416385cb02b20a0c2e592ef0e2e2c42141c71713b905661e28b148293012c1158203040227740c2844b028e17ec1e5815902920f0a115c22b00960a0c163c185028e17ec1e58159029252f2141ca9d14ea424454a422b8096051c22585fb0456082c54a83c7030a0f2c0ac8148845717ec4d0899f0a4a39ec97d83cb254616e40ac86b50fd108560f683888097012c2fd8797042a0cbc1794215828e10ac10a81f303de16dc08080ff022e256c0e181c529de004c62c42158252051c16384150bf61e5c02585cb06f6178c10a846702b20f4c0de93170ebe0ccc141833b298a))) (q (q (ReplayFast.packedGroup 6 0x50620e0c02502861f940dbc01f0951065600f8b2c830b007c5e5417f89e248520b7ca2102de3e9c24f8f8082df128caa7412f8826196c5c882ec805700940a1812f0e86215c7f181450bae44740158019003617bc308890f0a7d051600f817e825f00946258142804b04bc1e88153004a111c8e192bf085653ec808412f82de175c9c28025025e05bc0a287610bae00940c2868507a60ccc012857b0be610ac60c81f302a22f3c9e1831d037612fc0269070828b05bc5e7816f004a051405281518be6258a0a2c02502de072c0a881450c5230620c2c16f17ba00920b7c16f02ad03c600f80f082df007c0b7877b02ff12a44ff416f803e009404b89ff1796111c0978945117a469459686cb06a62ef42a08b93001e034429883a91b063cac7b091bd293500960b792cf004a2cc40bf816f180a4b3c01280f316fa4bcc586417f82de4b3c01289d882df007c5a9816f07a20704a2d801f238627fc5de8b2d0b3e2f2a0b7c02502af007c5bc414da30e07cc094c3eb27c502ae2eb85f320e22ecc0f24025804a02ac92f8c0516762d0c0b38b548157007c5a98025804a0d1c055925f180a43b428c81290806106c079832f0dda05340b392f3162505365978b970dbe0cdc63c82de81e743b42eb93850be6104c015906720c6215c06b80f30036060c20f88e118fe01dc0e483d30ec20cc41a8412987022ebc5c1924d116a200c3d5854d173a3f8c1f48b1a81e73f8c29f40ab803e00940558bcb01e62cb415c81290bba03e4492872b0e5e2e4c21381850796038c1d0817f28d60532094c01f004a02ac5e580f3165a167c5de40f3803e17ac3b88fe320c62ef45e185490b9a1534a6484c7107e0f9c3e340ab803e009404b8265177a007ca118b93075244c40b8842f0836100c1a3853108662074411880d1116216c39593bf0da2303c596841307fd025e00f8baa8097123c04b402593da008c92f8c0513c2059c500402393fe007e00f8157060e02aa00fc1570156082c10189ab0096111c00f81570156082c025802313fa080c09480251bde266c4ab896f1172059c4d18827133e0dd40c283cb07825312012c0250bf61e5c079412982ae02ac105804b040600942fd89ad13a23f8c29286ed0a821b7c7d540f3809600942fd8fe30a4a1bb42a0816e8157055c07989ed01562aa40ab81950096008c0a18fe320c640ac09482591685063e12a869f0562095c053870d07ca00720c4c0ff29e9055e012876e82ab0f243cc883b25b104a6223804a81c706148c440ab804a2eba014c4030c5d00960128775005202ac09485f9085e007c89891a5105250cc80c8629004606641e8831f286102ae01280ab02aa012c53680250156055402589d5040e28da055c209040608044ea402981c600a409480ab07a20c7c22d414d87da114a014c0250052053425289d8829b009401486eb02ae35342f185250c06218c43387d50f8205348d280ef13b22a441a189650235053601280291a9a178c0718157147a276454886b1083225145b04029804a055402584cb0052050c4ec80e322ea1d0c0ab802506860e9c1d88b9f16c100a60ab802502aa445c01480e30bba149402584cb26da21b4413843707c60f849ca943f10c215ec2fc877516c22b740a6811716e60cfc1a085c70e75055607180251fc6111c42540298052012c511898702aa28e20abc02516cd038e00f802581c600940cd815724da0f1a0abc0e3004a066c9368d3102ae038c5544157a6121f54431850b13d9009601280e302ad03ce10089ec804b03cc0c48403004a038c8d285250ace283c4c985e50a1638fc431886d08321f544138a452a0255bc21c83a314b20d3433b83171cb103ce0c785cb004a06244c98a3109be14e40798cac831f062401280e312fe25cc5034189949e00960c78189004a25142e5804b1a9a178c2fc80e30a4a180c431886d0faa209ca80956f102204c44f08b8d036e122a0c4c0250b96012c2018d4d0bc6149448289cf0d621064a118b3a804b012c6a684030bc6038c4d58973150e251454d8419004a520ca6d82290311063e0718347009634c46a685f9155227b4285838910c2218c433883d0faa1f04445956f0f2204c45ce818f168606de114822b048e060c0be8629190d063e2ec85270bf21dd407c86df06e60dac22c8b9881e7178c6a640e381e6078418380f303fa06dc0fe81e101c603cc0c78a2902aa295429c82191462053452283a90685053611485fb0e8a0e8c86686d10d9a11940a686b50ca61bec4488827274e1da210cc1fd12e603ca0c7c1e101e6063c10c81430e860b344b98a31118a0e9c1d48b9f148908660f0818f14b203cc0718a2902aa29542ee85390bf2100c3ba857b0bc630342a482891c7e21841a18a3107c20f8c20c83b51032291450f84c5022e170c1a0833f0aad07f60f080f3078e264a071c0f3043206dc10c81fd1a9a178c0f080f3068e088c4b98a310452038a111c53908060cec48280250c0628c420c886d148a209c26b83c4843307f40f085f901e6264c01483b7271a14949b6886510da0e64413825f13d6106c4e741fd83fa07840798d4d0bc63f8c2018029205629540128343078610641da8a31148a135c50f41fd83c213f44c941b7876e0d0a079c0f303c206564f68207149d03ce3ba85f901e61d0c16682d3036e338410c84cf0c36) (ReplayFast.packedGroup 6 0x150c2e28e4b070a23fc10283748b8b1d842f143e1823e0f0e1f083c28b733f8c17c4153988e054c01186bd010a4e2c2ee8097040a171417c41638712058c10c453d81a2148429e85b882a7311c3258152860b1c8c182464b8bea1af421794950c95054e0a98c4705f2008c86a80848d7f44ac2a5894a82a7311c0a986bd804615dc2ed44d799e2077426b41818a96111489581810291039e15782f119e2077413280e684cf0f2c1e982668987130c8d888de8d731cf464842038406381235bc1d512fd1ac62ea82f1250e1402283c5d50a0d1a9629682050c7d1a6e4dc89bf135e4b4c4da46899a4606bc7aa46859a0206bc7764677897e0bf429d91b08cdf034c4e242c98db60b22335c6db15f1023604680d08a47148c0684653982a0342115cf2d0ca608aa32dc6152239194e79686f70df23d1231fc6db0dbe274231ec6ed0a5a344231dc1cb11760be231cc1a91a6d18be71181a31a6d17de2fb8e5282df05bc26180d08a5714ac068461d8c3a3c2a30fce551ca61be4727461d8dee3c4a30dc03120fe481c2718ce0816b034405a8e7488eb11d40684605895a4cea301c1f90c0302140ab45c79fd20f1a206c42b20ea15f42f89121293d0f8e0cd840c81cb07d40f9896901ca238c49740e59ee230f40724091812203421e1c3c307520f8a260c70927f90bf626082fd01a10fa603d91a8826b07ec09a431f878e0fa42e3831e8bfb5514068445188a203422fdc0c3188917de72786f71cad1796a96953c81a32e6406885e5176d179e9e49440866b0cc45ee833281a310740688aad253e0cd22cec59d122d0cd6203841d0bce10da068c0d11fc617da068c5fb155a27cc5d8833503820be42f385310bfa2e1c213897512ba43c45b5841301de0edc58e80d10f8517f620e85e7253e3f4a2fdc41d13e6351c5d845f7a04e3fa42f3c3350bee17ec43785050a7e07842f345f78bee17ee4f9820514a517de0a180250bcf2ab40ff89f28bcb31b419a43278ece0c9c3b544098d7a14c437d43b98b6256221d0c3b316ad04de09b83bb07720f1a09bc36b076e0dca00fc01f07420f8c09e8408803f007c09b834c8bc70abc1ea45e188da421423545df80f2366c836878d256d176e04280228bb349bc12045cd8bae41c40f28d4100d643ca223c44704860cea2e5d13100e646921aac355078e101c1a643558806102c1aa41d383fe29f209ac19b03a604d436445c797fe10ca2d1c0850f220f1a2bbc7e51bfd0bf69eb82fd0aee348a2bed07520ed0ce635e8ab084573cfc37a8f4083bb55fc57b4163812e058c1dd8023011606dc294891a82c70814011411f812e06dc08f8157010a058c19c8205045615f436b8388823f06dc08f89450711047e2948097036e0edc102843910461f0408f8219287a256208fc529012e0edc10284391046222c0db83a30da21bf43478255079207743cc8317023d07768d281b6828f073420c814707520cdc0ee881d0b46205a2e2c0250c3a050a2dcc6cb06a63d822d4c5a917f916b64e581fb1335112e0ce8de8886b163c22580cd1541103621a840d151916a6ac080512af516866a091d88b3f19ac33786711df110fe102900c87c30ec41db843e8227044c1f090c519a90f860888d2e826f04dc1f0458f819e034453e4583880e07fc3a4862e88b31a7c22c84be831f0f240c74581a0da40948474577892e34ca2b3cecd2ac234ac67f42fd89460bf218ac31526d1158636f8b548abf3d9c0d28e228abb152c35645558dfe187a2a7c789221628da265c3eb28d10dde90983770cba132a1b6c95306da339c0cf8e048a9b188482d453987a205b2299c6db0dbe2d2a296c6db0dbe2d12293c5b323151496657911c861b054460c80a30619146e38694d900390c0e39783028a234acc219450b9de63e1417f8daa8a1334dc68082ff199d14162d890d289fb107460844ed8eaa316a274c0f1004513862ea938489bf1884a6f44d9965e1af45df43d787ae232a1b7c3fb00620dba26bcddd1caa06a468744cb80a211c2254c4b7008e11ba00fc01f15650be600f82f886a7007c1a94085803e0212252c01f1671122e00f897088b7007c5a94455803e2ef2229c01f1579111e00f8a98887f007c5af4433803e2e02216c01f1725106e00f8b948813007c52b43ff803e2f0a1f4c01f17490f9e00f8a4c87cb007c58543e3803e28ea1f0c01f16e10f1e00f8b64878b007c5bd43c3803e290a1d0c01f14190e2600f8a5c86eb007c50e4373803e2b6a1b5c01f15d50d5600f8aa686a3007c55f434d803e2a3a1a1c01f15fd0d0600f8af48677007c5424335803e2ed218fc01f17590c2e03593e8860f02eca8743038bd21e1445988b50f521eac1fc858085f717cc878930d11910b7e3bb8779004d0b4e80783b313b90a261218ee084cb099453080d114cd099606680cf1595097e34f869b04ae1e541988f3c84af1e5412b8259885a488a12bcb7525a109061f591d2846b007c5a081ff150908ae00f8f088447007c55f81ff1759086600f8afc8417175c9c542099aca07546eb420780ee46a2101c2351d2508064b084af0f7507f600f81c113fd078601281430bde177430892f9030e4bd427982b707d6078491b4129804a050c97c812925e907060128143038217bc2eb861100564be40c392f509e60adc1f5923727c6078623f8077254e)) (q (ReplayFast.packedGroup 6 0xf9e24f8f828787472491984c124610a260fd83bb05110e26311846509a50ce619c8a7c869b3f0c2518fb0822b3e2c7d8849f1a79038e2d785b1251900a604b84530e8a04d4011834d03fe04540ab8029103a1ffc8d293bf01c603bca9f4135826a047c0114135826a1dec30e84530046180c1db8096826b0d3422991a5012e44c40b1838902ae0f249e48134875b00bc455434d8bb6508c4c841b5811a06d215dc3c3078e0f9a0c2c991071206141a68603004506161ff842d08a60eb420582bb1d422f1c3e9801f1fe24acc0c240c1900e23c406046619b023a0a325c79b09a1002600484e889c31384274462f89c615a230eca5f09ff0e24ac982f885cb342c24a8f1a85b73ccc78d84931e4909fe0458bd319c60b8417282db04fe13fa303c0a929720f4c3b581c903da240a302d0d5004510ce3db804a878f0f0c21983ad078d0e861c583a115c20eb456b43a1a2160e822fdc041288117d66d58dad092636ba2f3c4750285178e04f8041286d17666c485c79af6124c6be45c5804a050a23dc0bf08f5169602684f1219d168e7e084931f1115de1e9809e8ae3174c2a592690bf6170a2b5c47506e9137636d8aee896709140288bc0891f11d4691447b89ce134a223c78726b10f1605d8c7d02050ef62f78ce0877302a404f4395877216121aac01507061cda1a8c00f08dd0c0e23a830282cb189c1ba412f8086048c03681b9025e059219dc5ef0ba618442a5957b0ae219843ae87510c7612cc19d42d1880e0b4219dc46d23062a0c31d43098bae00949258142851302443e742358cc6491467541bd8dde21dc26841678a763932079c599095e1492064c3f50612090204fc0c9037a027c8c381672881027e0de80c9046a050c04f80a5051203cc74a8757040612bc86981510baa416c19887af0c3d0a2607980c9037a1d843ac85f30c2232bc8b982818406050a122c2451d1509c623a8e76848b39dc2498e72848716c465792430b0908d611185ef043632242578504844717bc3098611095e517a10dc5ef0b2a4a9c2d8861084333e7c7d684911f0d085e2e99532827b17bc28283bd0a4903ce06481bd0be6461c0f983eb027a4b3c2eb80f303c24f8a09ec217019217cc0de813d03e610ac198821903fe0f445484219837a03242f981f3085608641e889c88433059c0de80c9230e17cca20894f219e03242f981bd230e51044a7925f03e610ac13083d10432242c4e989b10d960a2210bc1bd019217cc0f9842b0662059c0de80c9230e06fc2f99441129e433c92f81f3085609840f9842b22623ee42968ddf1ae23b8c0ea8a65152a090c5404167837a03242f981f308564f248c3413d837a03242f981f30856461c198813d279203240de91870be607cc1a391312882253c7dc90cf0432059c10b86db1ae1085e36588f3184e07fc2c78ab084131b2c6b28d5f1ade35b413881dc82cf1b2c26c82171add04f6064925f037a17cc0f9842b04c2461c89881bf02ce2bbc5c28aab168a090c1988dd7041204f402090cf17462274a20416781920d1c0de85f303e610ac8c385e7019206f42f981f30856461c0df894f014a433c19886db1f7208648e48eb702ce086a10cc3f507d617620b3c6db1f72377c0ea8d70822b047c22d40c98796025c0fe842d004608640de9131019207fc111811502ce050c97c84f301de08d42238c28822b008c0ff83d1069903260de9131004608641d3808508720d5440e87ff022a073406485c7078904560118085069a0d4426e814309e6111c49b833a819308641d380230872208c3fa87c1103a10640de81bf00fe0cdc1ca80f10ec21d743ab8e9305020e0c1228c250192205c05c8114850306fc1d3807f05023a441a78dca848b083c1c182451b76382c70387a50dfe191444d871281a3123c23d4099891e0262044c08901a1153e34980d089431284068408f811e0342290c52101a1127e24f80d0893b12740684087810e034224dc49b01a1126624c80d0892f125c0684495892a0342249c49301a1124624880d08947128c06840f397ba03ca2a1c61d1e1d146e44a85a2879b109c28d430d8c5e3a3a17dc3cd0619057e0af82fa85a709ac169454187c6181a28bc3d30d29144e33e860487032cf41c0444d8b1a11321b7c3f106dd12a632b84a8896317ac3e442df85be1cfa221c3bb076e0ec456a438b8f12153c50c42cd8bae41c4021900a83af45ecab9816e82a7195c50b401f988e007a067c60303ae033c22a401f812e008c00f85f50e86152c2c980f1088a054c2bd877b11ae0b3422186d1212e0f0c247838b0eba0f54a71826b05f214a42a082050872208c44586fd1d0e19b4749438b82a6007c46b809708860f0c2fa87430a96164c22282cd212e008c1c594ef0a5215047ae438b8a96164c341844507161c642b5930e8717425c01187690d3e23e4258907b0a52366c1c5821886eb145c2d28512803f025c01188a9085e0b340a992f5234a4c0489885cb01de0f0c00f837505f214a42a08205087e393c731807f062e1d840b79147279211c200fc153085e4bd404b9301078644c416691a526c603bc01188a90e8615ec3bd857702d2007c74984391b7e370c6e0881d041e19d43b0875d062e1ffc6e68dd3094a116c32286ff28da21c21bac19126020f0c9b180230d9e3f8c23f82112a16463c021804f1a12) (q (ReplayFast.packedGroup 6 0xa40928097022e001c1af8023274a077c1148745079230d41f0853c822f04940a28029000e077c27483a30f0e1b943718117084a0fb419f8154824b05148d28145023e00a42fc84270b92047c0a280292792008c9d2800703be17e43bd8427012e0cbc092861d0792451c5158205047e509c6308e4b076e0f9208fc4e90f2e008c08f81df0ef6435430e411f8046047c09c4155800e0f2496c81930d3a17740aa818908fe08bc0f4818f229a361209cc1450bb6077c27f809702720edc0ab41398bb6055c0ef814509fe025c21c8821073220743ff83a30da21d140f1800707920ffc22d8139036605c4a5941e383be13a409a879683bf13a4a11879682c711d47cc416188ea3c920afc01f036d05762af8e8e8297159490640e5a77a1b6c81e40d98eea17e42e1408b9e1a01963ab8284800f019404584811fc6001a032c08b03c2022c7f185dd00ca079442e923701b2235419688c9085e064431a85f301ca284c29d84f10ff611fc308814b230e01ec172414b80ee17f438886f480cb022c7f185f30bba0faca4a81f300ca037c86940658be60fac0f9841121e60fc40458fe30bba463c091856301ca14ec19a80650d9e030c3758ce109be453c38a4065811618d41f583ef21e610448c785f303e6048c2b180e50a765254081814b119201942c0832101fa057a0a5c5f3292a15f437a40e581161774869408b8116039401585d7025103960fe808b8116039424085da81cb058407283350c6a1c1417c40e5866a18d4045820b12ea10442eb80e504c605349f18c19256e1b2c38781dd1e69039604590ed066a18d417c80e503be081a072c20b06ca0d641b4815d02964e9420892370bae17cc5c88c7f1fd60ddc29f86110ec212fc185807b230d022e072808b02c30cd4728413788860e82045c16102c6039417c813703c60f5472581ef01163394889841328960cc20f7c2f9026e058407281e307aa51bc1a041e385f204dc0b0816301ca078c72581ef19ca022c15241ef9a964bc4a4641e3884e05840b180e505f208d40f182a505de0ccc0458bd32602050c21380d7071a09fc38681ef1892080a152c36b06e6100c16982a505df037419942a58e1a0a92169c0d706650a961b591311fd20d0a0f1c16302c2109c11a80e505f2078c671808b06d508d66a58041239607ba0f1c42705f204dc0b08163018e03940f1841301ba035c38681ef05de03bc671808b0682147c3e141e385f205840b180e52226338c04594a9068105860b180e502c203741034161804618d42eb816301ca0be449d83d503c60a940a690e506b643cc0b090e903c9078e01183b317ba0b4c11a82e11c95058e0f1816320ce0394103c3330875078e0b190670c6a039417c81df86661b2c6718e55011607720c8c5d707ee0fc446481e481cb120460280e482cf1b2c613893d0d3503961318481029a18d42eb81e305f2059c03993e300ca077c0c880e507aa0e4c19986cb09ad064624086350bae17cc1318707066618120b3c263090218d417c90f31832257419683d50e0905362eb85f30299039613183330e09037e2eb85f301be11fc273893b0246064430b80e480cb120483881230c7a019421e848080cb1204838923707d6158c1f785f30bae2fdc31a826303c60ccc0b3871100ca31ea0b3c48104c60ccc2b186350c521c440afc26309020ccc31a815f0afa17f20afc4810c6a098c25f853b27920ccc17c831d0e0a4c041ea4065890248dc1f585f30bae2fdc838863504c6057c03285bd0a9603fc1968715097e059c103905905f21b2c3528cf103ba3d1238ac43105b5158e84d856302bd1c463b0870505f2297c29d80fd0e211c4e27180510ad25492388c6db1e6d1c1678681af1a1518f687684808c6b18d40368933291a41c231ac5f3230e07cc03583eb2921181630281af0356335a302cd0703523762240c0970046070410284ff036d0bbea488d4b25e1098e7f182630056181417c42638c6a18f45ee82630c422f74198841312ba3f8c01582f905a6419c06b80dd0bae079446483f50be61c143d782ef1802485c11e8d0717ca4e94048848108e21a5c25f463d8c6a419c06b80dd0826175c0f288c9085e00ac2f987051fc60be45ee820501160cc431e4635a0ce035c06e84130bae0794464842f00563f8c17c8bdd076608145748ad110822bba1d9cfe300560be4209895d1366419c06b80dd0bae0794464842f137e26e420b83b313fa084431a918687672ffca6989b1274a26ea131c41312ba098c0158fe306620ecc01590670be6104c2eb81e50e0a25743878f0c87670be41d983bb17051c3e2eb85f307aa0d9467887078ec21842382cd4b126607c2381c0a302a109662e980ad155e30f207ec6790d42455c892861904b1003607e800c8def3e0c7dd84931f351bd66738e73092a39da375c0c30176140a370cd171e9e12547aa46d7892a3e8a33acf871f3e125469c43558cea0d52366cf791a5212547ca42e585ca3c92364c58924b91b1e30588ce84b31e2c12c91468d87285c2b483898c420e2400c90768d7b3afc7f4469588921afa349cd3509323e6a146c28d0c0519b685f8058867717bc19d92b50a9606ec64446639f763e6c24d8d348c0717bc4178c6b0b0916be2d78d2309423dca2d7c49b09263472269cd3508cb3e0c2508fba881734d47c184951f35) (ReplayFast.packedGroup 6 0x196c00b43598b9e005a1a9c505002d0d0e293801685f70bec00b425f84be005a12bc257002d07860f08016815702ac00b415182a2005a1a0d2d1002d0cfe6028016867324a400b433788ee005a19acbf1002d026e04d8016863f24ec00b431d92ba005a182c97b002d0bde48f801685eb253c00b42ef913e005a169c8f7002d0b4660d8016857b4e1400b42bb8f1e005a15ccbef002d0a9660c80168537246400b428d887a005a13fd581002d09e6abd801684c74a1c00b4259a23a005a11ad237002d08c69258016845f4ad400b4229a48e005a112d2a9002d087693080168417497c00b4207a30e005a101d071002d07f6876801683df447c00b41e9913a005a0f3c615002d0796869801683c7441400b41df8bde005a0dbc5d3002d06d62f98016835f14ec00b41a98f2a005a0d1c613002d065630880168323183c00b41858c1a005a0b3c60b002d057e304801682af175c00b41498baa005a0a3cf1b0942342a09dc0170bde23dc3aa86be826f1b6c30e40e7803a1f5c10894768163188423740959d1a06a469a4021802e16ec2da86110b8216fc5f8809500424f8c1fb90f0812b005c2da802103ca079c02480d7032100860108095002e16ec2e085bf0b6a184436383b90796066c3bc877719261d743ab83d107a6567c0dd80e715ba02c46598bdf026e4d7c4604137806217042dd85b50b7e314460e834f194902c63bc877526b220bc5ef819b196625dc05884d110f221f483e87b5118200cc3c9804b059601741998c5681cf32cc5ef827d1181025600b80210b7617042df85b50c221b1c5f883f7012a039c25a8cf32969039e00b813b10ea1ddc3bc8c930b7616d42df86ad00620fdc3ba81c9028e240c09b807b02a243c4a13833121b6039c0b34147802e072409d88750eee1de4649803127621da48368cef15ba0544198877282771ddc3bc8c93006216d42df80a90a2e072409b856f0ed2117c46d829a826f240c3458718812b005c01085bb0b8216fc2da86110d8e2fc401887790eee0fdc3ba83fb192602540e4813700f607b43b4813b043a0c1436284fb0a2e33bc0a890f1284e0cc486d82f702ce2b0c53e8ac90fb22b2a09dc77707ee1ca431092f520b504de0e581c9024603dc481805106e205b204ac0170b7617042df85b50c221b1c01080a9014a005c0a8833118e500862dd83f70042025409b836f0086284401883fb0e4a0dc209bc0170b7617042df85b50c221b1c04a84b5004200c41fd83cf27a654741b4856f298502565ef80170b8216fc2dd85b50c222fc417c8021187e04ec60f83470d8e23040d181af006630ac64183691972193c3b08cb304fa088483e8879012a317c03c839321260a3463940958ce21342010c0170b8216fc2dd85b50c222fc417c803107fa04dc010813b183e17940b486ad05ea051c04a8beb1886163c1678b1e828f07e419c8cb4827730fc0d48bde8043005c09b85c10b7e16ec2da861117e20be436384b5004252d461f820507c6307a010c01707ee008209bc0170b8216fc2dd85b50c222fc417c8137027622ec3ae8c1f0ae6275a09dc03107fa16ec2da85bf0bca05a435682f5184e32d209bc0170b7616d430885c10b7e1b1c1fb84b5026e307c010d4ff008600844644137826252d44eb4135972203d2099c02b0b71048609b838a823b005c209927a8233148c29589f481ef12fc2fe40f5a0ce005a078cbdd002d033e5f98016817301c403692a6812f0834327855523f10216a52876100533ac447f826d04f233ea011cd0b09323c9200bc023012e005c078879702be1dec30e85c508a607fc0428157005210b4078815f002e1e5c3bd861d0b8a114c0ff8407085e17e40a1877507521064a798d47103a207c411880d0faa1f044459501091611541ff852903be05c40c1817d10b60524395872d0e6216f484786d10df61bf435a864301ea031c1688147023204ec09980b90d4e03dc2d54017812e005c86a808509d2057c0a181e9087220841cc81ef026a1e5c0c283ff045204849cc81e3023a033c2294121887220841cc808d0a4606d4a17843e823b13a43cb822921aa10e441083991046222c00b815f028605dc09081b5023a1cac9cc83532769061611281e2826b435404281e9087220841cc8135036a06dc0f7881f1012005c01481e3030a065422d41858336114c0c293b90461065619b84e90f2e00a4252941708064e34003832f0d3e32a49cc8195057223a41ff413582be050c0bb817121aa02140f490d5087220747f89131026906de0af8143036e05dc0f141b788aa00a40db90d5010a07a40f7845b21aa10e440f87d50a36114c003826b0a62057c0a18821073206d4411888b103a0af4216848b02421cac3968731277e1b4437d86fd0d76192a0f7d0d50c010476003801721aa4e34195811c83d3066c01483c6802f005c0efd131036d04d601481df0835005e09a80070336435404280290576057c0b8935b187a43a409194cb002e0c7c21c8821073206d434f845907b9005e0af8029033630f47b88017234904d686a808502be066c0db813510b244c20f1c0290859077e9de851083671f7c02541938a920e3a0c7cf871f3e124c7df41899eae12a47a641558d3e181a0a2c02303f6497c52f413993ea19bc4d5412580da096208fcf6f1ea2124c7ad411781fe4fba014c11f028a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c69e40138e16350400982cc88773ccc685849b1e49107e69d8fc109363e82209c32f05b504460888f548797051c7994281869e0d247b44223848a1d54111828086d716b40fc82051501063629f818d0f5e12240c6835319a6037c3aa90d903ad06363d7818d0c7648fc29f816f027a1d5424291fd06d506363b0853f05fa05bc0c691aa878b339c74584a11ce50ed6673849b1ced091e31c8df681930fac06441d7828604640eb42178486301c001854b03be06dc2e1838908da285c00782168487020c234817908d618849aa82fc8433077c0db8aae83af11d47ca413d8d9a04f468e84911a4506360f78c0703ad025e10c853f0292025c15e4189892a34da04bc0030ec21d6c10c815f0d320ccc01582cb066219e433d93bf0a7e05240c6867f0c5a19a43478e7b0856054427981f30026091ca1881430aae090c12885c305b2139423a8151048e00b426a818908163e7435182730cea1b8404b8ec6831306e41da8ba1031219ac4dd8a6903fe3a3a1dacf731bda156c7cf418997420ebc7b481891d7631a46f143af876a0ebc5ae42198cfe18b40d186990eb61d841988333036a0794215815103c605240f994310486046412882190d9a0b640dc8ecd17a2277c56e4243aa4a12a402881ca8403052423441e189c214fa0c6c67b1f42080469d81e1092a3e248eb8d91048611d40c642438cf63e8424a8f8923ae364433c8fcb0cfe3c0c0ef82b90c362474a928ed31f920044007826f043e14343ee91431b6906360c689fc840319ec33f8f03054e090c100859902850806059809f1ed606e474985e31bf250dc6c8820303aa0114769826d040229aa121c67b08ea3e820f0c5210cf63eba0c6c10d1d25062e08686b6827b1b3424c849f1ee5038e01b847303be052417a809d0a962a0c19482b90006038a04ec187027a14fc0f0809c8223062c7b2409d830e00dc2398165254e0714021809d0b321d543a892f90222510414c82da8317124c7a74165837a068a04ec577008e05e49039001029209642718003013a038c0e2814903be05940f0810082cb077c31b40e383be062c2c683c6813b011c80084a90ed100de01b809d01c602a405181df030e4bd443792f9027a0fac2a583c50c36400411a811107a6500a071d2f903be00dc0518c7d013a040c05481870486038c29f86eb0d6a3ee497a83eb078a08d400f80ef031a14641e5863f02ca1bea1e5c0ef00fe0f2c1f08413080e07fc3d68248882753dc54d43e1a9ee2e0a1e5c3cb175e07fc56043cb8ac23a3a1afceff1f7a0bfc6d742238b320f2c3aa85b10461018e031908a837b08c40a7c1490a7d038e01b80a9044500de01b81bd029e0d7c34780e286bf06f40a7822386a621ba01bc1df037a053c0d18353006e13b4071c09f2806068c07181b901e6088c89b83310455088e0528150806f06f40a78343006e038c1c9835306ee027c0c68413015e4b141f0950f008a07141af859120a204647668f5f1dfa1984111435f83460d4c0ef85930eaa3e620dec09f28324be20a7c09f037a053a111c26d14c60dfc7e04201813e06f60219402829f061c01b80af097212bc04f81c50402485c111814f037a3d520a7c14f015d088e1118f750c9a3e92111c6470c8a3dda0decef71f3219c413a8e1d037a20c2100c0af095e12e41008f99044612bc01b809f0336053c7aa85991ee60d7c01f8d450ea23e7a1afc9491c3908062578ec6829f08040a7403783be00dc0f78a4923a100de02380370cca098c1af403783be011c20f8439095200dc76484b501c63b2c76640378872113c04f8037031210ec25a80e31ea61be47ac443b83be011c20fc4132882107a01bc4a90872011c0cd8f99087637b40dc83cb1c3a0d4c25a91d102fe40040378d7d1f3e00dc77b443b887212a47cc8047013e04c4a1b84b501c63e5437c8f9a8873011c03884ab015d10b63a383e50e4d10960ef85bd0b660b5c3578595088e061220dc7550b31104e0088019015d0ffe6f68deb092637ca1a5c34b16ad0ff62498fc287f707741328d6e842f06dc10b8011191d0f1e0a4902e8783147429489f4837f077c0df42eb8a960f1a0dfc1b70ab9038e12c81ef07fa0fec0d1837707fe05bc0dc836b0ea2038c0884037806e0df46a24111837206fc0ef804318fa07c431b82b702d9038e12c81ef07fa0fec1ff816f06a6077c0dc859501c606fc0a487af0d960dbc27c865f05d6308443f81f101de104c2fb83c1220e044479344138a8617dc20d91070222104a20dc9f50a3a104e59b8f28878327d424483c1136610144df43ff83461d541a9911a87fb0de42bb940287f7014484143e58caa18643b340df81be3de47b984971f01037e06f8f9509263e9a06fc491093a3e6200bc0df002d03f607e801687c71b1c00b43e18c06005a0a6c14d002d0f76381801686b70d6c00b4125824a005a19dc33b002d088e11180168487090c00b43098612005a10dc21b002d0e561ca801681e703cc00b43cb8b0a005a10bc217002d0f1e8d38016877b0ef400b43b98ae2005a1dbcaf3002d0ece33b8016859b0b3400b43a38a0e005a1d0c6b1002d04f609e80168733202c00b4393a342005a1c7c6d5002d0e3648880168717178400b43778c62005a1b9c5a9002d0dc62e6801686df443c00b436b8a4a005a1b4cc2f002d0d96629801686bf) (ReplayFast.packedGroup 6 0x38c0da82f50292081c03581f307ea0fac26d917b2792040ca2080db00d2090481482ed05ba064499182da80d306d426d833105460a3c153806701c617140a182f50292081c07781f32262027c06586b503223ee48bd85192102139411180690ed21a3485386c080d3082c1c0872b00d203240ff83e1175d032616486fb111220f432940698c7e1bec4448ff10efe2802033c207036a07cc1f5806702ae00ac9f14067840e0c1c033809f0aee071402181b509b6081c0f99441031a03240a1806901970cbc14c84ca80d3027c0c68577038a010c103944100d606d426d81f304160904034905704d20a12064c22f013901a62bd80690eaa45cc14240698aee0ab483f930308260e943b44067a26215dc0e28207060e06d426d81f3041602a419882611f72019c2bd84a50191019e2bb809f028603cc01b875508e6019c03480d10db2167c7a0406990661fcc70a8a2d1dba21ac786406780d2019c70740c98152098419885770192130406583eb048211f491e87af242e55a2065c3c3092d032605482610662010c2bb80c9065a08240658264894b050c04f91730eaa1292196d2170ed21c2411e423196862ebc5ce884113d9027e04f81b509b5087625c959a813f0af4103806b036a07cc1f5821d041609848988331013e08c40a1830902920c1c0d181c5258a12bc25c84a50e121db490b847d1072099419644a586620a12118c037046211cc5b4421d89c202a410e449f8292064224cc9030ed908be01b847303be06dc2a5822f22fe0ca40dc90fc892f20e4132820885430a840db83d1250220ac80284b503210a860ad81b710560a8424b81a907a24a049d8900508b6064414c934705f6126224ec4750bd2214c1ba44998dda1a421dac3b51d15125e0db928103290a86415815b07a2401422d82a12761125689884db0d4912460da82f4891f010c09c43f180fe03dc91a8e190942387a1b8c3710086200409cd1eb040d033609c83f10b1e033455843f18272163c58f402187e20082245d1fd23e6081a241c15720f1085e0b7821705f91206247814288ef05240ca446d8c5a2fe435c436387964cfc17242eb82920bac118811784d61d1c07e846d03be1d84198833306c610ac13781170fae03842ff82e304e50d8e8f991fd03e10bae135846d05d609fc00f800301ee41bc198842d09e60d861998fe306620afc0ef84db08560e2c08b87d7032e0d8c07083d506c20152216c76922ba2fb410342eb84d610b407b843d20de1d74198833319de485c175907308560b62216c75f0eb610b48fe82cc88db038c059439386860e4a1c5c38b0dd911ae0538d9c88d3270c4d0436386c605a2196c32d1ad50ff67d183fd1f15119609e816f039201ec7fd445b8396011ca1b43ab98de27744da83ab13a90996132933086ef0ddc2e2444187a602a434f844105fa130c0e4440b87ce05e40db81e487cf05240f240e9858603a4101439b8a8208144eb438b862e0a921c4c6a5026d0e0e23a92f686e7048c027801c85ff2ebc1028a0084df0c3c152422983e207cc21593c8809b013402882028327265c0c989ba8403080450c81f9000e2992100c00703fe081450141ef865e0f2a0e8c4cd099e009c241801c8317077c34a40af8a9606dc0ef8a83149202ba084c1091d1d05fe0ef818482f70ccc4778330801b02540bd800d09323ea2006c00d012a1a4c7cb417b801a02543498d2c812b00343318095001a102a04ad1d71a6a00347cd8d8b02fe37d40bd81d10ec2080c04a8e8d0396062a0e8c657033f08a4100819482f700340bd8f9a82ff32d40a7817b83be179a0a9c3bd0bcd053e3898152824f0144093900b2aad00360a7800d089e134a0a7c67d224247f4103413b829e0652006c00d1f7604ec0bf800d02f655cc3f3800f2a4a0ef427181ee827700347c6867d23fa386cab9857b027641bc77a817f029205ec0cf85891f920744350826b06aa1bfc7c8875b1f25074632c922f1d8a1bfc1378354833f077c35c84cd05ae1864013417f801a05ec09d817f0a7e0f9c7bd417f980e077c17f838b0022003c83b839b0c4211a4851837282f732fc64a865703a104ee0068d1f1a7e195c33e813b26aa11b209dc65717c655cc3f3800f08de0ef4271813a801b003469a4089ab46021c343925d05fe41dc007838a810f052427186c8801b116c0bd808d010e02242518fa9001a077c65a906f1e02067c0bf82ff8d86365a0cfc1df0af6128c7d48cb50122052427185c30b12162c7e48e2106aa067c37f8df523063f1a006d0091e0219c491a8c0717ea461471084f11b623f146c582ff016e00320bfc0951be905ee251868f1f5205ec8048a1520123c0491a925d180e2fd47108fc909e236c400a866d1b1505ee2518fa9196a077c30d8ed104fa05ec0db854b0b86138c1c4846d0022003c1cd417b97b641bc780817f1b16077c2bd8cb50292138c2e185890b163f247108383002a1fbc3f887cd0f6a05ec02c8df51b620144058c0b122410d4624384850c420d4222fc487090a006ca10445b8d1e119222cc041219e047489344558b463e82229c4e50735111e20393b68887152caab402380463c9a129cfb11a7a12647d141738dfe0d52006c00d02e6094a006c20f00190ad60da876103290abe15782b5079241aa21ecd3d1f8612847c541899f3a06247c242cd9f16)) (q (ReplayFast.packedGroup 6 0x52412c84ef05d60d8a087c10f00b904062a78159011e006c079810b022e0bf407b84ef09e2051c08084e317c2054a0acc01b01e6042c17e851902b2262c2a7815b81ca18720a9c1531a4905662a7810b012234ca0a3c26b066610ea080c0f705fa098c135938f081e051c0478100828f05a44eb854f1be5045e1358006821f0ae486c954d0565042e13580f307ce06bc05940f38292058401440d38102050c33982848103106c0bf40298052006c13580811d46034c13580f70cb21a84172809701ed0206014826b0102034e81082a1240d0206014801b04d6034c08580f301ee196404086a1012e0c8a085c01b005209ac07e80f701e701142bb80cb286d034e135833101da0b92014c0d3005203cc105829481e700a4076802901a6006c13580f3035e038c04b914e81c709ac0d780fd02160cc428c8333057e0b2c0718143019615dc0a484d5021e03bca2085fb057a12ec281815900ce1d6c2628171022e3af41418de71e9e0a042b641178706082c1d78ba0821f09ac0d780fd0666032c0bd85e30995042e19984f12646313c265817a81e703cc199839305d20d0c1cc402980520f9a06cc2eb05c900a613580d3035e006c01480d9059a1d8410581830af209ca06cc149056a0722014c149056a06bc13586570d4219fc04b802881a7124400d80af019615dc135845b0222037c28c80d90132034c13d82751d4e124c75240d39d9e09b477f40afa88e0bf40d7826b08760266137833080fb293c456899280a7052401386c127d5006e248801a8063101c54d401b813201f4029803120de09ac7558edf02de02bc19982e305c2228c1758487246a006c0078940806309ac04c8eab00fa014c0b780af01a600c408582eb015e0afc206410b84722f5c11b4031815e00c41358357290a0ccc1e540d3806241bc2438bf5230a12142f8800f07e618841999485047900de01b80b2815f09ac04ec3310795026603e906f013245eca23409980fa014c1358099013a0bac0b7409d84d6026403e80530795026605980af013901f6029906f04d655cc828867d0d42196403e808503be052408b819480fb014c135933f0725014e135913d00a6026403e80d30292140484b807b084a4612069c00309d646140ef814906a6170a03ed5b509c6425c0079185077a11bc00f904080a709ac21c906f288e01f427180530062098c1de80d28203153c69940d397ea09ac8378331085605ea03ec05304d601f40698665239a0bba069c26b087241bca2340c98292096203ec26b087241bc9a285210acd014e135843900a613bc03e4053819208ac069826b087241bc76f92010202098c029823b06ce318c120838f04f216dc5fa923503ed0406135843920de33c2069d06f04d610e43328cf08193032431191850d06007c37340c9a12e003c00d918503be41bc1358439129a11bc0e88ce081331974355407d83663cca02ec4bd0279016e809914c809704346b640338d1e066c076804b00b6051c0dc807d06ee05bc08580c91d6233c4324803301320174080409993ea02644cb87b30f6a41f443e80d281934084029921307a246cc0ad82d10192071a069c649006613443c986710596034c0758d648217012c105882e82033b6c085810f1b4a0a7c6b2407d820203b40258147094e01f40dc819b1dd22fec790410181da012c0a384a700fa06e402d819b02021a0c3d781c50de63c7c5fd8ee28203012c080905b22c201ec103410180b6074c1e887570676012c010815f02ce03b488d85bd0b16070c00384f325f24f2408041d381da10a20e2cf1d17f63b8203ec82f00fa1a2c82c8267228106e60768d0a828f016c076853f0365016e0768491028e06cc277800d0096248c83784f10d1e06e45ea8cc9010e0714810805b23bd07160768eb105e233c416789af15922b3c0e08ebf03a63fa20dcc0ed0922051c0d984ef001a012c491906f09e231cc6b58edd010e09dc79d81b920420bc481f89af15922b3c0e0810d0d7906e60cd834707a2223478641b39a16128c793405d8ce2017421984d0828f1a3c0a381af02dd05860d781e480970584076804b0852061c953404b81da1a3c07b830903660f44810804a836703b4347843b05fa06bc24c416181da1a3c17e80f702c24084150826282c31714025c04b1d61017e019805f03661e4a025c0ed0d1e10ec17e81af0336342c792827d0066017c02587b320fa1e4c16580eb04ca35aa076c0d101b3082c0e285c50372394403381610aee3c9c0d780a50152082451681510dd2079c15081dd1e6e0364111863e81b34efc8d280ed089a030c0b380d883bb1bb48a391a50a5e21fc79a942b03b9079e0b080a5038a171406581b903ce02a42bb8209145a054479381af075608bc3769147234a08f443f845905e20fea117c1610152079c1d580a5038a17140dc8e510aee082451681511e6e0d64111c2c903fe1372104c161014a02a40a8826083cf15dc78641c58aee032ca014161838a038c8bd81610285071629f8f268373032c2bb81b92806050a0dcc57b22e6058425c80d11e4d03ce25b840a81a30f0428c83e6819706e403340c980f607942a681e680d3138c2e1862f2575019e0da84db00d20cbc03380e302860bd4103806b03e60fdc898820b013e45ec9e482b702060a14a2083c70eaa1d5c1c3870925720a8411f406980ce) (ReplayFast.packedGroup 6 0xee29f83d3074e016c5b6803b28a1016e1b6861d149e255423c86bc801f00dc1e983cf0a7e06f43ab875d00060004367805b001e01dc4c1405b837a000c29f81df006e0f4c0298fe3079e1d5c3ae80010792016483b84df002632242a9847f28a1004e009853f1fc641dc26f800d0006077c02983c5212e052428c801f0b160f8c26284e717ee03bc02d861d09fa3204608405b80b627b427e82fe80b7023401c40018292077c2a5951b088a0f1c0008c08806f016c3ab806100d60f440018473006e077c29f8063030202040ef8379030e08a456c816c810307044de406b80b60184001875d0eae11cc01b801f00b20e9c031906f0a7e01ac13f8361079501ae29f8167000611cc01b81df00a613c4271806f00d6077c2cb951b024e0db2037c61d1302286450185ed0db60804223406b83be162c1f1406383be11b400d853e80c3077c24f805908e600dc10b405b88e600dc0ef805908ee14fc10b40598ec207840d140578ec2015c3b0816480af25e4ab981b502760da40c2813d0292090a011c1b505ca10ec0a780228087029c050801c805f03bc152401580b2015c0d1802f002a38940cd8061120e010c72e819d1bc1010e021870b000a077c10c809b00b501860cd8057034600bc00a8e2500c2010c385811f034a02d2030c0611c49015e00a8e2500ae01640cd80b30552018603081a1034a3752030c44b1ce1016600a806709c20be202bc0150196123a01ac577053a02ca017c015013e00540238138802b00541298115005e0d3469e402faae6077c16981850292020a00ac0031c4a00bc21e80351a7a3f0c24d8fa300ae3f4429f84e309de13c483780951b263c1413b80150fd61fc483e87b5043e016476a8db704c60ef45fa40579a7a126c7d18003011100d6017843d1c4a249c8c18051087a000c69e8fcf1f86126c0488fa3264e02543798fcd18ce14fc8c28f05010e15ec0b98fd0805f00d423982cd005e249c96480512a4a0ca40a180570eb23f42017c03508e60b348eb8e2500c2050c02b8fd10cf611243a991931f9e00bc76a933b1e7900be1358d3d1b2600bc84c837d0101018632b81df033d00d601a800f20f63e8a01acfa32ae6389403091f31b6e19f42bd81df00d600d432a875f0ea61a847b68fd122560b5c657826b20de3c140318347064d00d62bd8fcf00de3f443a3919304d600d4040d5a11e0900d669e8f8b006a0df479e90990a263b52037cfcf0dfe41bc7828355049a144c79e406b9a7a389496480910eb21d7c7e88fcf0dfe41bc1aa8f0480c3465ca9284e300060ef4ab9405d819605ba02bc57f1c49014e27882350406104401fc62f063500f610384db00ee1bac08140399a6e1bcc699401999662f7c24d8c9c800b037c16d80f70286002c0888005019602cc135829901ee032c8a6806f1002002c088803d0072006441882c509263bda01cce1d0926386200cc7eb20fa03dc0058111100200f4065914d0032010c01c85c709ea1bdc23a864301ee032c8a680431ee63b1c01f934f23f208847d182cb031e0d1c3fb8a13091a159419a40398fd641f441687f101ee032c8a6806b0bea01bc02b80b708ea3dcc77b8ec70c8e00e410782210f420d1c0ba848d09ee0be201ec0f70196453403585f500de015c7678f991f02387c77f820d0ca200fc43587eb0fe220b483e934f04420b2c1a3848d0ab2115c26a82f90fee05d42ec80b70f41002e2bb8906800b050c0b1805301ee0b6c06f805d0bce3dcc0408ec7041a42941a4827b0fba1f843f186ef0f721f2c40a80611c3a01b40428ef70ce209140028fa30b8e35042e291550dee037c0b3815f1d8e09ec1df86f306f60dfc7ce84550d021d443c38c410e9e199c31982de800b00f40ea8141027e1144002800b049e2d1c06a408585b603dc147809880c31bbc7b9803d01ee20c477b81b1051e1764198830f0bea02dc0304081874e03dc16d8299008a25f2029c0f705b6066c4838053022101766f584931bd9014e12281ab07fd006e085801b011e06bc17e805d0cae1a5c0a480f3010a00243b0805301b6036464986b30dda117406781b508563234069814304220202069c2fd19261de42bd8557025604b489780d2810b0bf402e826b0666473c04240f384d6006c047810b035e0bf402e80f308ba03f403c828b02020ccca9a4101811e09ac0d7810b00f20cf400d82fd0d2e41b402e865701e6117402980db079903f600d808f021606bc17e805d01e6324c06c814901fa1acc376831101a70bf402e826b2a6a034c155902081fb09ac19991cf2a6903ce3b0800881b30c14047c10b01e6006c08b81010d1e023c08780d90a32048409b826b01fa11249df86db13de26b4203828913f6062c240413781e60404347826b011e042c08780fd1a6d04860ad898a821f02444c5861d0a42039206cc26b01fa11249df8d3704a61d8409b8d1707761b6c4f7408f84d6040407e810b089203cc00d808f02a618740ac8147021e006c135810b0202112407980fd011e054c30e8159028e166415c80d92a4a342c1988333057e12ec0cb812107aa345a0acc14308ea1b6c6934153811e042c00d8481011e09ac08581010892006c0a3810f003609ac0858101089243642df85990572077c07980d9029e5494685833106660afc25d819707aa22ea06cc10b003603620a3c26b0216))) (q (q (ReplayFast.packedGroup 6 0x28040128079010a00ec04881b513da000c02b80ef054a01f40f889e1277a22d43d588b30f52020c4c94091812227b201dc1b5000205240c881950006211c01c899306e2024c07b8755057200ec4fe4093836a211c1b88fe3029206442458011066e07ba042c0790006009404281fd108e00e4047c371078a122c37a408593da49ac4d54079836a07a401240578a42107401f8085028613141de4015836a0e3400a402580ae27b4012930100f2015c0129301011e3f8c4f68a0112aa2712047c9ed011e02460fd89aa811f06d417a89ed00020d7203cc3b113c1015e01281b505ea00044c98037830e00f2012c9fd13da12440128d430c7e1bb401b85eb0f0622d43d581b513fa17ac00181490a4211d428784c50b86117c7ce40378dda18fc4fe89d108ea3e74ab9900917ea45ec1a88036804b12442158431004a015c0da89fd08ea14844fd89ed0006052426d82a51cee05c407781fb028a0e0c52f89e3098a05f42e18fdf089a155c00087691eaa1e9c1d482fb13b5015e0da89fd13da05240c882a50a3203bc01fc475277a1b6c45a87ab06e900960da8491085610c400189fd0292064426d8171007e26b423a802506e2014c69183f11cee297c02b8688807f06d40a481910a3212444fe803f041617144cf86db00f100fe0da84db02e220a40a48191032a1244215843113da000c4fe808f000e3f8c0298017000a01d411a80010eaa00fc61e408f8bd6269c23a93bd0a9242a2044c43104e1021e0a48224810b148460840838db617b40b8818713fa0206397852108ea0fe42c3407d84160aec6a1898514be1b740da9271116a0bd421393010f5614840fa814301de15aa03cc421060501d60ab910280e307fc466406f83520e5a036c1490dd501ae0ab87d080cf15dc439406580ce070a030c7010295016e0108c3880b306a418a4047886a11a44fa403f84aa3fba01ec067039100260048154807711d4344403585fa102c002401b836a001c34f801b09b607c4114814d056e02ac07a8b9102d6028403b8075079e330a00dc69f02ae30f47b8910301d222049ad812321d22e44a6583cf00f2330a00cd3c9056e0ee4058400b8ad211c2000c00b03460164000800b05fa15dc05980190286037c02380ad00da0a8c032401980b2000400582fd0aee037c02380ad00da02e41ca400b80320f4c00380590002002c1da801907a203dc1e9902100360a94279853f0b4a050c05784751a4635f408689bc8033006c152800100b2002c01a853f01ee006401cc1b500a500d601a800100b2002c07b85a5003614fc2778039007610ec1898333127e4e3a01dc01907da0fac8bb843a80730164000801b001614fc01a80f7089e0e9c1ea902108760c3ca23806f076a080407f82f7260226d42338193028500d60008059001603dc2d2801900360f3c1e4853f0292138c277803507d600e401e803b02be1054a8890230c5100f61f783eb09de138c1e483cf082a55041d0805b04ae0ef41439043064100ee07b853f09c605243b181b5012500e61e7832b082900d600c853f01ee138c01c8391006900e610983a2806b03dc2d2803519460abc9a98690806b4d1c81890f88017006c00080590aee002c15291eb008e0b6a00dc035003615dc0d6401b8002016407b8019007606d429f803d00360f3c01f401b80b2000401a803b0a7e4f2407b803908de451c1ac86250036190427883b5071234dc7ce8d8d1f7a091c1d64039806a14fc000805901ee138c0a4803b036a00646708143007a0f241da8339032a25a437683890eae07ac486841e806b00d401d800100b20ed419c83890dda34dc7ce849b1f7900d601a8577001602cc14991810a7e05240304035806a00e42bb800b0c3a1dec3768a331e6d00e601a800100b203dc01d861d05f226143bd84ef09e21bb451986631b1a00e40828db28077000402c83d3007900d601d800100b200d40db814902ce05e41fe403580b2000401d819b01660f3c005803500c201ac00282450826086c1b5812f058501ae991869080c30894376405b89de291a01ec331087500ee0008059003203dc0cd83b506d600ec0af80530a7d00ee146836a806f0d7c28584a10a110006000801197ea48d4103400180b2077c01b83d30002004401d82a316da00d403883531a820e648a6848303460be46a080ad031a04642d0861f058e27140fc8a7c8077000402c821700020322008c0010685003e1a78cd8800300dc1e783d30a7e06f43ab875d0006000400781690076004401e85bd099e139427382d700f6016c64c80e680b70a8c2d0870a807b00dc1e981bd0eae000c1e7853f0eba0004007816903be00f435a805b0e160f8c2c5822880b7077c1f1858b06da01f430e403d806e0f4c0de875700060f3c29f875d000200ec008814903be140c07080db042200f2008c53f03be13bc27884e304c60e84265832b292a077c83b862108de00449ed403b801e00dc29f81bd000605240ef803b0b16016c90283cf07a614fc3ab875d000600040b4851903be01641e281ef07c631f415284c509ce0154077829700c1016e01d807b212e016401b83d3037a0f3c29f87570eba000c000805b05461a42030c1691bb615041cd84fd0c3900ee02c803707a606f41e7853f0eae1d740018001001e016c0b481df0076322202dc91d09be122489082a503dd) (ReplayFast.packedGroup 6 0xfa482c905b0c5a188434b8251002a003c19880331e65003e0da800d03820bd406882a50856054482282d9001e0a7c010912e801f003402a84a708c2159c766872915ba02f4089810d001d005600681c101d60ccc019804a802700340da807b0022000417a847301a2066c102801902ae001c0fe828d067e0f2434f80210eba2ebc00980f1054a0d6c07793e30b1610042e184c5001a081400686db06ea494c41f83df08421fe45bf82d51621004e2538021000e01ec05590570246424c09a8029065e11aa008c01503da01ec00880130032001c0fe907b0a7e1da42578869024604d498182b1099209bc1974019801a005e0fc82051551004e0da800d03f208140cd814905ea06540c892352602162c19a84e7155206d417a8003246a162c1e3807b0fce05240c881950b36004a008c015001a06d403d81ed00220704099800703fa0be400b907b05ea080c3b4906f06e214da008c1b5001a01ec0f6801905f200dc00883e90182416c015862b0d2e072c4a1876b23622f9c02e802102ce170c662847b054a007608382c903fe14b200cc1b5001a01ec068814905ea0644001906f246a1f9c0c3858b00c618741e385c304020844262845309ce327c00c832f054a03bc27e8a4e803306d4195822709964f6a00ac1b5007a009411481f103e6136c9ab802f056e01dc1fb82f9003a0bd400a84cf078e004489091eb0fce0ef42a8842d0886006431081ef013a32843944025836a00f40ab8191004200947f182f500a607c426d837123e607ba017c1b51f7212540ae4025836a055c0c8853f095a129c0a681f109b603d406b830b0205006e012801a805300340da81c102ae09fc2c5880f00e9009600681b502ae06440e080d100b6009409982f90536014c1b88e510dea0f1419791fd09b500960148157044a0344012802f001a17b436d8231173a03c415284c7163603bc28a8627081100be0128029005e0034420841d1fd24ef44658401117203bc18e8827054a3f4c59d402f9fd24ef420088b9063a24c45c44029801a055c11281c101a218740128baf001a00a407a83b701e2031c5cb8b55076214d2014c4d90d963a32012c00d036a055c0c881c101a2016c14d8053011d006e017801b004a2eba00dc02f00362b04012c22506de06a400f82bb06b244c42e591a50292397493e91bf0a7e00247b8401b805e006c0da819b00520bd4068805700620ce40128bbe806300c40064057836a003401482f501a2015a00dc1b5001a00bc01482f501a2187400d80579cba06a402b82a501de01c45df40578dda00942998e56803706d417a805706620f4c0048fd5035204c4012801b1695015e0da800d05ea00c615280ef062e01c41a08bbe805702a405280ed02a20cc2014c40701a20004018861d00ae00ac0da800d01da01fc0008037002200f410580d1044a06540c8853f0052091425984f109c60544374832f167a031421b80ef0f5900a60658001054e025c3ad845b0f4e453c2f18545158a00a457c4057836a00dc00880d100b602040e583b50dea05240a7819080630034068808d1d0214fc0a4822519ce06d4006808d033600c426d82a5085603bc21f811b07621efc3ea896d01064c0402b4083836a04945c74031836a0034046819b080e06b40fa81f1082e109c0928437103e208c3ea87c112da046c07c8b4e805f00c4935802e810306d417c853f006e078c1218464805f06d400680d1005e293c04082f5011a003404180ef01f20a945a14083801a1b6c08d87bd1fe220f4959865304ba2e0a040c00d0db617b43bd8231173a0a9407783d6805f06d436d877b04162e0c21092b3116622d43d487ab01020bd45ce8231005e232a040c5ed010100c65548031001a082c54d93bd1fd222d445c83d90806200c41392cd15224dbc54382fb14dd00c60068aa9141e42449de8fe914fa22d445c83d90806200c41392cd15223f4c54382ab00610206000803d006e05c4040814280fb0034689810d1ae901660068d0b021a35aa025c00d0096343202bc089028500ae74a81671d010096457800d1a8e2b0200dcbbf15622e7400684070b3a160a006c9ed001a006c4e7400d836a00944fa84c70782003417c8059005627f44fc82a502a2136c077817109fa0e0c500825f014a03042318256803700944fa84c7001a0be402c802b13fa27e400d89ab0ba2073402b88830dbe12c450091a5226206a41b780ef02e214fc180800913790166012800d05f20d945008057054227641d4801b110627d49de8405186603bc15289ce8057009400d84f325f2061c01b82b7279214e4032401b82ae00ac094400d804a27d400689e10576280400d89ab076e4b4c4e2401b801a278415d8a01083a006c4fc802513ea169c1ce89d903b22712006c01b13f2066c01289f506f610641d8800d110626ac0fd85d11226169c1a280cd13b2207440f87251fe21f540ed813104f21bc44fe89bd249a05dc50081a926d210bc71291930bbe4e0407d8059127e28d2006c01b13f20cfc500819b004a4e944ec8bff0286092c0df83db184e0864006401b803625b43ea881f03f6101c1a289e105760924500401b93560cfc50085590336055c0f28519004a27d429f84c725a613f44e280ef01ea0edc11980dd1306006a03cc8e3060e072a02bc20b13c100ee0da81490b86138c0c84025810e)) (q (ReplayFast.packedGroup 5 0x143b587690a7e059c27190a31fbd00460da800d005603b40658037028600f40be817103820344a1b83310132116c02282a5000a03bc3d380970d42453c1f286550aea155c008853f01c60f8c262801303fe0e0c5d04013870629a2008c2ef03ad002e01580cb006e003c005845b000a1d5410e81a2801700340da872b0056000c0768037028600f40be81710382003c06883dd01460a9c19786e9006a001463f853f0076454c0a4854701de0894005852d0939002e00681ff05921272004c1b5001a000401b803d0416070400d800f0396004400982f50012110434f81a90042240c07b876900a21c2482181510dd2002c05f80c30039004e0da81cb007a05f40c180370336000c0408023029208940ca81910716005c009804911c60544643832e802f06d40a4875500d20012009c1b5029206440ca8003039600f40be803700260544374832f078e0b0463f86b300c207ac3b4814f0d321a74036802705ce42ea009c19b005a014402780f70522004a008c1b50002072c0cd801b001e00440018081004605241988099032a0a940a8825b005a014402780f70eaa004e3ad8675004a00a2008c001039600f40c1820b0336006c0078011005a0144024804f01ee15e400b80130eb6009469c80299a2e09cc6808cf50da634ea012c00d021a35e46c782731ace35843698d90802700340098d3c802f00f410a8d3d001a006c009c10d1b2500460da800d05ea00f40e081510662016403c81a6801706d40054001801a06d400d800f074e000417a801103820f4c2bb8013045207c426d821b219e0cc40a1808b00f9004e006801b00220f442bb83d30382066c000800f0376004c199833101320b2c15280170eba1d8425f82fd204216940148d39288e336c0128cf4805300340868d7d288e362402f8d60802f06d400683330596000417a801b001e068c69e810d002e1d7c6c981cf049a3f3c6fd8ed5004b0d3c56e401781ee0c9481085a51afe365402f8d6280270f4c0198f3d0ec23cca008c00d0002003c0088013000e0a3419f83c9079e1a7c3ab80170dda0e24055812306320f6c849822d00e6042200bc1b5000e0bd407882a510520d6c07f8ad918fa010c02680f6802706d400082f500320be2008c00d036a000417a82f9040a08a40f88fb903e6136c24a82b707d60fd41868067297e010c14e80bb05da363411a8046801f06d4006801100020bd400781f103e6136c03b810307d602ec11a8013002b005c17c4013836a07cc1f581f100ee136c08180bb046a0adc114806507a60f440b6833103c600cc83d8f32801f06d403d801100020bd400982f9030e0f4c0dd857707a2) (q (ReplayFast.packedGroup 4 0x4002800700120be430e814905ea1dec0c880030db6002c376818909e2041c0778011140e07fc5174011801a1b6c211925705e622d43d58375093634da005c1b500121874007800705f205240c882f501a2293c0da800d054a03bc01f80e502861a3c2a785af0c3610ec100826f0561000e0da82f905ea000c0a481910c3a1dec01c82e507161b6c0094009800e003c017886902460024005801903fa008400883890dda004c34f83b30ed222941c282b1065e0b8407a401383fa14fc01c8188802306d4006828d005e21a410282a5085620a407f88e300d61aa41b9823501ee0fb434f87550eb6023469d86750e0a0a4434286e119ea0e7c1bf834a8017172c0374009801a00bc434812304021c1419882a50c5209bc0278272800f06d40068009000e02cc17a80148013003400582f9001208140fc81fd1551002e0da800d05ea0dc48684009836a14fc17c80a7014200bc00580090032055c19f807517ee166c07f801080130be40178009003e31f4008c6ed07123cda005c2f90032002c0048c7d190a0cba005c1b502ae01d45fb859b01ea4402004c31f110206649ad811d2a590016000801b001e00f401b8009019603b401580050bc601041ee82a70dd20cbc01a80db0a7d00160da802b000603b401b803d001e002c00882a7006a) (ReplayFast.packedGroup 0 0x36a003400d800f01a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31533 : (runProg 6 (evenMask 217) (s31533,get4 s31533 0) p31533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h72 h79 h80 h96 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z792,(R (R (R Z4903 u62 62) u72 72) u126 126),Z792,Z792⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7295 u24 24) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z146,Z3801,Z146,Z146⟩,⟨(R Z1010 u24 24),(R Z5104 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1801,Z6500,Z1801,Z1801⟩,⟨(R u113 Z2612 113),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1169 u24 24),(R (R Z5417 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,(R (R Z6811 u44 44) u108 108),Z1974,Z1974⟩,⟨(R u113 Z2927 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,(R Z4735 u72 72),Z542,Z542⟩,⟨Z1370,(R Z5658 u96 96),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z7010,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3234 u64 64),(R (R Z7748 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,Z4951,Z907,Z907⟩,⟨(R u29 Z1566 29),Z6224,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3855,Z177,Z177⟩,⟨Z1031,(R Z5139 u96 96),Z1031,Z1031⟩,⟨Z1834,Z6584,Z1834,Z1834⟩,⟨(R Z2677 u120 120),(R Z7489 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z429,Z4422,Z429,Z429⟩,⟨Z1196,Z5480,Z1196,Z1196⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6847 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2986 124),(R (R Z7651 u24 24) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z568,(R (R Z4757 u72 72) u96 96),Z568,Z568⟩,⟨Z1409,(R (R (R Z5736 u62 62) u96 96) u126 126),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R (R Z7780 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4995,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6328 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z7415 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),(R Z3976 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R (R Z5192 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u108 108),Z6660,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,(R Z7521 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z482,(R Z4530 u96 96),Z482,Z482⟩,⟨(R u93 Z1293 93),(R Z5537 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6873 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3030 124),(R Z7674 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4800 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1441,(R (R Z5841 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u109 Z2325 109),(R (R Z7190 u24 24) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R (R Z7821 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z983,Z5073,Z983,Z983⟩,⟨Z1753,Z6432,Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R Z7435 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z4070,Z292,Z292⟩,⟨Z1133,(R Z5352 u96 96),Z1133,Z1133⟩,⟨Z1948,(R Z6780 u80 80),Z1948,Z1948⟩,⟨(R u39 Z2807 39),(R Z7573 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z504,(R (R Z4666 u62 62) u126 126),Z504,Z504⟩,⟨Z1344,(R (R Z5596 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2170,(R (R Z6952 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u124 Z3096 124),Z7707,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R (R Z4847 u62 62) u72 72) u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1475 29),Z6008,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R (R Z7237 u24 24) u64 64),Z2382,Z2382⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,(R Z4910 u96 96),Z796,Z796⟩,⟨(R u29 Z1505 29),Z6152,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R Z7303 u80 80),Z2469,Z2469⟩⟩,⟨⟨Z156,Z3826,Z156,Z156⟩,⟨Z1018,Z5114,Z1018,Z1018⟩,⟨(R Z1814 u103 103),Z6524,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z358,Z4254,Z358,Z358⟩,⟨(R Z1173 u24 24),(R Z5432 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1987 39),(R Z6821 u24 24),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2939 113),(R Z7629 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,(R Z4739 u72 72),Z546,Z546⟩,⟨Z1388,(R (R Z5678 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2229,(R (R Z7016 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3246,(R (R Z7752 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z4964 u62 62) u126 126),Z922,Z922⟩,⟨(R u93 Z1592 93),(R (R Z6265 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1035,(R (R (R Z5146 u62 62) u96 96) u126 126),Z1035,Z1035⟩,⟨Z1847,(R Z6600 u64 64),Z1847,Z1847⟩,⟨Z2705,(R (R Z7494 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1200,(R (R Z5497 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z6856 u44 44) u108 108),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z2997 u126 126),(R Z7661 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z576,(R Z4763 u72 72),Z576,Z576⟩,⟨Z1414,(R Z5742 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R Z7114 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R (R Z7798 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,(R Z5003 u96 96),Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6348 u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z249,(R (R Z4006 u72 72) u96 96),Z249,Z249⟩,⟨Z1091,(R Z5316 u96 96),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z6719 u24 24),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2783 u120 120),Z7533,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z489,(R (R (R Z4546 u62 62) u96 96) u126 126),Z489,Z489⟩,⟨Z1321,(R (R Z5557 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6909,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4813 u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1448 124),(R (R Z5862 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2331 45),(R Z7194 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3408,(R (R Z7825 u44 44) u108 108),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z5081,Z988,Z988⟩,⟨Z1759,(R Z6451 u24 24),Z1759,Z1759⟩,⟨Z2575,(R Z7439 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z4094,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1137,(R Z5364 u96 96),Z1137,Z1137⟩,⟨Z1956,(R Z6787 u80 80),Z1956,Z1956⟩,⟨(R Z2835 u120 120),(R (R Z7577 u24 24) u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z508,(R (R Z4686 u62 62) u126 126),Z508,Z508⟩,⟨Z1349,(R Z5607 u96 96),Z1349,Z1349⟩,⟨Z2180,(R Z6974 u24 24),Z2180,Z2180⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7715 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4852 u72 72) u96 96),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1483 29),Z6036,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7247 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4920,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R Z6175 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7332 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z161,Z3832,Z161,Z161⟩,⟨Z1022,(R (R Z5125 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1819,(R (R Z6544 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u56 Z2635 56),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z368,Z4314,Z368,Z368⟩,⟨Z1181,(R Z5443 u96 96),Z1181,Z1181⟩,⟨(R u39 Z1999 39),(R Z6825 u24 24),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2966,(R Z7638 u24 24),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),(R Z4746 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,(R (R Z5696 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2235,(R (R Z7020 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3261,Z7760,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z4977 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1627 u24 24),(R (R Z6303 u24 24) u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2514 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨Z1039,(R (R Z5163 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1854,(R (R Z6629 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,(R Z4470 u96 96),Z459,Z459⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R Z5519 u62 62) u126 126),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u56 Z2046 56),(R Z6862 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3019,(R (R Z7666 u24 24) u64 64),Z3019,Z3019⟩⟩,⟨⟨Z586,(R Z4786 u72 72),Z586,Z586⟩,⟨Z1419,(R (R Z5759 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R Z5011 u96 96),Z960,Z960⟩,⟨Z1723,Z6368,Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,(R Z4016 u72 72),Z263,Z263⟩,⟨(R Z1116 u24 24),(R Z5329 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z6744,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R (R Z7547 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z496,Z4568,Z496,Z496⟩,⟨Z1328,(R (R Z5575 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R Z6935 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3079 124),(R Z7696 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4825 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1455 124),Z5964,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2338 45),(R Z7198 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5087,Z993,Z993⟩,⟨Z1763,(R Z6464 u24 24),Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z303,(R (R Z4115 u62 62) u126 126),Z303,Z303⟩,⟨Z1144,Z5373,Z1144,Z1144⟩,⟨Z1963,(R Z6794 u24 24),Z1963,Z1963⟩,⟨(R Z2839 u103 103),(R Z7587 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z512,(R (R Z4701 u62 62) u126 126),Z512,Z512⟩,⟨Z1355,Z5633,Z1355,Z1355⟩,⟨(R Z2184 u108 108),(R Z6978 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7729 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4859 u72 72),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z7271 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R Z4941 u96 96),Z883,Z883⟩,⟨(R u29 Z1554 29),(R Z6187 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z166,Z3848,Z166,Z166⟩,⟨Z1027,Z5133,Z1027,Z1027⟩,⟨Z1825,Z6564,Z1825,Z1825⟩,⟨(R u124 Z2663 124),(R (R Z7478 u64 64) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4366,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1186,(R Z5457 u96 96),Z1186,Z1186⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,⟨(R Z2970 u60 60),(R (R Z7642 u24 24) u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z562,(R Z4753 u72 72),Z562,Z562⟩,⟨Z1403,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1403,Z1403⟩,⟨(R Z2239 u108 108),(R Z7068 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,(R (R Z7776 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z4982,Z931,Z931⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6320 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R (R Z5181 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,(R (R Z6644 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u56 Z2738 56),(R (R Z7511 u24 24) u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z475,(R (R Z4506 u62 62) u126 126),Z475,Z475⟩,⟨(R u93 Z1281 93),Z5527,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2050 56),(R (R Z6866 u44 44) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3024 u60 60),(R (R (R Z7670 u24 24) u44 44) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z593,(R Z4790 u72 72),Z593,Z593⟩,⟨Z1427,(R (R Z5800 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u109 Z2319 109),(R Z7169 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7814 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,(R (R Z5040 u62 62) u126 126),Z970,Z970⟩,⟨Z1749,Z6408,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z7431 u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,(R (R (R Z4044 u62 62) u72 72) u126 126),Z282,Z282⟩,⟨Z1122,Z5342,Z1122,Z1122⟩,⟨Z1936,Z6756,Z1936,Z1936⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7567 u24 24),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨Z1336,Z5588,Z1336,Z1336⟩,⟨Z2136,(R Z6941 u80 80),Z2136,Z2136⟩,⟨(R u124 Z3087 124),Z7700,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z693,(R (R (R Z4836 u62 62) u72 72) u126 126),Z693,Z693⟩,⟨(R u29 Z1470 29),Z5996,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R Z7227 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z5093,Z1003,Z1003⟩,⟨(R u39 Z1783 39),(R Z6479 u24 24),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2602 113),(R Z7455 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4142,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1148,Z5402,Z1148,Z1148⟩,⟨Z1967,(R Z6805 u64 64),Z1967,Z1967⟩,⟨(R u56 Z2852 56),Z7601,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4730 u62 62) u126 126),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1359,(R (R Z5645 u62 62) u126 126),Z1359,Z1359⟩,⟨(R Z2188 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7741 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z788,(R (R (R Z4887 u62 62) u72 72) u126 126),Z788,Z788⟩,⟨(R u93 Z1493 93),Z6088,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7276 u44 44) u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,Z4905,Z793,Z793⟩,⟨(R u29 Z1501 29),Z6136,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2459 u64 64),(R Z7298 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z147,Z3811,Z147,Z147⟩,⟨(R Z1014 u24 24),Z5106,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1811,(R (R Z6508 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R Z7462 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4182 u62 62) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1170 u24 24),Z5424,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,Z6812,Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4736 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1380,(R (R (R Z5661 u62 62) u96 96) u126 126),Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z7011,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3235 u64 64),(R (R Z7749 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,Z4953,Z908,Z908⟩,⟨(R u29 Z1568 29),Z6228,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3857,Z181,Z181⟩,⟨Z1032,(R Z5141 u96 96),Z1032,Z1032⟩,⟨Z1837,Z6588,Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7490,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4426 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1197,Z5489,Z1197,Z1197⟩,⟨(R u39 Z2037 39),(R (R Z6849 u44 44) u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2987 124),(R Z7652 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z570,(R Z4758 u72 72),Z570,Z570⟩,⟨Z1410,(R Z5737 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z7077 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3326,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6332 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3978 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z5313,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),Z6676,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2779,(R (R Z7524 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z485,(R Z4534 u96 96),Z485,Z485⟩,⟨(R u93 Z1299 93),(R (R (R Z5540 u62 62) u96 96) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6880 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3031 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4802 u72 72) u96 96),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1442,(R (R Z5845 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7191 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3397,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z984,Z5076,Z984,Z984⟩,⟨Z1754,Z6440,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7436 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,⟨Z1134,Z5353,Z1134,Z1134⟩,⟨Z1951,(R (R Z6781 u24 24) u80 80),Z1951,Z1951⟩,⟨Z2828,(R Z7574 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R Z4667 u62 62) u126 126),Z505,Z505⟩,⟨Z1345,(R Z5601 u96 96),Z1345,Z1345⟩,⟨Z2171,(R Z6958 u64 64),Z2171,Z2171⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7711 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4848 u72 72),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1476 29),Z6012,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z7239,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z797,Z4912,Z797,Z797⟩,⟨(R u29 Z1506 29),Z6156,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R Z7304 u80 80),Z2475,Z2475⟩⟩,⟨⟨Z158,Z3829,Z158,Z158⟩,⟨Z1019,Z5115,Z1019,Z1019⟩,⟨Z1815,Z6536,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z4280,Z360,Z360⟩,⟨Z1175,Z5438,Z1175,Z1175⟩,⟨(R u39 Z1989 39),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2942,(R Z7635 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z547,(R (R Z4740 u72 72) u96 96),Z547,Z547⟩,⟨Z1389,Z5679,Z1389,Z1389⟩,⟨Z2230,(R (R Z7017 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3258,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,Z4965,Z923,Z923⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z6268 u44 44) u108 108),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2511 113),(R Z7400 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3875,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1036,(R Z5147 u96 96),Z1036,Z1036⟩,⟨Z1848,(R (R Z6601 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z7495,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4462 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,Z5498,Z1228,Z1228⟩,⟨(R u56 Z2042 56),Z6857,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2999,(R Z7662 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z577,(R (R (R Z4766 u62 62) u72 72) u126 126),Z577,Z577⟩,⟨Z1415,(R (R (R Z5745 u62 62) u96 96) u126 126),Z1415,Z1415⟩,⟨(R u45 Z2310 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3335,(R (R Z7799 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,(R Z5005 u96 96),Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7423 u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,(R (R Z4007 u72 72) u96 96),Z258,Z258⟩,⟨Z1095,Z5318,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6727,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7534,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z491,(R (R (R Z4547 u62 62) u96 96) u126 126),Z491,Z491⟩,⟨Z1322,Z5558,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R Z6932 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3035 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4815 u72 72) u96 96),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),(R (R Z5868 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2333 45),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R (R Z7828 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨Z1760,(R Z6452 u24 24),Z1760,Z1760⟩,⟨(R u49 Z2576 49),(R Z7440 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4098,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1140,(R Z5368 u96 96),Z1140,Z1140⟩,⟨Z1957,(R Z6790 u80 80),Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z7580,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z509,(R (R Z4687 u62 62) u126 126),Z509,Z509⟩,⟨Z1350,(R (R Z5615 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2181,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2181,Z2181⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7716 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4854 u72 72) u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1484 93),(R Z6044 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R (R Z7250 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4938,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z6180,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7335 u24 24),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z162,Z3842,Z162,Z162⟩,⟨Z1023,Z5126,Z1023,Z1023⟩,⟨Z1821,Z6548,Z1821,Z1821⟩,⟨(R u56 Z2647 56),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z371,Z4322,Z371,Z371⟩,⟨Z1182,(R (R Z5452 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u39 Z2000 39),(R (R Z6828 u24 24) u64 64),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7639 u24 24),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,(R (R Z5700 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2236 u108 108),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3263,(R Z7762 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z4978,Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6307 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7405 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3883,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1040,Z5173,Z1040,Z1040⟩,⟨Z1856,(R (R Z6632 u44 44) u108 108),Z1856,Z1856⟩,⟨Z2731,(R Z7506 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z465,Z4476,Z465,Z465⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z5520,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u56 Z2047 56),(R (R Z6863 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3020 u60 60),(R (R (R Z7667 u24 24) u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4787 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1421,(R (R Z5777 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R Z7807 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,(R (R Z5019 u62 62) u126 126),Z962,Z962⟩,⟨Z1735,(R (R Z6376 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R (R Z7428 u24 24) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,(R Z4030 u72 72),Z267,Z267⟩,⟨(R Z1118 u24 24),(R (R Z5338 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),(R Z6747 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2789 56),(R (R Z7550 u44 44) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z497,(R (R Z4582 u62 62) u126 126),Z497,Z497⟩,⟨Z1329,(R (R Z5579 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z6938 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3080 124),Z7697,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z671,(R Z4826 u72 72),Z671,Z671⟩,⟨(R u124 Z1459 124),(R Z5972 u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R Z7199 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5089,Z997,Z997⟩,⟨Z1765,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z4116 u62 62) u126 126),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1145,(R (R Z5380 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1964,Z6795,Z1964,Z1964⟩,⟨(R u56 Z2841 56),(R (R Z7590 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z515,(R (R Z4702 u62 62) u126 126),Z515,Z515⟩,⟨Z1356,(R (R Z5636 u62 62) u126 126),Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z6980 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7734 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R (R Z4866 u62 62) u72 72) u126 126),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1489 93),Z6068,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z7272 u44 44) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4942,Z894,Z894⟩,⟨(R u29 Z1555 29),Z6192,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z7357,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z167,Z3849,Z167,Z167⟩,⟨Z1028,(R (R Z5136 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1828,(R (R Z6573 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R Z7479 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4378 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1190,(R (R (R Z5462 u62 62) u96 96) u126 126),Z1190,Z1190⟩,⟨(R u39 Z2032 39),(R Z6838 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z7645 u24 24) u44 44) u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z565,(R Z4754 u72 72),Z565,Z565⟩,⟨Z1406,(R Z5718 u96 96),Z1406,Z1406⟩,⟨(R Z2240 u108 108),(R (R Z7070 u24 24) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,(R (R Z7777 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R (R Z6321 u44 44) u80 80) u108 108),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3966 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z5182,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1865 u108 108),(R (R Z6648 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2746 56),Z7513,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z476,(R (R Z4507 u62 62) u126 126),Z476,Z476⟩,⟨(R u93 Z1286 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,(R (R Z6867 u44 44) u108 108),Z2067,Z2067⟩,⟨(R u124 Z3026 124),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,(R Z4792 u72 72),Z594,Z594⟩,⟨Z1430,(R (R Z5805 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R Z7173 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R (R Z7818 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z971,(R (R Z5045 u62 62) u126 126),Z971,Z971⟩,⟨Z1750,Z6412,Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R Z7432 u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,(R Z4047 u72 72),Z283,Z283⟩,⟨Z1124,Z5347,Z1124,Z1124⟩,⟨Z1937,(R (R Z6757 u44 44) u108 108),Z1937,Z1937⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7570 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z501,(R (R Z4614 u62 62) u126 126),Z501,Z501⟩,⟨Z1341,Z5589,Z1341,Z1341⟩,⟨Z2156,(R Z6943 u80 80),Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R Z7704 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z694,(R Z4837 u72 72),Z694,Z694⟩,⟨(R u29 Z1471 29),Z6000,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z5095,Z1004,Z1004⟩,⟨Z1789,(R Z6480 u24 24),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z7457 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4146 u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1160,(R (R Z5406 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1969,(R Z6806 u24 24),Z1969,Z1969⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7605 u44 44) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z536,(R (R Z4731 u62 62) u126 126),Z536,Z536⟩,⟨Z1360,Z5646,Z1360,Z1360⟩,⟨Z2189,(R (R Z6994 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3211,Z7743,Z3211,Z3211⟩⟩,⟨⟨Z789,(R Z4888 u72 72),Z789,Z789⟩,⟨(R u93 Z1495 93),Z6092,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2435,Z2435⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z794,Z4906,Z794,Z794⟩,⟨(R u29 Z1502 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R (R Z7300 u44 44) u80 80) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z148,Z3813,Z148,Z148⟩,⟨Z1016,Z5110,Z1016,Z1016⟩,⟨(R Z1812 u103 103),Z6516,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),(R Z7463 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,(R (R Z4183 u62 62) u126 126),Z354,Z354⟩,⟨(R Z1171 u24 24),(R (R Z5429 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1983 39),(R Z6817 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2933 113),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4737 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R Z5662 u96 96),Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z7012,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3237,(R (R Z7750 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,(R Z4955 u96 96),Z920,Z920⟩,⟨(R u93 Z1590 93),(R Z6235 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z1033,(R Z5142 u96 96),Z1033,Z1033⟩,⟨(R Z1840 u44 44),Z6592,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2687 49),Z7491,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4430,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,(R (R Z5492 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6850,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2988 124),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z571,(R Z4759 u72 72),Z571,Z571⟩,⟨Z1411,(R Z5738 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z7095 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,Z7784,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z944,(R (R Z5000 u62 62) u126 126),Z944,Z944⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6336 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7417 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u77 77),(R Z3998 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1082 93),Z5314,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,⟨(R (R Z2781 u120 120) u126 126),Z7526,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z486,(R Z4536 u96 96),Z486,Z486⟩,⟨Z1304,(R Z5541 u96 96),Z1304,Z1304⟩,⟨(R (R Z2082 u72 72) u120 120),Z6897,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3032 124),(R Z7678 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4811 u62 62) u72 72) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),(R (R Z5852 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,(R Z7192 u80 80),Z2329,Z2329⟩,⟨Z3399,(R (R Z7823 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,(R Z5077 u96 96),Z985,Z985⟩,⟨Z1755,Z6444,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4078 u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1135,(R (R Z5361 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1953,(R Z6782 u80 80),Z1953,Z1953⟩,⟨Z2831,(R Z7575 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z506,(R (R Z4668 u62 62) u126 126),Z506,Z506⟩,⟨Z1347,(R Z5603 u96 96),Z1347,Z1347⟩,⟨Z2172,(R Z6959 u24 24),Z2172,Z2172⟩,⟨(R u124 Z3100 124),(R (R Z7712 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4849 u72 72) u96 96),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z6016,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7240,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4916,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z6164,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),(R Z7305 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z159,Z3830,Z159,Z159⟩,⟨Z1020,(R Z5116 u96 96),Z1020,Z1020⟩,⟨(R Z1817 u103 103),Z6540,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,(R (R (R Z7469 u44 44) u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z364,(R (R Z4306 u62 62) u126 126),Z364,Z364⟩,⟨Z1177,(R (R Z5441 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u39 Z1996 39),(R Z6823 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R (R (R Z7636 u24 24) u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z548,(R Z4742 u72 72),Z548,Z548⟩,⟨Z1390,(R (R Z5691 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2231,(R (R Z7018 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3259,Z7754,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z924,Z4967,Z924,Z924⟩,⟨(R u93 Z1594 93),(R Z6296 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),(R Z7401 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1037,(R (R Z5155 u62 62) u126 126),Z1037,Z1037⟩,⟨Z1850,(R (R Z6604 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z7500 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4463 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z5501 u62 62) u126 126),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u56 Z2044 56),Z6858,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3015,(R Z7663 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z579,(R Z4767 u72 72),Z579,Z579⟩,⟨Z1416,(R Z5746 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2312 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,(R (R Z7800 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5007 u96 96),Z958,Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6356 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7425 u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,(R Z4010 u72 72),Z261,Z261⟩,⟨Z1102,(R (R Z5325 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z6728,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2785 u126 126),(R (R Z7539 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z492,(R (R (R Z4548 u62 62) u96 96) u126 126),Z492,Z492⟩,⟨Z1323,(R (R Z5570 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z6933 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3044,Z7688,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4817 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,Z5902,Z1453,Z1453⟩,⟨(R u45 Z2334 45),(R Z7196 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z5083,Z991,Z991⟩,⟨Z1761,(R Z6456 u24 24),Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z7441 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4102,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1142,(R (R (R Z5371 u62 62) u96 96) u126 126),Z1142,Z1142⟩,⟨Z1961,(R (R Z6792 u64 64) u80 80),Z1961,Z1961⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7581 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z510,(R (R Z4688 u62 62) u126 126),Z510,Z510⟩,⟨Z1353,(R (R Z5623 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2182,(R Z6976 u24 24),Z2182,Z2182⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u79 Z768 79),(R (R (R (R Z4857 u62 62) u72 72) u96 96) u126 126),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1485 93),Z6052,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7258 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4939,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1552 u96 96) u126 126),Z6184,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z7336 u24 24) u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z164,Z3843,Z164,Z164⟩,⟨Z1025,(R Z5127 u96 96),Z1025,Z1025⟩,⟨Z1822,Z6552,Z1822,Z1822⟩,⟨(R Z2652 u60 60),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4362 u62 62) u126 126),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1183,Z5453,Z1183,Z1183⟩,⟨(R u39 Z2001 39),Z6831,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7640 u24 24),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1396,Z5701,Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R Z7026 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3296 124),(R (R Z7769 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z4979,Z928,Z928⟩,⟨(R Z1629 u64 64),(R Z6312 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2516 113),(R Z7407 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3884,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1041,(R (R Z5176 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1857,(R (R Z6636 u44 44) u108 108),Z1857,Z1857⟩,⟨Z2734,(R Z7507 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z471,Z4487,Z471,Z471⟩,⟨Z1254,(R Z5521 u96 96),Z1254,Z1254⟩,⟨Z2048,(R (R Z6864 u44 44) u108 108),Z2048,Z2048⟩,⟨(R Z3022 u60 60),(R (R (R Z7668 u24 24) u44 44) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4788 u72 72) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1424,(R (R Z5781 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u109 Z2316 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7808,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z967,(R (R Z5027 u62 62) u126 126),Z967,Z967⟩,⟨Z1736,Z6392,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z7429 u24 24) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z272,(R (R (R Z4042 u62 62) u72 72) u126 126),Z272,Z272⟩,⟨(R Z1119 u24 24),Z5340,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,(R Z6749 u80 80),Z1924,Z1924⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z498,(R (R Z4583 u62 62) u126 126),Z498,Z498⟩,⟨Z1330,(R (R Z5586 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3083 124),(R (R Z7698 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z682,(R (R Z4827 u72 72) u96 96),Z682,Z682⟩,⟨(R Z1460 u96 96),(R Z5984 u24 24),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2357 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z5090,Z998,Z998⟩,⟨(R u39 Z1770 39),(R Z6472 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z306,Z4118,Z306,Z306⟩,⟨Z1146,Z5385,Z1146,Z1146⟩,⟨Z1965,(R (R Z6799 u44 44) u108 108),Z1965,Z1965⟩,⟨(R u56 Z2843 56),Z7592,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z516,(R (R Z4703 u62 62) u126 126),Z516,Z516⟩,⟨Z1357,(R (R Z5641 u62 62) u126 126),Z1357,Z1357⟩,⟨(R Z2186 u108 108),(R (R Z6981 u24 24) u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7735,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R (R Z4874 u62 62) u72 72) u126 126),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R (R Z7273 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4947,Z905,Z905⟩,⟨(R u29 Z1557 29),Z6200,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z175,Z3852,Z175,Z175⟩,⟨Z1029,Z5137,Z1029,Z1029⟩,⟨Z1830,(R (R Z6576 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u124 Z2669 124),(R (R Z7485 u64 64) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4414 u62 62) u126 126),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1193,(R (R Z5471 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6841 u44 44) u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2975 124),(R Z7647 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z566,(R Z4755 u72 72),Z566,Z566⟩,⟨Z1407,(R (R (R Z5723 u62 62) u96 96) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z7071 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R (R Z7778 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,(R (R Z4989 u62 62) u126 126),Z933,Z933⟩,⟨Z1659,(R (R (R Z6323 u44 44) u80 80) u108 108),Z1659,Z1659⟩,⟨(R u113 Z2520 113),(R Z7412 u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3970,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1866 u108 108),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2750 56),(R (R Z7515 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z478,(R (R Z4508 u62 62) u126 126),Z478,Z478⟩,⟨(R u93 Z1287 93),Z5531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3028 124),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z599,(R (R (R Z4797 u62 62) u72 72) u126 126),Z599,Z599⟩,⟨(R Z1435 u60 60),(R (R Z5809 u62 62) u126 126),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,(R (R Z7819 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R Z5049 u62 62) u126 126),Z979,Z979⟩,⟨Z1751,Z6416,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z4050,Z290,Z290⟩,⟨Z1125,(R (R Z5350 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1943,(R (R Z6772 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u56 Z2796 56),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z502,(R (R Z4615 u62 62) u126 126),Z502,Z502⟩,⟨Z1342,Z5591,Z1342,Z1342⟩,⟨(R Z2158 u44 44),(R (R Z6945 u64 64) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3091 124),(R (R Z7705 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z695,(R (R Z4838 u72 72) u96 96),Z695,Z695⟩,⟨(R u29 Z1472 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),(R Z7233 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z5100 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1799,(R Z6484 u24 24),Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z7459 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u15 15),Z4162,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1161,(R (R Z5410 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1971,Z6807,Z1971,Z1971⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7606,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4732 u62 62) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1368,(R (R Z5652 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2203,(R (R Z7002 u44 44) u108 108),Z2203,Z2203⟩,⟨(R Z3232 u64 64),Z7744,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z790,(R (R (R Z4892 u62 62) u72 72) u126 126),Z790,Z790⟩,⟨(R u93 Z1497 93),Z6096,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7291 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z795,Z4907,Z795,Z795⟩,⟨(R u29 Z1503 29),Z6148,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7301 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z150,Z3823,Z150,Z150⟩,⟨Z1017,(R (R Z5113 u62 62) u126 126),Z1017,Z1017⟩,⟨(R Z1813 u103 103),Z6520,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7465 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z355,(R (R Z4184 u62 62) u126 126),Z355,Z355⟩,⟨(R Z1172 u24 24),Z5431,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1984 39),(R Z6818 u24 24),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2934 113),(R Z7622 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4738 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1383,(R (R Z5670 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2215,Z7013,Z2215,Z2215⟩,⟨Z3242,(R (R Z7751 u44 44) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4957,Z921,Z921⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6260,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2509 113),(R Z7398 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1034,(R Z5143 u96 96),Z1034,Z1034⟩,⟨Z1845,Z6596,Z1845,Z1845⟩,⟨(R u49 Z2688 49),Z7492,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4442,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,Z5493,Z1199,Z1199⟩,⟨(R u39 Z2039 39),Z6852,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2992,(R (R (R Z7660 u24 24) u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z573,(R Z4761 u72 72),Z573,Z573⟩,⟨Z1413,(R (R (R Z5741 u62 62) u96 96) u126 126),Z1413,Z1413⟩,⟨(R u45 Z2305 45),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,(R (R Z7797 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z953,Z5001,Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6340 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7419 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,(R Z4002 u72 72),Z247,Z247⟩,⟨(R u93 Z1083 93),Z5315,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6696,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7532 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z488,(R (R (R Z4545 u62 62) u96 96) u126 126),Z488,Z488⟩,⟨Z1307,Z5550,Z1307,Z1307⟩,⟨Z2083,(R Z6902 u80 80),Z2083,Z2083⟩,⟨(R u124 Z3033 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4812 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R (R Z5855 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R Z7193 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3403,(R (R Z7824 u44 44) u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,Z5079,Z986,Z986⟩,⟨Z1756,(R Z6449 u24 24),Z1756,Z1756⟩,⟨Z2574,(R Z7438 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z295 u72 72),(R Z4080 u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1136,(R Z5363 u96 96),Z1136,Z1136⟩,⟨Z1954,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7576 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z507,Z4671,Z507,Z507⟩,⟨Z1348,(R (R (R Z5606 u62 62) u96 96) u126 126),Z1348,Z1348⟩,⟨Z2179,(R (R Z6964 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7714 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4850 u72 72) u96 96),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1480 29),Z6020,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2385 45),(R (R Z7241 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4919 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z6172,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7320 u24 24),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z160,Z3831,Z160,Z160⟩,⟨Z1021,Z5122,Z1021,Z1021⟩,⟨Z1818,(R (R Z6541 u44 44) u108 108),Z1818,Z1818⟩,⟨Z2628,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z366,(R (R Z4308 u62 62) u126 126),Z366,Z366⟩,⟨Z1180,Z5442,Z1180,Z1180⟩,⟨(R u39 Z1998 39),(R Z6824 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2956,(R Z7637 u24 24),Z2956,Z2956⟩⟩,⟨⟨(R u79 Z550 79),(R Z4744 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1391,Z5692,Z1391,Z1391⟩,⟨Z2232,(R (R Z7019 u44 44) u108 108),Z2232,Z2232⟩,⟨Z3260,(R Z7758 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,(R Z4968 u96 96),Z925,Z925⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6300 u80 80),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2513 113),(R Z7402 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1038,Z5158,Z1038,Z1038⟩,⟨Z1851,(R Z6625 u64 64),Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R Z7501 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4466,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5508 u62 62) u126 126),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2045,Z6860,Z2045,Z2045⟩,⟨Z3018,(R Z7665 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z582,(R Z4784 u72 72),Z582,Z582⟩,⟨Z1418,(R (R (R Z5752 u62 62) u96 96) u126 126),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7801 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,(R (R (R Z5010 u62 62) u96 96) u126 126),Z959,Z959⟩,⟨Z1712,Z6360,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R (R Z7426 u24 24) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,(R Z4011 u72 72),Z262,Z262⟩,⟨Z1114,Z5326,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R (R Z6741 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7546 u44 44) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z495,(R Z4550 u96 96),Z495,Z495⟩,⟨Z1327,Z5571,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z6934 u24 24) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3051,(R (R Z7690 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1454 124),(R (R Z5926 u44 44) u108 108),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2336 45),(R Z7197 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3433,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5086 u62 62) u126 126),Z992,Z992⟩,⟨Z1762,(R Z6460 u24 24),Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R Z7442 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,(R (R Z4114 u62 62) u126 126),Z300,Z300⟩,⟨Z1143,(R Z5372 u96 96),Z1143,Z1143⟩,⟨Z1962,Z6793,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),Z7582,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z511,Z4692,Z511,Z511⟩,⟨Z1354,Z5624,Z1354,Z1354⟩,⟨(R Z2183 u108 108),(R Z6977 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3105,(R Z7722 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4858 u72 72) u96 96),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1486 93),(R Z6056 u24 24),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z7266,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4940,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z6185 u24 24),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z7341 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z165,Z3847,Z165,Z165⟩,⟨Z1026,Z5129,Z1026,Z1026⟩,⟨Z1824,Z6556,Z1824,Z1824⟩,⟨(R u124 Z2662 124),(R Z7475 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4363 u62 62) u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1184,(R Z5455 u96 96),Z1184,Z1184⟩,⟨(R u39 Z2002 39),(R (R Z6832 u44 44) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7641 u24 24),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4752 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1402,(R (R Z5707 u62 62) u126 126),Z1402,Z1402⟩,⟨(R Z2238 u108 108),(R Z7053 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),Z7771,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,(R Z4980 u96 96),Z930,Z930⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6316 u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7408 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5177,Z1042,Z1042⟩,⟨Z1860,(R (R Z6640 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u56 Z2737 56),(R Z7508 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z472,Z4494,Z472,Z472⟩,⟨(R u29 Z1255 29),Z5525,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2049 56),(R (R Z6865 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3023 u60 60),(R (R (R Z7669 u24 24) u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4789 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1425,(R (R Z5788 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z7811 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z968,Z5037,Z968,Z968⟩,⟨Z1737,(R Z6404 u24 24),Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R (R Z7430 u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,(R (R (R Z4043 u62 62) u72 72) u126 126),Z281,Z281⟩,⟨(R Z1121 u24 24),(R Z5341 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,(R Z6752 u24 24),Z1931,Z1931⟩,⟨(R u56 Z2791 56),(R Z7556 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z499,(R (R Z4584 u62 62) u126 126),Z499,Z499⟩,⟨Z1335,(R Z5587 u96 96),Z1335,Z1335⟩,⟨Z2133,(R Z6940 u80 80),Z2133,Z2133⟩,⟨(R u124 Z3085 124),Z7699,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z692,(R Z4831 u72 72),Z692,Z692⟩,⟨(R u29 Z1468 29),Z5992,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R Z7215 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R Z5091 u96 96),Z999,Z999⟩,⟨(R u39 Z1782 39),(R Z6476 u24 24),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2591 49),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 Z307 39),Z4138,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1147,(R (R Z5388 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1966,Z6800,Z1966,Z1966⟩,⟨(R u56 Z2846 56),(R (R Z7598 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z522,(R (R Z4704 u62 62) u126 126),Z522,Z522⟩,⟨Z1358,Z5642,Z1358,Z1358⟩,⟨Z2187,Z6984,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7738,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4875 u72 72),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1492 93),Z6084,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7274 u44 44) u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R (R Z4950 u62 62) u126 126),Z906,Z906⟩,⟨(R u29 Z1564 29),(R (R Z6208 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1030,(R Z5138 u96 96),Z1030,Z1030⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,⟨(R u124 Z2674 124),(R (R Z7488 u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4416 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1195,(R (R Z5479 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u39 Z2034 39),Z6843,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2976 124),(R Z7648 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z567,(R Z4756 u72 72),Z567,Z567⟩,⟨Z1408,(R Z5724 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z7073 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3321,(R (R Z7779 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R Z4991 u96 96),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7414 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3974 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5186,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),Z6656,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2759 u62 62),Z7516,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z480,Z4510,Z480,Z480⟩,⟨(R u93 Z1292 93),(R Z5535 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6869,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3029 124),(R Z7673 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z605,(R Z4798 u72 72),Z605,Z605⟩,⟨(R Z1437 u60 60),(R (R Z5816 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2323 109),(R Z7189 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,(R (R Z7820 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R (R Z5056 u62 62) u126 126),Z980,Z980⟩,⟨Z1752,(R (R Z6424 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R Z7434 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z4066,Z291,Z291⟩,⟨Z1132,Z5351,Z1132,Z1132⟩,⟨Z1946,(R Z6779 u80 80),Z1946,Z1946⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7572 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z503,(R (R Z4616 u62 62) u126 126),Z503,Z503⟩,⟨Z1343,Z5593,Z1343,Z1343⟩,⟨(R Z2159 u44 44),(R Z6947 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3093 124),Z7706,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z714,(R Z4842 u72 72),Z714,Z714⟩,⟨(R u29 Z1474 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2381 u126 126),(R Z7234 u24 24),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1009,Z5101,Z1009,Z1009⟩,⟨Z1800,(R Z6488 u24 24),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4170,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨Z1972,Z6810,Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R (R Z7612 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,(R Z4733 u72 72),Z541,Z541⟩,⟨Z1369,(R Z5654 u96 96),Z1369,Z1369⟩,⟨Z2209,(R Z7008 u64 64),Z2209,Z2209⟩,⟨(R Z3233 u64 64),(R Z7747 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z791,(R (R (R Z4896 u62 62) u72 72) u126 126),Z791,Z791⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6120,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2457 u44 44),(R Z7294 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31533 ok31533)
