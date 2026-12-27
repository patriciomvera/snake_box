import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 1080947480969068568) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1130504671472320532) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324271) (lf 101166210285606) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13490135185) (lf 918841536568459288) (lf 13490135185) (lf 13490135185)) (node (lf 64325255864357) (lf 139649520484396) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800691) (lf 17181376568) (lf 8523800691) (lf 8523800691))) (node (node (lf 10182836929063844724740) (lf 1135001675037114412) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526425) (lf 1135001672419213342) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 140746883989516) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 1153056760107286632) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362330129) (lf 131951059927056) (lf 4362330129) (lf 4362330129)) (node (lf 140750441922744) (lf 1008905279020630068) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 9002893894868871446548) (lf 7047274535) (lf 7047274535)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 8855247886883911794712) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040648847) (lf 1130534358420930582) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 9003074048749571244070) (lf 17114718383) (lf 17114718383))) (node (node (lf 95117487743115) (lf 12080144436) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 13288824902) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 135253084520516) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30238650327047) (lf 1135007172595253302) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056383) (lf 1008923970718318622) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 9076770938758344933388) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157564758318907584)) (node (node (lf 29140078338053) (lf 9297933711458680799248) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878649893058) (lf 9372080996614564446262) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 828744798566744086) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 89619861585936) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 9371846792941266337816) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 1130504672680280102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 972886377069330480) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 25840603750407) (lf 15033720928) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 15973179502) (lf 778315) (lf 778315)) (node (lf 1693417238545760312) (lf 1153049061244076102) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1253401) (lf 139646433132611) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 9076626824669780443150) (lf 1892547) (lf 1892547)) (lf 3277079)) (node (node (lf 10846928735012479320070) (lf 8265006115321614434320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 698136016963354636) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 127553416003606) (lf 15906726059) (lf 15906726059)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 1080971122617221136) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 14362001438) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1269808) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679253) (lf 1108016358136594480) (lf 7852679253) (lf 7852679253))) (node (node (lf 3288473615) (lf 98966985670686) (lf 3288473615) (lf 3288473615)) (node (lf 4362543159) (lf 16912449620) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 140753058619496) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 135255768875116) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119309428007063) (lf 7084234350616960499728) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 8855301942174068244526) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 9076897040647423164430) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 1515685) (lf 109961363914776) (lf 1515685) (lf 1515685)) (node (lf 1044953874296258756) (lf 1130485979371716622) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091597) (lf 1153030367264423972) (lf 139104396091597) (lf 139104396091597)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 7084324427007554584600) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1130531059751780372) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 7969876236634862157862) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 1135014318682636312) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 1130512371275055172) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800631) (lf 1153040264211398712) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 99516071190675) (lf 99516071190675)) (node (lf 499755) (lf 98961684070430) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 107761535320076) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 1153056760912593012) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6509764625) (lf 810727101253795856) (lf 6509764625) (lf 6509764625)) (node (lf 614467) (lf 9298239976024551850036) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 129752305074196) (lf 7986798631) (lf 7986798631)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 7527091320773662916632) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855441318030) (lf 90170355744804) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946225) (lf 882806686598234160) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112709673787525) (lf 12885450816) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 1044943975603830854) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986913337) (lf 9002983993249698086980) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615582834835) (lf 1080973869248479299) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 82472901722126) (lf 140752589668568) (lf 140752589668568)) (lf 3293443)) (node (node (lf 10773348923200854310916) (lf 8855220860888101011472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 1008916274136907848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 972859988790083606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511))) (node (node (node (lf 1105927) (lf 783715955024183312) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 963853888913047576) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974708232082422267924) (lf 11141341222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541480) (lf 15570108464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9961448981879765196806) (lf 16107044931) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135802505322663) (lf 131954818023496) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 16510050422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 129756868477016) (lf 1007723) (lf 1007723))) (node (node (lf 3825410071) (lf 1135039058432458864) (lf 3825410071) (lf 3825410071)) (node (lf 16980091053) (lf 8265060173910305767468) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1153030365788028942) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 88859811120685952352403462) (lf 8265060158517142978576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 747682759690207244) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 17181098006) (lf 62129722712141) (lf 62129722712141)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 1144021517400522768) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 17046683678) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 138004279394352) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 140753998102576) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 131954482479134) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 138552827412566) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1130538762775740532) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 135256305746036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878684850667668) (lf 9297843639466133225488) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325175) (lf 9298059828740921819182) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 127555698213028) (lf 123155503644696) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 1130511268139532302) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 130852890460196) (lf 130307497500845) (lf 130307497500845)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 6641611576436974796824) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 137998776008726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 118758396592166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476787339) (lf 1597470) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 109963242962996) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1130522266879852612) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 9076897063737167347768) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 98966248267922) (lf 1144009973803499566) (lf 98966248267922) (lf 98966248267922)) (node (lf 1564861) (lf 918839882200645662) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 127552744914956) (lf 1827031) (lf 1827031)) (lf 141304358772929)) (node (node (lf 303139) (lf 918813493921300496) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9371846809433940754486) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 9003056024455457079316) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 7379562404179991855128) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 11007123492) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 1062950674377408560) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918813498284261508) (lf 13423370312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508503) (lf 109964048269376) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687640) (lf 1130538759688732742) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852597337) (lf 127556637229126) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782145171) (lf 1080976073842098252) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1153012773601722382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3383707)) (node (node (lf 15369347237) (lf 9297969740255699828752) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1080976068271833164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 7305739397988488773654) (lf 15638241481) (lf 15638241481)) (lf 3424585))) (node (node (node (lf 2617434119) (lf 864780748316999696) (lf 2617434119) (lf 2617434119)) (node (lf 62125695672337) (lf 11543085086) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254343) (lf 1130531060959739942) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 16509747248) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 16913031292) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130531064315183192) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 17181638744) (lf 2056427) (lf 2056427))) (node (node (lf 5972893717) (lf 1144046255204073539) (lf 5972893717) (lf 5972893717)) (node (lf 4362592287) (lf 1135001672419541036) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 100617059360903) (lf 8855446040869469945872) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512069) (lf 891797947766325260) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 11006246948) (lf 62129722466349) (lf 62129722466349)) (lf 3391835))) (node (node (node (lf 1253511) (lf 107212584501272) (lf 1253511) (lf 1253511)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 138005084799024) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 7969885253729721565240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 139653010145376) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 90169349013516) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 9003056061838852423768) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 98965710602256) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 7084369478396991160372) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 972858889278455828) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 11745468587) (lf 774702701744472088) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1044920335231418382) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 8707836070477622345764) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674276) (lf 9297942723055982067736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 16845553686) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 134151559610406) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 11678277678) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 1130537660042870852) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 127556503011396) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1080976068271767582) (lf 2056381) (lf 2056381)) (node (lf 6510321753) (lf 135249326424076) (lf 6510321753) (lf 6510321753)) (lf 141303419248833)) (node (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 8265105215404137693238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 90170020102166) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 1351813) (lf 734170311808974864) (lf 1351813) (lf 1351813)) (node (lf 1071961176664260774) (lf 9371810764144247308312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 1130533259848810532) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 13153894448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891648401540) (lf 1335380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407855654) (lf 123158187999296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 15570526312) (lf 778333) (lf 778333)) (node (lf 1693418338862825560) (lf 135253218738246) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 963870386017198226) (lf 117653516222531) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074925) (lf 8855247897879028072492) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 140747018207246) (lf 1876163) (lf 1876163)) (lf 3195157)) (node (node (lf 125906229502117) (lf 9371765723749927010320) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1135039055815114836) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 107762206408726) (lf 7449976939) (lf 7449976939)) (lf 3440973))) (node (node (node (lf 1237127) (lf 918841536031588368) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 12885426206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 138001057775664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1098997064119550000) (lf 16577880243) (lf 16577880243))) (node (node (lf 783705509597364358) (lf 17047249022) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 135255500439656) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10268893333) (lf 6346364587667236257808) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 7084369475098456277038) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 9002983963562884136974) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 15637733541) (lf 95667712540696) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906181) (lf 1062934733606715404) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 8707691955289546227748) (lf 132507057873069) (lf 132507057873069)) (lf 3318163))) (node (node (node (lf 13490069637) (lf 810737553325326360) (lf 13490069637) (lf 13490069637)) (node (lf 31339638579237) (lf 117659287601196) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 12349300792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416615604) (lf 129754720993336) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161436819) (lf 918841537910636588) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 810742494416699422) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 828739301008605196) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 9076897081329353392216) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 112159850332176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 9298023803242437673012) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 9002839851673342902292) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 15772016811) (lf 918817891967811608) (lf 15772016811) (lf 15772016811)) (node (lf 12249124496039062568972) (lf 738675560972320788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 11140464678) (lf 1957999) (lf 1957999)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 1134990677302820888) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 1130511268542185492) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567834670) (lf 7969822193439333613606) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1646737) (lf 83568521404440) (lf 1646737) (lf 1646737)) (node (lf 64325255864341) (lf 105564793733166) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 1130537659237564472) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 8560262128882793775160) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981044251920580612) (lf 1135014320024813612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864792845495992472) (lf 1008901980485435422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 101164465455116) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 1153055660864077932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509813777) (lf 138548129792016) (lf 6509813777) (lf 6509813777)) (node (lf 140750441906360) (lf 1135006070466052148) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 108861583835156) (lf 7449927751) (lf 7449927751)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9297969744653746339864) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 1130538756467507222) (lf 16040845455) (lf 16040845455)) (node (lf 9372026984762366017710) (lf 1153052357631524902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112709673787531) (lf 12215148598) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 16845946950) (lf 6510288921) (lf 6510288921)) (node (lf 9372058511608756486326) (lf 17181474884) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 1144014371850010678) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 1144031961552699422) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 8707908114877520871436) (lf 123709958095064) (lf 123709958095064)) (lf 1157563658807279808)) (node (node (lf 55528894341157) (lf 7084333429808762830864) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 918839882737614912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161895) (lf 882787994900496406) (lf 7584161895) (lf 7584161895)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 107212047630352) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 918817892505059352) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632900) (lf 882796796832153638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 1107994367903711280) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9961376916589078724614) (lf 15033172035) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135802102669463) (lf 13422461000) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 16846274670) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 9003074066341757288518) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 1080981565829988419) (lf 1677910037) (lf 1677910037)) (node (lf 16980123837) (lf 864785692092792876) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 107761669537806) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 10847144912193109418018) (lf 8855301925681393827856) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 1130485979237498892) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 129752439291926) (lf 16040943819) (lf 16040943819)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 1134996725959720976) (lf 13355835527) (lf 13355835527)) (node (lf 3557187603) (lf 15033171998) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415315) (lf 2056240) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852679221) (lf 140753461166128) (lf 7852679221) (lf 7852679221))) (node (node (lf 3288473613) (lf 112155286855710) (lf 3288473613) (lf 3288473613)) (node (lf 3825655833) (lf 17046683732) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 1071986464089030764) (lf 2056395) (lf 2056395)) (node (lf 141304224653501) (lf 17181802604) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393365) (lf 7379382255796850196496) (lf 12416393365) (lf 12416393365)) (node (lf 12953575599) (lf 9371810776238875213870) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 675621311187435540) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 15637880997) (lf 112160387203096) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 85221681004558) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 118758262374436) (lf 139104396091565) (lf 139104396091565)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 7527046284777389129752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 1130537656821645332) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 1144021517937393688) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 13154607172) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 9003056044246666379320) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190661) (lf 819750800632234030) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 1008905279020367902) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1153029266142167052) (lf 15101321431) (lf 15101321431)) (lf 141304359002305)) (node (node (lf 6510092313) (lf 819734300642754576) (lf 6510092313) (lf 6510092313)) (node (lf 680003) (lf 9371810780636921724982) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 7896026202248525037592) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528078) (lf 137999715532836) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913457) (lf 12348489776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 13087801408) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796951) (lf 131953610063926) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441666201) (lf 1130531063107223622) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986815065) (lf 9076770969544670511172) (lf 7986815065) (lf 7986815065))) (node (node (lf 118207768879251) (lf 1144024264971190339) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 90169483231246) (lf 140752589652184) (lf 140752589652184)) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 6715425569931664982032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1135017065582329928) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1098960780235505686) (lf 16175145191) (lf 16175145191)) (lf 3342663))) (node (node (node (lf 1543626759) (lf 878297594512916496) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688721) (lf 1008889885857841176) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726246480931749908) (lf 16845684774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753663525096) (lf 15838576688) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96216999387275) (lf 16107724912) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802505322647) (lf 138551887888456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 16846340214) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 130856380121176) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 1135039055815114819) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 9298077842039919706156) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 118756785979406) (lf 1990851) (lf 1990851)) (lf 3178785)) (node (node (lf 12282355879) (lf 8855355968876922372112) (lf 12282355879) (lf 12282355879)) (node (lf 12101532535098123534404) (lf 85221546786828) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129722662989) (lf 9076770944255903072278) (lf 62129722662989) (lf 62129722662989)) (lf 3424599))) (node (node (node (lf 10268844167) (lf 10939990040) (lf 10268844167) (lf 10268844167)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 129752774836272) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 107764488110136) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 138551552344094) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 139652339056726) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 78074720927756) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 17181868148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253979) (lf 9663922192) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 91269397528596) (lf 15638241445) (lf 15638241445)) (lf 3359023)) (node (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 10403037198) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 134151425392676) (lf 139104127393965) (lf 139104127393965)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 6715398552731947221016) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1130504671606538262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 127554489745446) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 11544059948) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 1044942876092203076) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805995245751) (lf 1153056756886061112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 810731505810817156) (lf 819754099167117364) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548467) (lf 1135012667535654942) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 129751768203276) (lf 17114587351) (lf 17114587351)) (lf 141304224686305)) (node (node (lf 319523) (lf 1134986279256309776) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1008906378532257846) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1153049057888632852) (lf 15638257831) (lf 15638257831)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 864774696976515096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7718215763) (lf 16845668388) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792662171696) (lf 1071957873766367280) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046280383705464964) (lf 13691543628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 112163071557696) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311374549144) (lf 140750776918086) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852597305) (lf 129755660517446) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782145159) (lf 1135019264605519939) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 9529851918) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 12148056197) (lf 7084369458605781860368) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504384708614) (lf 9372026965513663807564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145161) (lf 101165136543766) (lf 16175145161) (lf 16175145161)) (lf 3457353))) (node (node (node (lf 4764917767) (lf 900809545336029200) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446929) (lf 11677319198) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 1062940781927301158) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 2097200) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 17046683683) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1130538760896692312) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846101) (lf 1144052852273938499) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 134149948997646) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 10403020812) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 972867685371478052) (lf 68726792233005) (lf 68726792233005)) (lf 3440987))) (node (node (node (lf 1646727) (lf 774708756306296856) (lf 1646727) (lf 1646727)) (node (lf 16308920467) (lf 109962706092076) (lf 16308920467) (lf 16308920467)) (node (lf 135804653068487) (lf 138005219033136) (lf 135804653068487) (lf 135804653068487)) (node (lf 138554908754148) (lf 9076689898154307928120) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 138554572243056) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 7969732107153134878732) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 9076843038133824847960) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 100065222246416) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 8264961099116549947444) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 101165002326036) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 11611234443) (lf 783709901133430808) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 1130531059349127182) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 1153049058962374692) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359083)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 6715425574329711493144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 972862741730230294) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 17181229094) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217674757) (lf 11677491246) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1130538759554515012) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 129755526299716) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30238650343447) (lf 1135006073083625524) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564851) (lf 1135019264605519902) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 17181016076) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157564759124345056)) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 91269531746326) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 1613957) (lf 878285499884830736) (lf 1613957) (lf 1613957)) (node (lf 1071952929991475342) (lf 900803493995544600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089988771729391762) (lf 1098968479434702884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363565) (lf 972885277557686320) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 688195) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 16846225512) (lf 761939) (lf 761939)) (node (lf 1693418338862825528) (lf 17181491270) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026202252887867526) (lf 131948912214083) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 101164599672846) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 9371954913417183887446) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133265261412394) (lf 8560172038198548529174) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457357))) (node (node (node (lf 1368199) (lf 89619862028304) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333678096) (lf 13422362654) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103366625961301253300994070) (lf 107762541953072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 1108004263508508720) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 107213926793246) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 14362001492) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1130537662458789992) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 17181769832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 7379517380278345973806) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 9076770939857856561166) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 1515687) (lf 98966247473176) (lf 1515687) (lf 1515687)) (node (lf 14564270277) (lf 1130533258238197772) (lf 14564270277) (lf 14564270277)) (node (lf 139104127639725) (lf 9002839860469435924516) (lf 139104127639725) (lf 139104127639725)) (lf 3375457))) (node (node (node (lf 1253509) (lf 819744752580083736) (lf 1253509) (lf 1253509)) (node (lf 64325255864371) (lf 123156845821996) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571222) (lf 16845832248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 130854232637496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 918828887084204062) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 9395634188) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 1153055659521900632) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080579601) (lf 9664364560) (lf 2080579601) (lf 2080579601)) (node (lf 1153027620231151800) (lf 900818887158333492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 9076626827968315326484) (lf 7449944167) (lf 7449944167)) (lf 3391797)) (node (node (lf 8633859947400709554314) (lf 83568521101336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 1130493676355878932) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856929839) (lf 1098969576328527910) (lf 62129856929839) (lf 62129856929839)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 1143997876691779608) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 1130512368053829652) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666995246) (lf 9076626837863919976486) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1646745) (lf 1080971123154092056) (lf 1646745) (lf 1646745)) (node (lf 64324987297813) (lf 109962840309806) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603593) (lf 1130538758749208632) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800679) (lf 9002983986652628320312) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 1144008874291871788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516157) (lf 1144009971319816222) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 7969822179145682452492) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 9076897093423981297774) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6510092319) (lf 139647641436176) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 1144013269855010868) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1153030366190682132) (lf 7449927719) (lf 7449927719)) (lf 3506487))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 7084369463003828371480) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528134) (lf 140747555692566) (lf 130856783528134) (lf 130856783528134)) (node (lf 1974385) (lf 9076897053841562697766) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 12214362166) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 12214501430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 972886381565771846) (lf 5973286937) (lf 5973286937)) (node (lf 7986913385) (lf 8560262135479863541828) (lf 7986913385) (lf 7986913385))) (node (node (lf 84023517438318590189256710) (lf 105558753960000) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466523) (lf 1144037459110920222) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1153051256375050252) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 7379481334988652527632) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 1080969471202066496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161893) (lf 891795194289455126) (lf 7584161893) (lf 7584161893)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 7896125281440327368728) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 1130511269750145062) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124990184) (lf 140750776483888) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9961448974183116652550) (lf 15033983072) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 117661166649416) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 16375832692) (lf 680011) (lf 680011)) (node (lf 1040507) (lf 1153055658313941062) (lf 1040507) (lf 1040507))) (node (node (lf 31337759301653) (lf 1135024762163740739) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 8855301941074556616748) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 8560172033800502018062) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 10847144907794593103878) (lf 9298023783451228373008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 738675560435449868) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 134150485868566) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473749))) (node (node (node (lf 11208417415) (lf 1135014318145765392) (lf 11208417415) (lf 11208417415)) (node (lf 7717969971) (lf 16107044894) (lf 7717969971) (lf 7717969971)) (node (lf 119311441748119) (lf 138003205521456) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 1108019656671526960) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956877) (lf 112163272884254) (lf 9731956877) (lf 9731956877)) (node (lf 35737953542169) (lf 123159664394326) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 1130537662727225452) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 134156391448686) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563877013) (lf 684626313834856464) (lf 14563877013) (lf 14563877013)) (node (lf 17114341567) (lf 7896107279136445759534) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 90169885884436) (lf 15906709733) (lf 15906709733)) (lf 3375405)) (node (node (lf 1908901) (lf 10201235480) (lf 1908901) (lf 1908901)) (node (lf 7181279307) (lf 1130504671069667342) (lf 7181279307) (lf 7181279307)) (node (lf 132507057627309) (lf 127554355527716) (lf 132507057627309) (lf 132507057627309)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 8264916047727113371672) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 738675561106538518) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192058031) (lf 7969885243834116915238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476770955) (lf 1335326) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 100067638165556) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288983) (lf 16845930564) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 9076843020541638803512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810731505810817156) (lf 1080959579020197934) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417835) (lf 1135006070465789982) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 108861046964236) (lf 1843423) (lf 1843423)) (lf 141304358904033)) (node (node (lf 6510092305) (lf 864770297587548176) (lf 6510092305) (lf 6510092305)) (node (lf 1614019) (lf 7896107283534492270646) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 17181081620) (lf 16040927463) (lf 16040927463)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 1130504672546062372) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695729) (lf 972878680487821360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 13423108168) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622395033) (lf 1130534361642156102) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986815033) (lf 1153056757691367492) (lf 7986815033) (lf 7986815033))) (node (node (lf 118207768879239) (lf 112155823800387) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 747675606690611214) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 12148121765) (lf 7084360451406527102992) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504451858498) (lf 9372026963314640552008) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257865) (lf 1107967979624464406) (lf 15638257865) (lf 15638257865)) (lf 3375433))) (node (node (node (lf 2617368583) (lf 810737552788455440) (lf 2617368583) (lf 2617368583)) (node (lf 35737416605713) (lf 1134990677303263256) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400518164) (lf 1130522264866586662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 15972810800) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 16912769148) (lf 9731956875) (lf 9731956875)) (node (lf 135801968320663) (lf 139651399532616) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 2097403) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 134154915053656) (lf 2089211) (lf 2089211))) (node (node (lf 48932092846103) (lf 1135039060579942512) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592311) (lf 9371864818334892130348) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819)) (lf 3244321)) (node (node (lf 11745419399) (lf 9298077826646756917264) (lf 11745419399) (lf 11745419399)) (node (lf 1477229061188665412) (lf 137998104920076) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 68727060930637) (lf 91270471270436) (lf 68727060930637) (lf 68727060930637)) (lf 3490135))) (node (node (node (lf 1187975) (lf 10201096216) (lf 1187975) (lf 1187975)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 138004547862576) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 8560172056890246201400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422740499) (lf 139651063988254) (lf 3422740499) (lf 3422740499)) (node (lf 11511056563710617616408) (lf 131956428636256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 82472767504396) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 17181884534) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221203) (lf 94567664025616) (lf 221203) (lf 221203)) (node (lf 1144019871287656622) (lf 8855355985369596788782) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443613413) (lf 828743699055116308) (lf 16443613413) (lf 16443613413)) (lf 3408175)) (node (node (lf 3154485291) (lf 138548666662936) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 16845488142) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167116) (lf 135250937036836) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 7084333434206809341976) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 1130512368188047382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 129753513033766) (lf 17114718443) (lf 17114718443))) (node (node (lf 7453250302387237781643) (lf 11543273516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 12080283700) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 1130531062973005892) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323415) (lf 108864805060676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 98966046916740) (lf 98966985932852) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 1144019866924613662) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 130851279847436) (lf 2089183) (lf 2089183)) (lf 141304224686273)) (node (node (lf 417827) (lf 1143993478645268496) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1080963973643927606) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 9003074038853966594068) (lf 16577847527) (lf 16577847527)) (lf 3473729))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 8855301930079440338968) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1044925283906158628) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138928) (lf 1098979471933243440) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 918828891648401546) (lf 13690830915) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633159703) (lf 12885590080) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 14496784472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852466233) (lf 130855172161606) (lf 7852466233) (lf 7852466233))) (node (node (lf 819738705199775878) (lf 1135019269370642508) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 1098956382188994574) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 15369412773) (lf 7379517363785671557136) (lf 15369412773) (lf 15369412773)) (node (lf 14430052551) (lf 9372081008709192351820) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110461640) (lf 7969822184643240591382) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375437))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 4765048839) (lf 4765048839)) (node (lf 11215908654132681342992) (lf 12080021534) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426915254295) (lf 1130537658029604902) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1044953867785797680) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 17046986878) (lf 11745222795) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 140751984877656) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 130857453863016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5973155865) (lf 83572547584016) (lf 5973155865) (lf 5973155865)) (node (lf 4228309039) (lf 9372026947921477763116) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 135249460641806) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 12416508069) (lf 10200793112) (lf 12416508069) (lf 12416508069)) (node (lf 14564270279) (lf 16845471756) (lf 14564270279) (lf 14564270279)) (node (lf 110016382146554406048989228) (lf 1098968476816900132) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473755))) (node (node (node (lf 10268844165) (lf 783709901133471768) (lf 10268844165) (lf 10268844165)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1130511270958104632) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 118759604551736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 139654083887216) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 9002749775282748817420) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 1153049062452035672) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080563215) (lf 105562780467216) (lf 2080563215) (lf 2080563215)) (node (lf 141300197744825) (lf 7527136372163099492404) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 8707691946493453205524) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 15772000427) (lf 819738698689265688) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153092) (lf 1130537656418992142) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298226494919463764140) (lf 9003074047650059616292) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457387)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674252) (lf 7084360455804573614104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 1044920335768289302) (lf 16040681615) (lf 16040681615)) (node (lf 140203773452463) (lf 9076770953051996094502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270329483274) (lf 13087653934) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 140750642700356) (lf 48933972287513) (lf 48933972287513)) (node (lf 1144050111280234678) (lf 130855037943876) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47830836387863) (lf 900819991971561526) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564843) (lf 123151745450014) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 8707836057283482812428) (lf 141302345490649) (lf 141302345490649)) (lf 1157564759124345024)) (node (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 9371954895824997842998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 7969741119849947774998) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 8265042148516679974936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1130537657895387172) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 1107993268392067120) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 25840603766799) (lf 1597524) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104703966975552176150) (lf 138551351017536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 15838961772) (lf 761931) (lf 761931)) (node (lf 1693418338862694456) (lf 8560262136579375169606) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 963870386017198214) (lf 138549404860500) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107757) (lf 819749695819005996) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 7969822180245194080270) (lf 1925351) (lf 1925351)) (lf 3162391)) (node (node (lf 30239724199943) (lf 7527136352371890192400) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 9372026971011221946454) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 108861718052886) (lf 16040960235) (lf 16040960235)) (lf 3490125))) (node (node (node (lf 1630343) (lf 963877532305375248) (lf 1630343) (lf 1630343)) (node (lf 11216124835161333661712) (lf 13690830878) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 138001863180336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 1108013059601662000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973581) (lf 95668450738206) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813337) (lf 15033172052) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 1108013062084804712) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 130857722298476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416393367) (lf 6641512492847125954576) (lf 12416393367) (lf 12416393367)) (node (lf 8523341871) (lf 7896026214343152943150) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1153049057485979662) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 15637880999) (lf 100065759117336) (lf 15637880999) (lf 15637880999)) (node (lf 15638012101) (lf 1071941932861472780) (lf 15638012101) (lf 15638012101)) (node (lf 130307900154029) (lf 107763145932836) (lf 130307900154029) (lf 130307900154029)) (lf 3408225))) (node (node (node (lf 1646725) (lf 900809545872900120) (lf 1646725) (lf 1646725)) (node (lf 64324987412517) (lf 131952938975276) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 1130522266074546232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138554908639412) (lf 134152767569976) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1220629) (lf 1080958479508570156) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 1008900880973791262) (lf 106115288703129) (lf 106115288703129)) (node (lf 138553499295948) (lf 972854491231944716) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304358887647) (lf 9076897090125446414440) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362330137) (lf 117657408552976) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 8855355988668131672116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 107762072190996) (lf 7986815079) (lf 7986815079)) (lf 3424565)) (node (node (lf 1417261) (lf 963853888912605208) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1130494775867523092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856897071) (lf 1107976775717486630) (lf 62129856897071) (lf 62129856897071)) (lf 3309935))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 6641602569237720039448) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 10403086356) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541540398) (lf 107763280150566) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 900803498022584452) (lf 1134996726496591896) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401685) (lf 891820488761327684) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 9076770962947600744504) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981059645284720644) (lf 1144021519279570988) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 499763) (lf 864790088797028382) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 8707691942095406694412) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 1153056760509939822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362280977) (lf 783705503086919696) (lf 4362280977) (lf 4362280977)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 127553281785876) (lf 7986798663) (lf 7986798663)) (lf 3178809))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 7379517368183718068248) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059348295822) (lf 1130494776941264932) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946281) (lf 1153055656166457382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743109) (lf 12886237248) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1130522267014070342) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 8707836088069808390212) (lf 7986913369) (lf 7986913369))) (node (node (lf 84023517546404981246148614) (lf 109956800512067) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 1135039055815114782) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 675618012652552206) (lf 140752589668572) (lf 140752589668572)) (lf 3195139)) (node (node (lf 10773348927599370608674) (lf 7895990169053459496976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 1135012667535818816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 10066722838) (lf 7584161865) (lf 7584161865)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 878296495001272336) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 9298077831044803428376) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 1130512369261789222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 14496235568) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961448981879765196810) (lf 16107462768) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135801968418967) (lf 123158724870216) (lf 135801968418967) (lf 135801968418967)) (node (lf 614427) (lf 16846323828) (lf 614427) (lf 614427)) (node (lf 1007731) (lf 127557845188696) (lf 1007731) (lf 1007731))) (node (node (lf 48929945346069) (lf 1144031961552699459) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 918828887621337132) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 108861181181966) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 10847144912192639614982) (lf 9371810759746200797200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 1130493675819008012) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 1144003925214478352) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 16912449566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122610110881991) (lf 127553751547952) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 140753863868464) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731948684) (lf 5637693470) (lf 9731948684) (lf 9731948684)) (node (lf 4362543157) (lf 131955757547606) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 1130538762373087342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 135255903092846) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14564139161) (lf 8855121781696298680336) (lf 14564139161) (lf 14564139161)) (node (lf 12819292335) (lf 8855337970971087274030) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 8707601874500905631764) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 1908921) (lf 117657945423896) (lf 1908921) (lf 1908921)) (node (lf 1679563) (lf 882790748645785614) (lf 1679563) (lf 1679563)) (node (lf 139104127590573) (lf 129753378816036) (lf 139104127590573) (lf 139104127590573)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 9297933715856727310360) (lf 130303739125901) (lf 130303739125901)) (node (lf 990904631520952460) (lf 85222217875478) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 1153030367398641702) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 548894) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 972885282054144068) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421719) (lf 9003074058645175894072) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 83572884127876) (lf 1135002774548742190) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558540946620442) (lf 1008906378532012062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 118756651761676) (lf 17114603743) (lf 17114603743)) (lf 141304358904001)) (node (node (lf 10625756967207314849808) (lf 900799095143383056) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1630403) (lf 8855337975369133785142) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9002983966861419020308) (lf 16577798375) (lf 16577798375)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 8855256894083166552088) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 1130512369127571492) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662171752) (lf 1044936275599491120) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774698310208405636) (lf 13422362691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424767508519) (lf 139650191573046) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 1130537660177088582) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986683961) (lf 118760544075846) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782161559) (lf 112163272949836) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 8855220876281263800364) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 91268994875406) (lf 876645) (lf 876645)) (lf 3547567)) (node (node (lf 11611185285) (lf 810727103401459728) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 9372081006510169096264) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145189) (lf 140747555078166) (lf 16175145189) (lf 16175145189)) (lf 3408201))) (node (node (node (lf 4764852231) (lf 819744752043212816) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 8265105198911463276568) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1044926383417786406) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 16375513136) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010591510958326464662) (lf 13690896460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1044953871208480856) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 135254426697816) (lf 2056435) (lf 2056435))) (node (node (lf 3825410069) (lf 1144046257687216240) (lf 3825410069) (lf 3825410069)) (node (lf 4362592303) (lf 1080958476085788716) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 129751902421006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 15503581351) (lf 1134986279256752144) (lf 15503581351) (lf 15503581351)) (node (lf 1477237858288345156) (lf 882790748511567884) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 68727060930605) (lf 828752495148138532) (lf 68727060930605) (lf 68727060930605)) (lf 3359067))) (node (node (node (lf 13490069639) (lf 13087473688) (lf 13490069639) (lf 13490069639)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 134150821412912) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 108863999754296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 6789140486433576091660) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 8707908156658962727000) (lf 2089087) (lf 2089087))) (node (node (lf 221195) (lf 95667175669776) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 1080959575597416494) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 9932505108) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 7181033515) (lf 139648178307096) (lf 7181033515) (lf 7181033515)) (node (lf 1663115) (lf 1130522263255973902) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167084) (lf 17181212708) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 7379481339386699038744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097415308) (lf 10403102742) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773485231) (lf 130853024677926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 1130533261996294212) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310192311) (lf 118760409858116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 98966248267908) (lf 1008905283517022260) (lf 98966248267908) (lf 98966248267908)) (node (lf 1548443) (lf 1008918473160097822) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 134149814779916) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 1351843) (lf 6420241635954756255760) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 1135007169977679926) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 1153055654958497812) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 1220741) (lf 684626310546522128) (lf 1220741) (lf 1220741)) (node (lf 855780147877691534) (lf 9298023787849274884120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 1062939682415673380) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921200) (lf 1107986671322202160) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 117660629778496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866572952) (lf 16846094424) (lf 123159866572952) (lf 123159866572952)) (node (lf 7047159865) (lf 134153707094086) (lf 7047159865) (lf 7047159865))) (node (node (lf 963853893275631750) (lf 1144026468625399884) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389140541) (lf 8264952087519248678956) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1107963581577953294) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 99517413499013) (lf 9297978747454954586128) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 1135030259721961556) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 9076626829067826954262) (lf 1925227) (lf 1925227)) (lf 3391821))) (node (node (node (lf 1171591) (lf 918823943845543952) (lf 1171591) (lf 1171591)) (node (lf 11216124835161333678124) (lf 12214255646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426780905495) (lf 1130538757541249062) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1062968266563715120) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 134155988795496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10330573028832560988180) (lf 684626310210977808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 9372080991117006307372) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 17181032462) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 1368229) (lf 94568200896536) (lf 1368229) (lf 1368229)) (node (lf 15638012103) (lf 1044920335097200652) (lf 15638012103) (lf 15638012103)) (node (lf 110016824868412175078228012) (lf 101166076067876) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490139))) (node (node (node (lf 1187973) (lf 783715955561054232) (lf 1187973) (lf 1187973)) (node (lf 1482805) (lf 11543412780) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1130512370469748792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908754100) (lf 127555697705016) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 783720896249823262) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 91268860657676) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 9076870059731589120088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112407) (lf 109960827043856) (lf 4228112407) (lf 4228112407)) (node (lf 141300197728441) (lf 864790090139303988) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 8781478922788425629716) (lf 15369543845) (lf 15369543845)) (lf 3195187)) (node (node (lf 11745452171) (lf 900803493189894168) (lf 11745452171) (lf 11745452171)) (node (lf 12249052438445024641036) (lf 1130538755930636302) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298240007367613317292) (lf 1153055656032239652) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 7379508360984463310872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 1130531059885998102) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 1153049059096592422) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 12080930868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 140754334285892) (lf 5973385241) (lf 5973385241)) (node (lf 1112522164304265398) (lf 134153572876356) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447000599) (lf 1008906383028650038) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564827) (lf 138546787287070) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 9002983962463372509196) (lf 141302345474265) (lf 141302345474265)) (lf 1157564759124213952)) (node (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9372026953419035902006) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 9076545764274534137878) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 9298059816646293913624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 137999849750566) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 13288128560) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 25840603750411) (lf 14362001475) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 139650862661696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778323) (lf 16846258284) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 9003056051943247773766) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 963870385950048390) (lf 138546787287107) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 9002839848374808018958) (lf 1990887) (lf 1990887)) (lf 3211543)) (node (node (lf 56628540203047) (lf 864770298930003984) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 9372081028500401651824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 118757322850326) (lf 15906726091) (lf 15906726091)) (lf 3375445))) (node (node (node (lf 10134610055) (lf 1008895936393117712) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 688158) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 138001997414448) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 140753058463792) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 107214061027358) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 16107044948) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 134156257230956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14563877015) (lf 6715299469142098378768) (lf 14563877015) (lf 14563877015)) (node (lf 8523341855) (lf 9371765740242601426990) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 1153052356020912142) (lf 7852564549) (lf 7852564549)) (lf 3260711)) (node (node (lf 1908903) (lf 105563317338136) (lf 1908903) (lf 1908903)) (node (lf 15638143177) (lf 1130537656284774412) (lf 15638143177) (lf 15638143177)) (node (lf 132507057823917) (lf 108862657576996) (lf 132507057823917) (lf 132507057823917)) (lf 3440993))) (node (node (node (lf 1253521) (lf 900803493190197272) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 138550008840236) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1130531062167699512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 135252279214136) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 1080971124496269356) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1080958476085461022) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 1098955282677366796) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887615) (lf 1153055660595642472) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509813785) (lf 123154966773776) (lf 6509813785) (lf 6509813785)) (node (lf 140750441922748) (lf 9298077846437966217268) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 7969876226739257507860) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 24741897609229) (lf 1008889885857398808) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601103884) (lf 85222083657748) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826572574767) (lf 140748628820006) (lf 69826572574767) (lf 69826572574767)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p29258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ff6788830102193fde15781c69fe308944d14fe186c60de2392c7251f871e8c1d74fbb8032153a77cc58b075f0e1c1d743a1871a0e8275fcebf0d661ac47434ebf9d221adc77c4ebd870e01541d84e83871a00ec1d44cc58d521a9c7414407808a043a200c1990b32153a146c56f0c760a342c68fc2851b101c2f5856f0c763f8420385eb0ade18ec7f88401051a33147dd856f00760e347e38ebd07a20e9a75ecebf0d4e3af27f4c50d084d10061a08379080210242f5856f0c763fe47f48ffb1fee0eac2134fe980760e3404183a69f7733142038401081217ac2b7863b1f763fa42c68ed89fc31bfc38d850d1fc13fee02b8fb69ff3078410b4fe98ade1024662863b0bd610042038fbb1db23f0e1ee85b493633f0c4d88665135d3f0e333866b139d3eee1c686fb0b2a3f0c7f4817102e60c7c19484db032e011c7dd4ff18e461c7437e8fe0998b101c20084090bd615bc1c6828d0c7633147e18ff11dd21ac47e38ece8eeb20343ba4ff78dfa143438d4ff58b5207147f9cf250fd53fc635586a51f8e3b327f7c8170ee13fb60718d16905320a441587be9fd707c411b4c0b990609fc6054fe98e3a188c1a08f869fcf015c2134fe588863f8e41087c3902a1f0a7f0cfc70a453f2672786a51ca13f1e1c683db1f8b00ec1d34fc38df6165438e871b0c460d040f8850d042e065c7dfc54f0d9e195c2734cc5880210242b7838d051a18ec0b88173062e0c7c19484db042e065c0238cc50df616547ddcfc90a9d33167dd8cc48ca70e1c0c986529f771a9466446538eb21e8c0e3868b07610a3631d856d0dbe17b42f7828d0812100420386530d9a3eec20486df0ada19f41948f348ca71c7438d87111f86147433e86730ca60c7c19483411f7e3d1232ac6550ce50a362b6863b0dbe17b41468fc50dfe3f1a7efc34f06e53f7641088138d7a1cae39588129fb713bc36a4fd9870a0e621d6c38707593f5e40b87a29fab294c0bf89d89fa706440d44fcf9562296c0be89e08daf1b0c36b4fb980b2021a146cfc50dfa0a342b6863b0dbe17b42f780ad080a02942058fb902e219cc2a5854d1f9e00927e8c05700ba109a7e7c6fb0dfa01c42708fce8dab1b0c36a4fcf80b201740398fcd890212ca7e5c58d0b693f16146863b0ada1b7c2f785ed0e36147428f8fc502e205cc18f832909ca103c05686731f9314fc2a5854d0c46009406b823700d2109a7e2c6df0c761c6c28f851d1efe15b42028fb98ce6194e3678fb8851b18ec2b686df0bda0a3438d84f71f850a362b6863b0dbe1bf437f828d09a6148c7e2428d8dfe1bf4366863b0ada1b7c2f785ed1f921014205820f042a148c273832f0e46194c1bc828d0ce93f2637f856d0c761b7c2f68fc79efa13dc7e2c7231e2219f27dec56d0ce53eee36f856d0c7610042038fbd1f861bf47dd4fc38e363f0628685229f7f0a5c10b4fbd8dbe18ec7de851d0dfa1c6a7dec56d0802101c7ddc6731f73194c2734fb783e2024406c4fb581de043a05ac0b5001a02e27d9c6cd0a261a5c3814faf8d8a1a1c37846eb867a174c36d44bd8d9a0d9428787110e0616541a184f90dd616f408b43ff8a1e3eba1fcc3f9097a0ffa7d8c4eb092e146a78dc4f50b9a3c6a7d7c6cd0e223eb61b287049f5727ac0bd8a649f5306240c189d49f4f27a40c38ab8870713ec37541178d961ba437586510ada153a088c111001e045a1c0c38306220e027d2c0450745395678a87da9c5f395471786af1cb93e8e7d18e2d0d5a396a7d1c6b70d5638da7d0c36b0e0d3e7e2b483a09f3b15640d44f9b85a609a408a4f9988d60efa7cbc59b0ca20b0c34f4f9584e20cba702ce030d5638127c9c6b70d5a38727c8c26905a13e3e7c78e751cee1aac73f4f8f9f1e3b1c3578ed89f1f1adc3568ece9f1b03bc09d47078d9a1c1a7c5c38d032e011c0124f898ade101c1d44f8783e2085a3fcc8170ff13e162bb804707493e0e3ec87a08ea320643a84f818ca21a7a04ac17301293dfe27b8f7d87ce103a7bdc1af00493de60cc81d29eef03d409a4f7581de04d27b9c5450ce93dc60f8823c9edf0c047a24f6d8d9a145431087048e6720343994f6b86860dfa3cfc79f0e771fec39d47f7901a1fda7b4c6510ce53d9e27b840e9ecb1b2c3754f6390321e723e3c82b0f8d1d9e40f87669ec31f1c415881a8f9b1f943e64f5f8e561f2a7aec7a10fb21d5a7adc79d10321fb27acc66706761b627abc5bd0bdd3d5640386328ef320a441587789ea707c411c4f518b1e16d27a7c1f10bd206c410c4f4d8ace19d429f85b49e9714cc34d4f498b2a1a6a403c82910562002396c72d100d3d1e78a881a9e8b0d041bc4f4386020de2787c2fd1e1d3d0618382ba9e7f066c0ce832e9e7b07c410e4f3b87d6139a79cc6cb069217ac37647318e621dfc15d4f378f260dca79ac1ad068a085a3bdc81f0ef53cce1c8839309cd3cc6218845c9e333c6431b4f2f8d860b9c33383730dae1e4e40e87929e5b27840c389769e57098415d4f298ae60e9a793c74f1e4b205c3ac4797906a0dcc397c72f0f2d3c8e37b88310edf20243b74f2186d60d8c38e4f1f846620043b5c82b0ed53c7607780249e3718cc36d8f199006207640f881c8e8b20ac3a24f1790661d263f287489e2b20ac4144f1386260b42788c2fb1e1f0cfc1bc4f0d868a0862785c3ed0849) (ReplayFast.packedGroup 6 0x1d2c3d050bf89ba135c23b507f8d5237aa3d0ccf11bae0e1c0ef8dcd00aa42ec2d683df07ba16c46f18ddd0d6a1abc6f58def1bda194485f87a10f361f6440b87610f4641fa85fc02d07320fcc85ed0991bcd42ee4bb807f13c142e62c78f8ca16f40ac1b38323046d3fbe7eb83b08e971d2c6ef49638d5237b23a5c1df0e96258c6cc4a31838a096c4ddcfef0eb1258e6e6858b00aa064c6eb8dd112c60f7c6f186af0d6a37b46f78deb0ca226ec84481c50552089c7e48de89377162c02a905e92c737446eb837112c6057c03f8de313761abc35a83811bda37ac2c785670ca216d4387869b025e1a624b1cdd71ba20dc46e68963146203946958225142e0d8c1bc90b3862a08da3a5cdcd0b1601546eb8387055a42243b187590f22205c3d5874b0762113c2298de307be37346eb82ad023237441b890b3137626d485ac361059e0c4c1bc50b380fe039425a8d2b0a2e05d40c750b18d5e378a841d0831bd11cf6018843f01d60e6c093879b102e1cf2857c2ad038d429e1c68041214d42b623782c30271161e2c390731fed42ae1f3842a9fef064c7fb5093855e0ab48498dec8bab16e42ea5045853204421e9c591071e0f4c82250a98a82150c0125051870e0ad4828908920e741cc3d450a788120e92852c46f0275428e2c5838705520b0c8448d990ec6114c3c887ab076142862208dea9f330e3c2c783d31f31427e6f48583075d0b2627c8fc0858b0b14164832ea13b20643f385309fef16247fb4f8d8d5e37b20adc15b1f190f661c683d8a137418c2f650998ca2425e36f8672a12b15a41d3509388ea3662848c1930b22071c2c28de90c7a1bec2da908f876a1a62846c1930b120ad40e3508b86e20bb21ecc04507b142260c9858b038d421e6f490858df637ba1ecc3d9074d420e31e8deea10308940e2507f870e064c2c581c707620aa4227869ea0fb1bec2c58193070e3f2434e8545089e188c1d882230f5241cc0e2507b8f221eac77c4587870e161c22883b0a0f3417c8374f819f0237aa82fd05f0ec541de14c8112a0eb1a7434f859507fd41ce3ec8760a0e3064c1e283850b5218943138de91bde41bc3ad876310321e443f3879d0f560e641d890510b92113c6f685310b2a1bec3268698a0df064c0e39053038a0aa46f682230b2a1bec7e4906d8a8a188a234c46908ca139a835c7ff0c0941a67eb87eaa0cf089c0e250658bde418e2a28672a0c30e142af843d0735417e3c887ab075d417614181049f8b1ad46f5447f871e0f447e2447d88fa135423f40c3828205646cc812501c2012c0ba80070185416e21f839aa0b30e1402983c508ae41441538126a0af12dc1da84b0a0ab15cc7e34f29871a3ca2829c2b5209d1e9e35b86b11bae0a646f542a7854e1e9a828c58708ae0ec216bc59b00ba0efa16ac2d506360b5a059c03501ca02ca092c04b02ea0492827c193207d413636f85ed07ce103c27b871b096e1c8c2fb904b86ca3c3a824c75d101a1cda823c54b0a7e411623683bea087003c0058134a083002c09b503f8b0201440e3503d832603ac0a282ad038e049c81dc75f054f1fec3a042a3854e0c4c15150398a220ed423b4f6d8a16148a380c50d0a4d19f628a860f0e0104f61b58f6c827304f400b81388cef0f9c21345f78cfa14dc33b45f38bee14d42f9503789f21c4c29350358d8613d404c86eb0ba6082c819c8230ed320243b450318cce19ac5d3502f885a109404980d8a05b07b41195011859a0b0c0f4452b811602ba146c6510ce902e614683db07ba01f404180850a56401c1cf8719071a143429184f7106a3e247d580b90ae640440bd8a5d14a2174404c8d12a0233eac4eb8251202140ae1b382cea05303bc09b50278a6614d4311502589b2109a791c2330d8a3c8a149c2930219408e2b78f56a0431c943f5501fa03e3b5c76386b51ced06a60c8802b040e06a280fd01f1d9a1acc73a501f8d6e1ac473e500581de044a675d00519d6038c699501d8116036280dc51109cd02ce04580b28d431b34365871e8d3b1a7429f86a0a01b392c72686271c910a36146852a83a716740e9428d851a0f6c03e8083201a406627b8fc0a01b0d048068fc0a02b0d8c7b850119c9e39243588e46a01b0e3441a8f890aee4032807c4cb201d0a361ed9011051a0f44286900f0a4540460428fa6a01f133c2124835871a20d2146c28d0a6a0f6c1c6807d010a14a47e0883589ee0ea2146c28d07b60e7c295c0850a533ea480a439f8a56132c294428d87b60f441ee807300fa020c042828d201e0d04808831d1e220de40f082f5073d1e6641a878f861e1e643c750178576404e4178783902a1e0a7e4c5950df61a6a201c38d0ae60ea21cfc34104420e347ff900d08060e7c08883230652066c7db90130a7e165433c8fc8a023403c1a0828d07a201cc03e8083010a086410e81e1035a4044045808f1f52109c286901593d205ec531501186820de41b18f8b01b202c42018111084e0d8418f831b09aa4042809c54f0872109c808c511027a03ea807c085200d403610c822103e602c2805c3630c453e9e7d3818d0312277a803d0072013061c0c089d4a00f277c0bd8a58a00b038406e8cfaa007022c058500182e602c2146c56f071a01f414683a89f933e8c0708d4d1a961ac46a94fa39f923922717cfa31c5d3ffe0cd81f30049)) (q (ReplayFast.packedGroup 6 0x19446f5855f0a6237bc4c7c63d0c7e263a83dc6250a9e16dc3029082885b0f9c27344298852135c216402d9bca079c0164735902e1cd2790c1e71bc928c64dd8258942b0584856402d9bbe00b46eb8de31bca42e40fc83c11bca378c1e18ddd0ad216d43128a271b9a37442c58055142a038c67890a71bce420c1ecc58b00aa064c11383d8942b375c6e883710c4a258c113908292c7064c518402d805a377a1ecc5b9038a18143b187910ffd0bb62b483d8805b379417685671bd600b46eb81f9078241ec4b142ed944e00b40af8dcd1bae37442c5805503260e1c0fc83c11bca0bb46958225038a1d8c3ac8791102e1eac3b88787207a16d42c783b3089e04e409b80f505a20d841b38371142a40a4852478781b6037c043803519e10bb6513802d02be37346eb8dd103f20f046f28c3318620bb407780370b821e1c3ac88170ee21a4c2da85410a860094049902908d237bc28f84b68f0f015479042ed944e00b40af8dcd1bae374402a81f9078237946b2907b1bda0abc7fb87630eb21e4440b87ab0ee21e1c84080db0d2616d41b8814f0a7e16341768de90d5209dc1138def1bd619d412d86df0c52379a840c087001e162c02a8387026e41f622783b2a0f7057c23784b28e7b1c34082c50f0a4d00b65138dcd1bae374402a838703f20f046f28d99055a161c3ad87590eba206440b880d0f3a1ce43c38737020a15442b485670aca37746f58de70e7a35942e080db005a34ac112879f82ea0322016c0e519e205241b8802d07e60bb4335839c8e7b159c6f585691bba05143cf80310e7904165138dcd00aa375c6cc85870ec61e443d5858b070e041482ecded08ae0eca082ca271b9a01546eb8dd11b32161c3ac88170ee207e41e08de50b1e16d40828d2b044a038481ec62506e2096a082c1f9078237942c785b5144e373402a8dd71ba236642c38759102e1e1c3b882ad0d2617046b28145020a377482a8deb0506422a082cd991bae289c0fc83c11bca37346e880550b0e1d6440b87710b1e16d434985c102091a4e31280db01ca33c41b8825b04ba089c10290bb1bd104166f2858f144e373402a8dd71b32161c3ad88190e72162c6b28145207a00c4075844f0d2604123c4c82b0f120c3a51ac1410965289e0ef8de48e7b03ac82e41f983f237940f3873c94430d94387837e942f3f1c6ee498f9bd216e46f3491d8326420243fc50d0a4121f6328869890a737b46f490850d391e7e2b485672142377239ec07100b6375c02c8d9900ae1e7c6f1814d00e61cf23cfc07100b6015c02c8d991bae0f7c0a4873d9b9a375c6cc82ad1a56289c6e88225216e285a082cdeb0506110408246938ace194433c86730d3e09a41a3829c8b0f0ab4844452d82ea263a0fccde503f2161c0f3852c82071e7c081452d8b220e3c1eb83bf1bae1a4c6eb8591071e0f5c1df844f01b636644298de3029a077c43e8dcd010e21fc8498051007600dc6ee8d650e7a14b481e487d9bae366406d88531bc605342c8838f07ae0efc22781df00f637346e890931b3237340288193071e036c07180e119e234ac04584211bd2089c2c281c50ebe1fec3a0812701d2009480e819d20562472429cdd70b220e3c1eb83bf089e3e646f685c11aca1ff60ef8dcd00a2162481e45c182ca16b601b80868b0f07e46f281e71bbe17046eb87fd1b320e1c06d81df1b9a37440c980550b1621f404383df07ba16b42d98de30b0e37b44298a2107621ea43ec87612112071415482271bd241f46f74a21889e40a2429cdd71b9a378c2c38ded1bba162c02a81931ba20e1c6b281530062214c1d887a50f5220643ec879d0ec2418484481c51bd60aa416f82e10496194451a8a210d3626d61b28f1090a7378c6eb8dcd0b0e37b402a844f0d6a37ac328869f0552214a43ec03501c633c23fec053070e077c6e6858b055a42243b187910f560ec422784531bc60f7c25945c19bbe02142e08d9902be378c6eb838701b6077c6e68dd100aa162c2c380e301c237b46788d2b0b1e022c43e82a9136a159c32885b50d3e1a6c312844f0dde0ec406c87a90c26088c3ec8de90ffa181a4dacfc51bad21f602a8853a0f642222e0cdd700a6077c6e681930b160ab483d81c683f337942e081f903ce375a0fcc591071e0f5c1df81f90d2711d46f683d3216107e60f38d990b220e3c1eb8c331bae1a4c4298de3029a21f435a86af1bd637b46f785670ca216d42a781df0c7e18f41f68dcd1ba237a42e2822703f2285a429c69307ae3e646cc8dd71bda0ac40ef82d50292289a349cdd71b3216441c783d7077e077c6e682ad00a201fc6e88853136a0b547cc86931bc61ad46f58def0ace16d42a790910c4a18f42db906b8ec637a43c88585044e41aa2c3c0550b0d41ee83d8762943f0d0410b47a19aca375c6f582a30506287a2e0cde503ce170221fc1431ac9040e01680eb087e040a1d3c38d074d17066ef87a10b8142ee31c8de6a14b053c6b247a19bae077c6e687a107be05546f147a19bae01540a081491b32053c0aa8d651bc603bc3d08f21a1123fdc15490a51bd91e862c58055070e1d8c3c887ab07621d2e22784b28b831d2c2a88dd703be37346e890bb0b5a16cc1ef83dd010a020c6f18ddd107620e42ad855f0d5e379c6f58def1bda1b7c328854f0b7a17046f4822712b63c8411c474b9bbe) (ReplayFast.packedGroup 6 0x59401b802d00b203bc83b8deb0d4a37b4161846f02b5071e080802d0afe0e1c35986ad1bd637b46f786512102379c0e38d9921221d8c3c887ab0fe20ec42d4844f0c4e1f9c6f441c782020594016857f00b203bc23781c70fce205c6f487eb2141096e12d82a783b6375a12dc101005a377c2bf86b30d5a37ac6f68def03a61ea43ec87ef2102379c3498dd083a700b43568ded0d6637ac3288def0afe0e1c1d8844f0fce427a0e3c193070e1d643d181c707620aa4227813a820300b42a88557142d00a60168ddf1aca074c43a8dcd00520f1c35586b11bda37ac6f78651009200b41e3857f070e0aa41618d9908a6107c15383b0809300b47e48de91ba2064c2bf83870c56089c3ce81c50a5e1d8c3c887ab0ffe0ec41668602805321d46e681d31bbe00b46f183af07820f146ee85a71ba200b482a8deb1bde1a946f681671aca28546cc80eb00520aa4827875f0ff61d043a58126805335940758167005a15fc1c384b5106e1d6c3b187590eba1d7c40c8791102e20343fd87390f561ffc3b887370e8200a41138de90df641f434e40299aca03ac0b3802d0afe214c06d825b06de0c0c13b80491a5603946788029020101261c380490765214e01d8167005a15fc1c3808700ae34ac4298de90766181c166c44f0599214e37d869d089e049241bc193038a089c6f48fc90a6e3f1a2dbc3e7082512d68278a2f0ebe1fec3a08127089e1a7438684b4875f074c6f188751b9a35946ef85b7075e36623f3c59521150ebe016857f070e41446e88ded075e37ac2aa879d1bde37a437d907f0f221d8c827906f0552189434e85a9089e3fbc3f543afa0aa377401883ae8f3b064c3ce43af805a155c8288ded0afe20dc1d745b79aca378c0c9802d0afe37442db8deb0aaa1a946f682c308de1a748428de90f3b089c3158ff48c9b3fcc2d445b79ba2378c0c9802d0afe0e1c82a8ddd0aae00c442983b10f4a1ea440c87d90fce1e743f785a90c5a37bc6f385b70ada1b7c326867290a737440c9802d0afe113c4fb9089038a0aa4345822710a520de41b802c971b16f478549f7805a15fc82f487583b6074a41bc57f2041074e0e990988f431adc6f1452d805a15fc7e141d39bae00b46ef81d3078a377482a903c83a7375c0168ddf0afe074c6cc815f0a5a37742ab87a11b9a064c3568ded204216a482f81c7055200b43598deb0ca237bc23790831f9214cc6f48627212e379a3d0c1d31b32375c01687279f4200b42d0846f20221674841452da0aa0f6c3d041d39bae35946ef87271b9a016c6ef852d1ba2074c69580e102ea27dc041895683a735946eb87271b9a37440cc80eb005a15fc1c389e107b6020c0e94727805a15fc82890910d6637b43b18deb0f2241543f88ddd0aae00c41d7d0710737379c8408dee83a737742ab8031075e1c9c6f6859d03a608d46f4862b0b521fb43f58819102e1e743d1839b076211042278f808e4f0ac482c43af805a155c2bf83870396036404483af0f4a1ea440c87d90e4e1fbc00485a910ea092c41b452d810a01fc08c8dd7005a377c2bf83870b4237440f490af0a5a2e3480e844f046a0ec46f487a90c561f643f78511084a3c8426e84808a5b34ac070852c971b021403f90b1203a073c8418ded0562115c5c650b183964072857ccf101c625da856c3e70849429623684b28f83207c3e050a18c4e16a282dc3850aae416a835c38720d542668338de2944f41b434c45b7805a0e142ab83990a6216a41f885b70c4a17246f3856d144d42561c2839aa127064c0e3509183261604857508b8df61a62166c6ef0d3901960328199059a074a841c02d0d663e02840c56d213141fe3d5802d0afe0eba833d067005941ee06a8024a0d7114c1d850678d6e375a82ec19320cd40f63598dea8f97116426487cb102a1f4a7e2c58112393e863568dec9f1b155c2bd862b0b513c8601685a90d6615442a98deb217a37ba6f2c56d0b7a289e36f85ec931f1a946f5495d8d1229023fec6211f411a4e31685a8883f03ac0a38126805b3c8401643d380ce0f4a0fcc41f09cd030e1c7806708ea0efa016c6931bc6375c0168fc4800f01440c9822503821d743af880d0ff61cdc3a080c3024e1e1c00380c4805b1a4c6f18dd71f1a37942b386511bde289c6e6802d1bca16440fc83c1071e01741df84751b3201446e885b50c4a375c84990910c7a263c83546939bca00b402e8f991bda375c83f8a271b9a3794016805d07a636640288f991bda16440fc83c1071e0efc2278dd70ace16d43fe8ff71ba235943ac85c1102e036c3b8903d0d260894695402d9bca079c01642ed8eba203439b879e8093048c064402d9bbe00b402d8dcd0b1601646cc8049070e37946eb85870ec61e443d5895d1bc60bb42c7905c92bb00b4005801b1bbe07e41e08de5078642546ee42ed805a01646cc8dd71ba2015c6958de520f63774036807120aa0bb46f58d6505460a0c0a280e112b941ee016805b1b9a01646cc8dd71bbe162c02483870b0e1d8c3c887ab20ba00b40248ddf00b2366402d8dcd0b0e1d8c3c887ff0f56015c69582250b16379483d85651bce42046f490850a6e0e1c83e8698a10316e43148604a0f700b40248ddf00b2366402d8dcd0b0e1d8c3c887ff0eb620643f380571a5608942c581930032006c1c381f9078237942da907b0c9a))) (q (q (ReplayFast.packedGroup 6 0x157c84a48198c2610a2062c2250189205e21583e7102b023c058480d8c7a16d2405c1990049202626b85228fff15bc2db47e3807601743f147fd80ba1e823fdc58d08511fd601d87f38ad20e9a3f8c3eb012904de02c81368fdf01347e247e98aae16a23f2c59705d91f8e1768533074d1f660268225038a412406447d7a0e6194a3eac04f0f651ec63d886028fa715bc11047d182be12ca3e7c4d509ba109a3dec22512c51eee38c83808f6f13dc29340c5818a41240e247b38c06162c11287b18f560b340e247a99f82143408147a78a1a19da3d1c59f05d91e862c882ec885b3f04286842c8f3b1b0c78d479b8b021e72349c5530d251e462ca8a268f1b0cf481a478b9f2638122c3c0550b0d0a4e07882928f0f1a94662477f83223e72375c6c30dd512f625e83fe8efb14147d746dd8d861b720d3c191034d06960c881a4835706440d5439d870a0e720bcc16b02f107260c981c88383064c0e043b1870e0ec20e2c1930389070e0c981c28de71b1437946f98d8a1be237ac6c50de91bc636286f08eef1b0c7ac46d98d861b621d9c38707651b6e36186da8def1b1437b46ed8fca1bb23b8c7e50fc51d8e3f287bc8e871f943a140098fb200223afc7d90f511c9e40487268eb320243dd474d90121eca3a5c8150f611d0640a877c8dd3207c37446e7903e1b9a39cc81f0f6d16ee41585ba8e0720ac381473790561dfa394c80d0e99099e40c82668c9f202c32745bb8fe616ea393c7f50b7514c63f4853089931f4c26447058faa1322381c7cf09911bb63eb84c88dd31f44264430f8f1a0c3a373c78b061d099e3bb826680131ca400446e58dbe15b4832467d8a8a17ba32ec067208d194e02a908885af0e3c16b41a98aba06a2303c6cd0cf9180e02a8ef887071b2c1c145c5871a3e92297c3631e8914b63668fac88e70e347cf40fb82e203ea21fc6cf0cb907ee0cd81fa88771b34381441f8d9a1c121d1c38d07450ea61c683a8877f1b442e243a58d961ba21cdc6cb0dcd0e6636586e485db0e3c1df4275833a09d2153c3930875096e36586ec84430e341d2421b8a2a1ff2061c59b0185074e1b48fb282b70e347c240eb89f63ce2016c323063a0b42014c9850d1225ca003c02d1bbe00a402a8dcd000e076c12d8dd6805b001c075802d1bc6057c85240eb87aa378c016c007005a1adc35586b11bae37b46f584751f2d03a62b6904c800f001c6eb8d99005a03ac02980e91bbd049610d83150441040e267842a81d700a40038dd7005a03a607481d31bc503a60039066804f03f40b4400783b636646e682a70732378c0a58d991b9a0a9c1cc8de300a200a40168581000e0f041e88ddd0aae37443ce8de90b2e1aac3588ded1bd637bc32886fb211d001e1cc8de300a200a41c7802d0b02064c6188c3302b6001c0b18d6501d6009c6e880e91a56040c15a8ded05ae11cc238841b0842139c6f4862b044e07143b187910ffe181429785b90f3a379c1e48f891bb9040e0288193083e40ec81f40e980a2064c112812520760712013c03b006a009c6ee810319e1009e0168027007637741e4905a800f0e646f1805100520e3c0168581032630c46198007056a37b416b847308e237440748d2b083610842738de90c56089c0e287630f221fc43ff86050a5e16e42d48de70792377401d8f8881d300b4028802900ba16040c98787044a0bb40e2400780a200a41cc8de302b601741c7802d209e37443af87fb0e82107c0938d6501d200dc04380071a56108406680d31bd20094113887687330144014802d0092059c6f683990d4a37ac0a190451ac90e660288029009237b415a8167005a374482787630ebe1e443fd87ff0e820e6409380e901d6359401b9077131d0e6601680491bda0f5402e838f0b02113c1df85971bd218ac11386870c0d0a9e0168dd7054e1e820adc38f02b50a9e6cc8dcd1bae00b4028802903a701247d0415b889e115416b8dec8203034c073404987aa0e3c23582d6805300b46ef81d300520f1c1e28de31bba41546f586b30d4a375c50a8dec8053074c6ef802d0052375c0808de30d561ac46f68deb1bde076c161865100923732080cdd103a600a46eb815b1aca04040168ddf0afe0e1c1cd8ded0d4a37bc6f590551bba00c41538dcd0f3a194c6f488170f361fac1cc86930b520fc46f386251bc90ebe2de85ec854f00a4153439b820200a46eb81d3005a377c2bf81db08de0b0c6e6869d0f3a421a014c1d3005200b46ef857f05c6096c6e6905f2111096e01686b70e4e378a0e9c0291b3210fc6e88037005205046ef802d186630c40e983c1078e0f146f18ddd071a41546f5825b0745074e6cc8ddf005a074c6e690511bda0e6c2a88555020237ac6f186510f4e19e21cdcddf005a00a42bf838720fe1e443b19089023e0ec43d487d90fde0ebc6f741d3854e00b46ef857f0d6e378c0e99069020200b435986ad0d2637ac1cd8dec83a7377c0e982a6896b132c216c4cf084d071e2b790a68053377c01680291bc60f1c35b86ab0d62375c6f68deb1bde076c3288dcd21460122014c0291bbe00b46198c3102ca071c1e083c51bba0e3482a8fa51bd6096e25984b709ee1a942858ded08c610b20e3c0290202377c12d8dcd038e375c0ad8d991bde14b440b87eb1ba20ebe016857f0f3a16a46f4862520f10b363c8876282b7) (ReplayFast.packedGroup 6 0x9841ac866705be1a2414386bb0572067c2d081bb03d1443e18a83110626072c11c86fb05a1443613082df050d442e38a8380a21313ac24c851aa20f0bf41c051058e2e440e27c8700a203127c35e50ff86861c2c43b50218a02408287ec1ed048a082a87dc4f50dd543e61f3840ca1ef184c069842aa1eb121c33286bca1e710c4243845ca1e3142c29350ef8e261c02876c7c3088d43461f790d08bbf002429845d98bbe17642a74b658a0a2d92875c3530de9285e1b08a16a1d30d841bf50e785f60e02872c0d3046d190e3c087830e6e2074417880f0db61bcc35f85c70bf21684321415782ae296a871c7cd08b941a67aa8633098241a440150e185ea0de286fc501205120a621884870d0e111c41486f4a1bb143c38485269fb70d247ed40278232009a86dc4f70a45434e05390d2a1b307c4069862106d608f286bc1ad053943562ff86f6a1a7028401250d1819a0252867c269054143362b783a6a1831bb44124f379e6e1b620abc15721823f3a865c50920513fce27986bd1fe61b62860c07f218243260c089769fdf3fbc1fa50c78e1a0e7a862c50f0e121492861c5cd07e943060ab8ab0a17b0984851c33b21451d1e1ab850702461a2c0bc82bb0f061d1a7edc4f91fb542ee2849020a1731a2437a903f0d7542de30982389fb71c4c7ed50b18e260e7a5b2c6870de9055e1a08157213e2d92857c16b0d8613bc19d90a78f12206c3bb4b6596ca2b32851c2890e82428641086d8a13f0d947a150999e321b52843cac7030625da5b2cb65210e055c03f8976a12f06b484890958dbe0862848c1ad053d423e1a0903aa1171424814882d103a2b1c2778777152142261dd854ea10f060c5635085835a0862837c3010f752d960ab8ff502ae0c045b24bab8cd62eaa5b2c719159214bc284835f20de1bdc37a85ff0cfe1a1c344850d16ca2d6c83fc12f095211ec83ec4cd1f8141be83e85ff20dd41f62978a84a0df1c5c565907d00fe20c43b7882d103a0d7c1a0906f12ee02f4125823303d608742e3907ea0fb20b440e834106f20d8483e8ac1015613dc41987490a120d7c4bb8aa3017a05e40918ac5210712a47e0507f8db613cc561506f861241bc4bb507d89ea173436a8665158541e6180852ea0ef0184012506f849602f411950658bfe3d527e1c5371f852dee332866716f5055e0ab89e09fb7178c7b2495d8cca25726d7c82514831dc428d495d9482257482290288f0b40a4332882d103a3f6a0abc14102fe41948358fcf1b5e055c563474385c61a248148665093e41120abd06f0e321eec1bf831b063a0d847fc80a701421c641cf84830f760b6c284835f116222b4551811b20e61e143a4874302f202ec2868701096a055c26684cf00ba03f421580250fca11b407d507385b60bec54886891e5541c6055821c9b5f36bc0558ac9158e41bc27b835f0a1241cc07380bb0dee20b4419881d0e9205e408e811b158a2a8c2858deb0a4e2b0c548871715963d0627987769b5f2b048388ac7159214241af907720e614241af86f7105a20bc419881d0f061d246d7838106f21c5c1b08acb154613d42e6811b05c61a247a086da9b5f0d7c16d8daf0e2e2b2c27a85cd0eee1b6c54883071bd62a8c08d8689057536be16d850906be0dfc81d8361150a2a8c08d868902f20afc1128daf1cd228547e0507789d213e45618acb0b9a41cc37b882d103a199436a50738bf217fc54280d3202941c6563906fa09a2b327aacf550ded41ae0bd8976a0d31ce41fd50678e321c02832c3411f9d417e8198208a0bb1dbc118505b868640ea82cc82d103a1dda828c3230431413e1bc831d043141361b2871106fd412627986650db13c1e3448f0695e7174c57950479e8e1b62822c6bd207f1cac417503d8f86110a81dc36306fd40d634686f4a0530d64810c6890de9404613087888e0b1c141fa4ff586020e027f9c72b10411f363e688329fdf1d8c4124fc58ada19d47e1c5450bd93ee61af81790dea046433f82d29f67072c11b4faf86c20bdc1be4fad8ac637927d2c15920511ff61eb87fc9e3b017c78e444b8e061efc2254fa183fa0952618c0611861157e220855e9f3f151433c498b82ea262a7cec7890eca082a083c4410506041a7cbc7c908b13e4e02083a29f1315646f24f8586c23c3a7c0c5450a6a19e27adc5590af618ac6e88de49eb315dc02383a688cf119c23084e69e73011479447058eb21c12790c5611bc907e620d81f89e37161482e4ef985023be2785c5670b693be62b081aa9c0b0fa41df4def84d20b4a6f6c15f1f7137ae1b08f109bd30134793891c9bcf3f647ad85a89bcb00ac1008fd29bc7014415690929bbf09a41b382d29bbb132c23d4dd781561042095c12b01f537463a887ed0b51373602a858b20b9366602682250b02258a406c58d101935962b18fd31eba4252695c34106f233c618e821c998b00ec1d144178a2242aa208c411099e105a619c58b00aa089c3d84c31846a28be2cc8f78945710e432c80fa944f014c8354a1785ee0de226ac36106f50326134829c818f08f419181f7004a03ec26a84dd085500160648005018d27de07d8024931f136c27284268f3f14f42f6404b80961e7a43bc36506fd21d61b4832e873313e41cc485380a24242158c14d0562115451548379fae180a415c4f70819207e32887e68abf)) (q (ReplayFast.packedGroup 6 0xde2217c4e509b610ba4ccc9a91792266412289c297930904124899e9353265c4d4824f13452f162b285f10a7a16d2062c04d018923de79381c491e315142fa489d89ca136c21244018b7a1002405c2a90ca51ece0b8817321511e6e29e85f48e4b194c3b0875f076510566308cbd062e0ca410e841517a60814071807712d9154e3a88772882b0c5c194821d09ca05c426981730e4a202c0cb819f1f161ecc012841511e22274102879b0aa62f5a44ec329063e338c0eb823918a6089c44e48f1862e0ca410e880b02e605c40cb88b7912e0092405c725062e0ca410e8171063e05cc630880b0472066401288b7112d202e45b88f109ca05c426d817319821094113838f1016312245bc8b71fc62f6245bc201040a30da392c72518c11ece5e58c6b09ca05c42698173032e3e2c012841518b60fcc45b4725862e0ca410e84e502e20c7c2698173219232f43928237178a065c7c58025082a0e3c47b8bc917822f3c5e8804d0f660f145ebc1e517ad23de10288f711e12f1618f8317065208748648725046e32f4272817109a605cc5e2820517ba23c4012838d082a23de47b83f3188608945f34bc597922f045e28225040623c25eeccbd040a0c5c194821d197a1c9429d84e509b6134c209842711ee43745ee4725997a0c5c194821d219213942698413084205c40b98bd3040a23dc5ee838d1f1631246508025000e162c02a853b035208843a783c10e4923de0b8817311ee23e40124bdd97ba2f4a86ec4e509a60f442098220a19305c40b98199004a43245ec90dd03ae30da86ec201112d432626984e5071a1054864879a9ba337443bf50c989a613941c68415040623e45e9838d17b91e6e1c6879b040a23e45eec3f319151e6e0eb8bc48aa72f745ec8553062e0ca410e8bcb02e20c7c0b98bc90472089c4788203178a065c7c58025179e0e3c5e88055078a1e6a478c17102e623c447780249fc7080c5e2418d831a3f8a2e1c6d10b86139a857c19b033208da845c1f7047941fe1c683910819408629f85330cf140464ba8fe3830629627e7c1cb04753db606883bd08512dae299853d0bea19120abc6c316d5031e06381571f9d1b76279866d0dba3f8c7b64f7388ce109a231c46309cd3db62188489088d3c5e1af8f169e07195414e420b866a09041054baf8ada3dcc2f74a4189da290211fc621047708fc18e823a975b034c309823c8dd713b46d786ea841707b41054bab82ea11725c8c5e108192e3e3868acb8c222b2a5b5d0c10db52da634b911696cf072c0168238959b1a1c8794acb86d6107a564c50b20fd2b1e27c90dc916313e48774157818e296c03f81568d7713dc7b64157a1922ac2063ca5b02ae031c45886ba95831c641cf4aa389f23c0a3a3c26105be02f43a34a9189de1dda542c66717551aee53983010d762a14564910b07021c3c551833f15212a8e50b8ac720222b2c5668aa30a062b023c6c1ed04861e3235dc6bb150b3fd438c8ac88d772b1c54283010d762da45b3834b06f12da68368bac96cf4194180910b1442285c5d78b6b16d22e4235dc35f158e2a148328503067205ac35d8b6703da285c3cc8b8e8d774194180910b142e1aea5b4c1ed04c242ba35dc35f0a060ce40b58aa320421e64416882f03da1dec3c1872b0d762da2843c43701f52a16281827706020c4c188834315922b2c7fa84ef0e1e2b341af908b0eee2a8c40d8f150dea19fc34391229163296c89588b1210d278628883bd0ced22c60639129159a296c063815714e62784897833d05ee14241af88b110363c5437a8a850cfe1a1c562812f2263072c16a512f959644b61a187171f5d278655189e102ae29cc19e8a5b0a122b065609028a23b14241af868d223944ae03f80c6a2531c447fa5127867e0bf41be50eda1da2082542cacd150a44962ff9072a2472b1488bc12f05a541ce1af85090ded41b61b28378a0d70d94385837ca0cf0bdc7f0506586023f82808c33d15953e7e1b18f0e9f3b1c5c1d28f650ada3e7c2f84f038e2e3d925bdc53f20d92b0e27a86da947707b47ce47998d8a1a2413087990de9257624c8a3a83a7091483240c783a6296c0ab895d222e29cc06389e1a20a2b2a063d06b067a173c4f080c7158320b440e88b1a0922b0a063c8ad116214241af911720d61bdc37a90290bf217fc3438aa31f822a14562836101a637ac11f80e7085204440e8803508da031a4f0c50906be132c26784e90db6206c78a86f70bf217fc21580d31509257652d911703a618940ab89e114e622c44568acd06ca12f4388850f159610ec19e85cf0cfe1c0427484f70db617cc5618821093e19943958f030d7a17dc16d8643867e0df20e9ca5b02ae445c56486430e320e7c0b58a73116222b456684bd07fe444c510873d159618445608331067e13a43618a850ba62a445bd84b306b607b436e81d310364044551464394b614243778157222e1c641cf87bb09060b6c83384e909f2448c1778aa30c8628fc4ae8a3a8c870b6c1af811b14e62b2c344833d0c8641ca891ca91022217dc4f08acb1586199c890c0ff1b2d419e52d9067222d447e35e903f0de9447609186f91e2f3c5c0bc41058e22041288dc36121c144663c487650411445e4f0817f158d41ae83589e0861f1e0c187511589ee1c02889c4f70e790fee1fd84c10a3544462ff86f28d77) (ReplayFast.packedGroup 6 0x3d761918315053d28b65168b99023a2c3a1dfc3ed077d3d6e13580249e5f199488043e989ba10920fdc3e907d607ea78cc4d309ca2f2c2094ebf86d63dc2702c26d065d359629b85330d3d328665082a499c70cbc79f81f50a9d265e1c889968caf195c2a7428b85160cba30ec61d0a9d32a60fa8e04994b173478c8ac38b9a2b0a650c323043d0a3e147821e8c131824305854e992714442154c8b83e20862643c3b508f9074e1ae81d28f0b0d6485c41078a021e12018c031020d2f261ae90d48fff0f9c3ff47d582f61f52326c5610c992da61238bc8913b227465c491d86d22da236ec33b0db91c9e1a290908d9300cc6b246c7809a24722ddc6c90b75193e363864e84cf1b243934195832a099a60dc50918352fae1ac8bea98f314348554c678a1a2f9a62dc4f70b6d30de28b8c36989f16546524c49868641aa2afc0310abd310e02c8fa4986b13e48624605866e3cba2c1c6290b0608a42dc860495473afc35286ad0d563a123d1c343154501a603487a298530dac30e81cf1ea5306e1af86f4982f072c8154beb8a0a40d2238c59b08e20bb23ffc7ff081d2f9e27b852097b30c74188821897a709247ef4bd18e2a3daa4e0c3671f65269e1a985ff04923d524d2c3230626421211ec239047a022c83b4987868a414414f430b866e412215fc56d08010af615f830b0579256e02c80ef02b204ea46ec56d21351f560bf897e8c9b0a140d5441584ee17da0e2c64d0389018620a8061085f015c60d4061997a018420a842f00da0f04621817102e6037c0e387d5071e2f4c012831f065208dc62488988fab328464583c3196910be3af8415885e037c6218cbd190e10541e09001081205cc05781fd07e2322c26dcbcf000d10be039841580c2105406f89c1063e016c1948057046e312402e84db09c2016423c89a5134e261c0388bd112b510566218061197a321c0e387d50f66017402d8057000e237420a858d085d23760b980af03fa40041f88cbd190e30a45e78be68fab32f46218173038e321c030817109b6134c3ea8bd9010e2fac1c78bd3004a07a4180852311b92fae8008cbd02e602bc0fe83f1190e018420a8f5b186a324c5e7c56318b51f566219001197a05cc05785e90fa9237661b88c080c332f4030838f188601741ea8bd310921ecc06f884711ba3f2c2da8bd691bb018402e83d5071e310c5e9817302e2009442380df197a1ecc176846d11ba139426d80e508562f3c5f88c7911192f7605585ec91bb037c62185a117ae039418f8329046e312460b8beb02ea23725ebc08702ce07a23eacfcb0b6901863ea8061197a2f7406f81c7018e227665083c519151f5644e8cb880c3227427284db07820f6c6218bd718ce32a47ae87d5189e109c27284db1836018421247d59eba05cc02a87d517e2306c67180d89ebb016c02b8c4f0faa2fc2621c00b006a037a5ebcc431eba2f5a643c173190d3d76037901101bd2f5e65e817317ae321e10980ae98872f5c1e090111eb52f9e6438c430faa2f9a7adc17301620fc405781fd1916155c62d80068f6301543d84c5b80663d6a614cc2918b600cc7ae501189ca136c7f1c0e5084d31266248c60913b0f7c65e8bcf11393f6601985631fa53f2e0b980af1f7717940584fad844e2262030c173046a018406c4f8b80363eea7aeccbd02e602c405783f103fa084c61485631eb73f647ae8fd299c7088c3d84ccf830a27523d8c58b0f6133064b880ff12a90c9626d831f064a138421f86df087532962de86fb0c76188a624cc49044a2faa647c56f074131e60ba8c1c98d704bc0b44c53912222ac0c288c4986f063445b4c1b81ca037a603d00712a921260b8817310912f8e0b881730a8e15240124bdd80ae263a5ecc4e509b63f425ebc4e509b63f4406f4bd382e205cc0cc8069004923de47b8fd2979713942698173016a02bc020840c908f05c40b98846916f2f2c45b4bd18926047460d4bcb92d606144bf4bc18aa609624e0c0df13822f2c06e805717c5270607180e100ae2f0245bd0111381212e1e480c6882b212c20a83c507923292425cc8719260f1c6474415882a32a2424c5390a76009220ac3c3199d037e06f841503be32e220ac0df03322124645855717a6105445b85bd09ca134c2078c61065205c418b817303b6075c10b884b000e37943a887ed17a200941c78539194217c41e2857f0c4a1fa25e8c00718f20c5c1928037180e0a7413f8a6c916f037c0cc884918c222dc0ed81d717a6322c6608cb918f2001c7ad83c9078a32d465080490d5a33224cbc38f084922de0ef80de90972f4c10080068dbb03fc36e484982e205cc1c6803b00491d7e04180c681bf05c40b9875f19420e3c06f8847832e00e401240df90961d7c6508bd318c2211c5f580df1091211e194831f02e6036421082388ebf2f4c63080e30ebe05c40b9884b1f16211c645484b97a631841948171062e05cc10b8007040201dc44988b6908f07940418cb90ec30f14063475f989205c40b9884901b2088c4238f8b1916162c02a81c50ec207943af8cb9078a180a423c58b00aa2f4c630832902e20c5c0b98217000e08044228847038a00943ad803b0ea23eb4645484998922f4c630832902e20c5c18f8173046e2fac112884b1092009401c8217000e08044cb4bcf8aca18e47e549c3842e17ca4d4c317063e)))) (q (q (q (ReplayFast.packedGroup 6 0x9341218a82a25304bc89451e78406080468950638ada418c2fa49638b0a258a701cdb51d0e0ad470140478d16372a022c0470089479629491e50a2e14a44b551e58faa25528f1c689154d0a461a28290925f13b4275892ea3c313ac4bd48f18a6e23c28efc5d3020d02a60548024a3bb14ec2a485f4825709ac095479b8a661e6a006c00d00160362671c34519c5476e27784eb15c140d681a8e78a3b301fc667cccf23b22964667c18b199d47660bf89de9e070d14781469184d60a92138c3690d2209c28ebc335066e29fa14ac4a3052927de0b1815d13ed292604c8a5c852b1234524428b852a0a2a43ac6cd04d221d2650c5730ce501161a28041008a32828eac9a505fe1c9a8e9c2ed0a7e0a9a8e8c26b021203ea7adcf3f1eb60cba8e7c53f239b14cc3394dd3894612644fd4cfd99fa081c6e951cb85da1092519c4a31465236e47288db21f623aa4abc5171f4e255c0bf818b131928ce24c8a3292af255c0c28960a2930a843288be294931264524495f85c2257a5f1d14917c5472617189b2a38f141c09181788f2f0d4c3cb8b64a33f152c29c86788c6318c44185171905a1bca5cec2db070121de54c8ff5173a14541b2843b027a45c47b58aef14c619fc8dd887706822a24361835b13d22aa453d9157a13609848d68780973b2a641c082db05ea0c045ce501397923d1c5614b9d95e22e741a1837f0696298c55489e922ae404a5ceca63155227a45ce915715de306c19d86670ef5404e60d9013213543960e590e4a33b3d1c36d4a2d84c246b24ffc9ff1459190e1b286429f17169c0634b879f16467c5c34f8b8cce4672590c5fd1f16153a4ffcb2113fd47161b29180a387007400b80d88caf3ccc32b84e69f173e2c01080d8a38310841f051bf83d202142da51bd860231228ddc16b14c519ee2b6867aa373031c1ca8ea2a2df45bc7ef5173825245ca7efcab90302298a3c9c7931fbd46de81f86bea36b199c3c2516f9fea14a23c7c12322dd190e17d864283ff0ce40ff828104f21e3a8d5c5cf235537fe1168dfea367173c30244c3866e1b6a115cf150456130c8144fbf8b363efa8d8c301221546be3c1868921352e761ab835f173946b60f683390dcd46ae33386d6a137098416e909a8ecf14cc2b881fa84fb207436b87670dce09f410451a99eae16f48c3519b835e466a8d3c349065d46960d881e8a347085c2de85710bd917f600f801901b1168e2fe85a30c69468636483f4a33f19ac5db519d8cca2e028cdc0ad042d46667a390ca84e309c416841038996040a8cbc1cb06ce3d4a21cc439087d2e663448b98a32b1b3c139832ea327007400780b0a14719b427980ff214546462fc86f084570984115518f81fe2b728c6c33b1585462e0cb819903d1462601a80b0a30f14cc3115185823e45ba870c34121c1460e13782d2a3030d041bf422b8d8a1a24115517f8d2e086a8bec5b30c9545ee1b190e0a2f3194434d507786d241da8bbc65120421a6a8bac23905f20c8c60b4fcf8c263f3a8b9c26f182d45c617a8380975f38d45d78e30902720841748812a2df0d64346901717d51e3e3c788270dad45b6137832ea2d73d1c5b251698ad60492323c6130c8d1dee130882d105e1dec3c1872b05120aec0a386bca2cf159c33a516586c60dea8b1c01f002202c226bc4d7081d00fe01f803d05392eee5dd8b9917392eee344868b17754586385813c8c3b0d8c5e846178c2e18728afc68920892ea6005810e80870a84021829e949713ec2db4a3d947a129424f8ba8947b292c24d8a3c9643047c08d8b20a2bb151429e869ea067066c0cc82388c631cb43184dcfa0661b5a67cc5130e0d187e7188dcf040e33e230cc6190c3e153a8adc53d0bdd38163678e04a2b300f401f82a2a2af2aa43448af0a2ab19447a58672a2a71f3422c5151886e139a8a7c1bb059d4226215842907da4222871c5050d1a2fac2448431023e438a8a6c0bb0bf2105a8a5c81d2091452614e857505413de619e90488bbf13cc36a41fb83d2016c7bc41bf83f60cba0dec1bf037a177a02fc05f026908ae1aa8f150e6e08ac3c4513b86ca44ea8a3c0410a5545161b2870f224d450e80e800b0a550df638a837c84670d742ff8232a283169c31b513f8b361a6a22ec68b0862121c091845ca27b0d6c1ae8b24a2771c3c2f05139897e1f04223458f8b1a163a834c24b06ba17fc8345137a03a002c8015135886e1202148c32305220862899c6890d791bce1aa86f2a25f07a431f8380877f17641df854ea2571c6c1c04b998d0e2e62894c269059d3eee7dd821683730d140dc512380b204d22c7c58f0e0d445e1da91118a221092880c323042d43be01a8086a1bb19cc15243e98a220fa20dcc1b90ace0a7a86ac5a70c6943261ae8b648277016409d50c58b2a2dec34d49878372261a517c05b145d42e601b82a2a15314145e44f3189123cc284dc11b05750b660dd867f02320b62848c323054941ee19b86d8a0ef1a5c38346f38d124442115c22b0de53fce2f2812487d30fa423c45e18c1e3fca1c1c5e1070541ae1da8428a0a306747ad503587e639aa808c5e520050ace159822e9fe7145420f422b861a08ac15c4fcb81ae41ea7d9c665093e3fca7d2c1b720052f8e33982a0949f16f410c42bf8b32066415f854f03ea0cbc10f803d17c527fe527812313fd) (ReplayFast.packedGroup 6 0xc84193832d02be11bc16883791eea15541e28c7718be311c65883b91809155618c832106f20c9c1688c9b188a31d462e8c0307730abc4ad43b199460f1464641c3986631f20dac1b503850cb619683c5078e3242196cca7079232220e1c1c3078e32da0e1c6ab18ed06d61e087d0800307840eb81e506420c9c3f58f25000231fc6288c69036a307c1968cab038601241ea8cdf05a20ee4033432d800207943f581d7106e31420e1c00103ca1fac79281e118fe075c6288c69036a307c36786cd03862fcc112804d0d8e07047fb8579055215dc66f41c383ca075c0f0800118d216a41c787eb1e4a31fc62886d10656138c19684d9064213440cb8421047233642c2822703860ec41578fbf19bd0ec666c8c9519a231a42b8857519ae336c21e86290c8a2dba0dac0510b0e0ab478d8cab03821a4c66c40018fd63f5c79281e103ae202c0008c110b021fbc0da8c1900a2378c78d8be5190231f4513842118ed06d63f78581036a304c5f083b118460abc32981c3182a089c2108c20876301243018c14836b16046f19053190a01243018c768003075c0f087eb101615543f68f63000215e42c081b5189d00060eb81e10fd6202c79286cf0d9a000460887ef21260aa42af83b10b3615de23a86a287633f5c7928f1b21260aa42bb86cf0d9a0ec435185950c0632b21d8c44f08de0ec4355c6b7194d15de36786cd19021654351844f08ea0ec463b455f8fd63c9478d81e10abe2f946408421106e31da2afc7eb1e4a3c6c7eb8ff717ee339c2108603196106d60eb838f00721b4436781970aee153c6228575036a31542af8bfd02b24012000c1e503ae07843f5880b0aaa1fb47b18f250da2138c367832d09b21344366819700021aac61f838f0b36012423a80c31f7e15dc351857505522fa46268c4520c231525f4c7ef0386089c6208bef17d241845fa4c41a382330a61fc1d716b530460eb8c4a9813021406346ab83ae07843558c0919d201543568cb0981331dc02a8c4096b7312c02a8ca28d57075c0f086ab16b51e2e32f85c70da91aae190832705a2284c355878a96bb148c35046ab94262d743558c8496bb284c15786b719a52d6e0eb81e10fd6202c7928b5b244a1fbc5fb86ad17c92d6e0eb87eb1e4a2d6c0e18c4a96b7075c0f087eb10162d6c62b82270842339a5adc3270642075c0f082d114261aae35686ab18f9202e792880b187d284e236885382be04e2405cc5910a6304436686ad18e61adc632804908de317c405869c8fd707840f286cb0fd631a462c86b318e215d43568f6918e5256e1b8814f14491fae0eb81e10fd615543f445778da21b3c0cb838d0aee153a3f4c1e519751a4e112842117e50ee662882af06560c842cb823919b2089c5ad83b9010a0f545ae8a1319a211540a98c1f12b630222d4c38f18a231fc368832b09c61b3c19684d90642134419381970aee0f447df854f19be0b442cb82af047233641138b5a8aab1b44271832d09b213440cb8555071e1a4c2bb8fbf0b511a4e63d838f0da2138c367832d09b213440cb86931f7e153c2cb87e90d5a326a3f4cf8d0d5a339a349c5710aea1a4c2c086b318a91a4e34986b319c915562aa92270fd2088c62587b119451fa662787e918f5313e2bf8581188d1fa636886cd0d2648a42ca86230c4a1fa464b8c4f193d48a63568ccaa44f1b443678197071a15dc2a785950b5148966208ce98d5a315a2d4c5a919071adc3558c848b5316a463e8c8520aa1a9464145a98d6616a4619c6ad19a516a682a86ad19d115562aa8c77195a3e3435986b7191232bc82a8ca68aab330c2bf862b1f1a16a42aa922518663112912cc331882315435b90551899488e2c586c71e4e3f62908c3432421071602a81c49fa7080c7e94cf381c236624e9c20319e527361018fd90aa7154c12e49cb939a274c2e989ca939b17442e789cc838b16040e2521da43a3aea4ddc055044e3c6c4dd8256a43b3b441d5921ca443015c0434ebd8b163af290fce6f078639aa90ecea307863aea90dc2811d3d2ec61428d72969f2d3c2e98bb0a4330cfc8f9837aa42f001c77582811d012ea600b8ba8a42b02ac092521386860e6a908c717074946161309184a41f0bf4787838106ca1c6a906cfdd20f5482e1a08a16a413093c1b9438386861c541c152078b561912876c35f16c919b67a0866d21d948161af817888bf1a1c22f51f5a3ea10a222ec50708b9471e1ab91c6a2e70be48b9464d805e193221cc273087140ce19480610b8e0c5c10e40e9a0aa03a27dcc5091f713e7627c8f9c847b40cc11e4157866e055a7b9c5111ee520a628288288f330d643cc5097868a425a5acc35916b146560b8919496bf22440bf886e930f159c4c348df86ba237a033c46d00cd0d361a9834f069a2d7a79cc29f1e720a72901c33d0db1480628b8c52a3ff005400580b68257126452f4109821204aa45ec8bd0cca2342591c5010a0613fc59151fd89b2138c21551fb8c7a10a28fcc51108f1019e03382eca3ef005400580aea3eb324c1764045808a0e8a1dfc54f03ea0efa1a3c34704b547ce18d8311053d47c6079810ea3db065c8f64fa5868a08647d2821ca2b3456480151ef867e3f828f2c51723c942161a282fb06f20c748424963844e258a8f6c19b043147ae2e38060825710dc09551e9a3d229c41238a6aa3d3)) (q (ReplayFast.packedGroup 6 0x14e462f85f08f57004c1c983651ed60e4c35188cb0f563b8a1c9c39300261c44632439380261c444628b5f01020e4a3d5c8970b9e23421c9c0130e221bf437d8189071e0e4c257815f09011a9647c894d1206174449a46a380261a8c629836506823d0c62046a3802606240e486cd0a8214e41c7838d046a12b42da80c7113a1eaa11ac86f112107261a0904c803713e451340139196004c2a085470c46088c29c838f0722006c28684f71822109c2e3823500c23ccc36585ef03fa00041c7838d18962d6c6468ca3000e162c019856311ed006e00d88431189008612886328037004c2a085470c4606242a08539071e0e3400d802110e2231428684f7095a16d442a889d0b4e32ec7994021871e0e4406984270a1a2314900836302ce202a00dc38f072220fc06984270a1a3102009c5410a8e188c11181890a720e3c1c8854b004217b40e4850d084e08d406986a500260f0425684a70d32006c43088690d46301442e48618a72151c2f6886111d605ec4444861871e21842e68eb30f623852430c8e502f6220200dc8e910c205ec44240139262006c00980c718d2021c5f0816703691eae5f08c688d4b14e42a083df0b690b360008218839306245fe81c907be031a0e4cbfd0042151c2a0862303120e3c38d8ebb1db615fc0e486a51dd907261c78ebb044615041c8854b0d321a6c227851108de0aa41d684271b921eac11a8053059a072470d46a58a72152c35286731dd52ff60108bfd0e3631a61c7838d1d463aec1e28eda8043151c2a08c690a1a188c010905b18a500862a3854118d21434311842300421c841e481db0a5d00866348c730846004c01080b701cd31ce634850d18c931a636585410a8e188c1c78391084e034c4988f3309f231924ddc00106560c6410c48db90d2060c47641899376236c4628083010a0622632c8711189317e27d85ee90e320fc421c183112120ee19b8ac2831320ec4388189108520ee0c1817f10753176257825696df0e3c1c8851516dd31663448ee087370d242f1839a91ff13ec47f4c578cce38d2626c70b10ed30ce7a3907289ab0bbc26a4bf7867e2fda609c3371e6d26964d2872697ef09a417782a097eb09a41778361059d2e4672a851a91ff0e441c68b9091b7236c47f8c13073d21be455817d10dd236e5fa850d11fe16842a38539071e006c009839100423f04213899709f213dc2fc85ed01620364310890711b62342483c1e50249236e47c88db0c5e232a46dc80110063c5440e890720e6236a5fac8ff0a8214e449bc0830b6924c600d80132002037a483c93721f6241a47fc9bb071e0e341f048f991f224c42e988fe91f317342e788f89377095c063495b92b639021ecc341209d0f261b18fea84af0f641c7825717ee0f0c1e48eb084af0f641c7838d13760f0c0f281e7000e487c2b1803304ae3be40d58eb704ee467a12bc3c107b230cc4dd83c303ca001c1c78e3f071a077c70585410a721d4c3ba85b5243a2fd4312863f1d6a3acc113820304ad26ee1c7838d1d2a0e3c1c6921d071a2ff431f8e9b0c7a3a743128e39186607940ef80071c0e080c4dd4c3387b230cc5fb838d071e079c90f83711c7130ce1ec83c3071e30cc1b88e3e98670f641e483c3071e3ac40f38e6e983f20fc0c0889097ef0e3c1c68e95078e3a621ecc38f071a30cc60f81df1c8e2fdc7048c4d243a189460f863d0c7e3b2c1ec8ea698a313e42858520989f079c1c04c4d98660e345fe8c1e97ef0e346198c1f0782150429c85b518662fdc764838d183e0e3c31f921c97ef30cc1c68c1f03be384402a81e71cea07940038e47078215042a58c470e9e3c9478d86531fee3b2c1548ecf17ee183c34d4c4784063f62620cb5f118930fe8f98f1098670e3c7574c2386822882610c2011a39307e74b83c51d8d306628984e6982b457c8144c138c7a265a608c4f720fd265e2868996980b1a1c7704c038a1a139a5fec3c117ef150429c85b497eb0e3c1c68e9507923ac4241921d078214e44064bf3868a06b48488f3497df0d1486b4be985e644a25f2c1ad02492f8628f851d1e652dbe3078424944f1b342878f3292b7396c22b8da892af05fc4f5453d8a6614f42f84865878215947a8485986e233ca41bc33d0b9e13bc36d428d8ada1b7c14645538ac20a041b88553034d15762ae8fd290170e041bc83430e351fae2de91870bd91fa627c92108faf13642688b5c8fa3138c26c8fe68d63331c2c2c6a50d62332c2c28cb68d57138c812459d830625a2160c6cf0d9a1674160869a8d4721942e688588d2714a48f2897e8c073e9c4ab897e8b53167434c45858d9e1b342cd846b0d3115de6618ca308422fb22aac2a90aa915d62848f168aab1f5c75e41b586320c8436586cd06f21c72000c6cf06421b3419381d703c200043f481b5059e155489f85748abf157c65b45758aea0c9c19082cf09b21b3426f84790d3915d61e080491eb20c9c19082cf0aea0f1463a86cf0d961b34359869b239a32622bac32706420b3c36786cb0d9a31dc359869b239a32ba2afc3c9191915563f481e10773332c3568c7a865b30dc7ef897e8387333c4f48a6302fa2ae20dac001078207840eb8321064e06d406182d11426078400083c1036a030c3f481c3036a00041e081e10186320c3f441b583ae078400087e9078206d47ac80590632) (ReplayFast.packedGroup 6 0x4ec0078dec8d630ed48fc440183e23dc411b8f3d0802085a355c50f0e220d9421d461b8c423afa30ac50f09f210ec0ca841e8423186c30a81b4841b0834108832e8d431f3c81c42ab80ae03942e041958b2a3d942de8116824f16f42cb81b481db03b415581950e7e049a1f6c51507da185421546198d3e21d434c401380263c72304c01319c50efe00983be8bb3004c82845d580263d6a2d5c0130c31161600990888aa7004c304454f80263f2a15fc013057d08f6009823c89b3004c2ec44bd8026434a1dcc0131ffd0ec600984bc822f004c08b41b58026153a012c013004906ae38d916e822706ac08981b5000213620e3cf2d156106d60638ccd0356044c2c285a107720ec40e3905518c606d4312831906420de435086ab0b56036c0728bd5000231ec0038cc70402154a2d5c03b0af60e8c8668c5a877301a423583b88b0b32dc0d58c7b0d6e044a2becf47183515ee01a852a89b316840f4425984b2136459a85cd167113662e985cf16f909665bf8b3b0ba22e22089ccbb0356000418c8327022622ac14f4113997633340d5832106320de43eb87f5199a06ac089832106320de4442863f09a2138c206863d09b21094365800106560c6466688850c7e086431e86cd0e3e138c2c8805d0ffa12a48fa80b304b2281c599817d15f1044e190831906f21b3c365827722ce15f4442801304ee15ec0b280370da21b3c2d585af0a9e008c089457d86420c641bc87d68af700042bd8c2d187a0a0c5fd457b98160a041428c008aef15942af4259800209646158bcd040e31b22afc63f0bdd152e1b88a8e89bf21a453d440f85f617da0d5c1ab18c50ec61d88cba835706ac01d90cd09c613647e88ccd03ce06ac20781db09be00ec0008bd709c61364213803b09c6134407284130745137e45e840f058200ec2a5808701b61b3c26c84d10d961b3426f85230fae0dbc17a871b0c4a19147a4847704ba1dcc3a8813909a2136429182c10076071c271855f08260884434855113fe37945e1455f89b2138c7f1454b89b213441808b5c881f32ec0ed8c4b03b6071c1958321081e08dc8fe85970582152c1128bec8a97004c36886cf11de153c2b986b0881f0cac19084210c8a08e42a5840f0c5a32fa2a5c0e52039103e12c8b2f044e330a160c54b197d09660008259118a30e212cc20304022f6a0e3c00106560c6410b81c7059906ae0f38cbb0582333400086d10d96001c64680330ac6103c661857b0c5609642af8f8d071a1fb41f887510bea06ac2b68a85198d157e1d886cf0d9616147de8cc684b318ac0008007191a00cc195831903fa085c3bf87530ea21dd43f68f8d0762157c01a805d02ce076c0438c4b01b6089c12c440f991a0004003863b081e1b4419086cb0aee15f429d90af1eae17b421081fd07e20ec45e7440f80020cac271831909a21b2c20789c28afb15f419583210aee156c0098035064e137c072808b13ee021a2bbc6cb0d9a15dc8d4457d80ba1f422bbc6d109b21b2c36686230fd6165c33b80ab00ae40722adc1db046d0b066468cbf0aee156c2be858119960b04625457783ce32ea2adc55b09a2138c206800106560c6410c862d11960f14003854b00661dfc3a787531e4a1fdc2bb83f317aa02cc5f686c703b6312a2bbc54b0baa076c2bb86c71895232e00080070c5a156c01982031ba123161028bc6917b000400347258b16015439248ab8d9e1b2c2b38672913b00dc02c8159010d225e29986989123004c10e821901163dea445c36519f122261918315053921be4378a7a910b1b2c366871c8153004c05180a88803004c2b88400908f004c4234617801e4102138c01304e2185a440c6a91dbd21c67648d0f07e63a5a437ca51030a29c2434ca5102fe275a430c2f31bbd21763e187b890531994279882890ab2e445e448438e363fd22abc3610aad20fe2808bc88f5734e46ff8e628dfb0d8c7a946d98db234da378cf051c4a089c73246d99bfa08b473046a59722437a296c70b0a591a8e17486c08aaf0bbc6f745399caa44221c8c777091a36ba1c7cdaf106d004e29c85570722004c1c784250a223174063466d840e080472545578aae14e4462808116bd155e29c8c648a970004003820318c50b3619582cc8a73004c4cb42359e8e43ea0c4c4f3086203fc33640138aae004c0c488c5046a1c6429c854b0ce622f477545578026062446282350a8f1c6488142359156307c03f823484af3a041b88e52831321c45af8189125e004c30985470a0217e42ab88330ee2020412b4557a0e6237c37b42578a36031c24182568a8f004c5b78547111605fc476454780262dbc03f88da8a8339dc73583c51cdd13567248e39078a38fa1d2c33f09a90e4e28086f0871b155c0198de68313004c1c8838d11fe062420688711bae234444b833d11a2004c5b788d909d217e44489073105a207445e86d88313004c2f285c711fe2dbc2fc88d911a2225c44884ef067a006e8ce90728027004c0c486a307260e942a38c530a8214e41c7838d0a1e006c11a84ad0b6a031c29384f70d4a3acc74d83c51da5006e27c801b062e3d922a3c3a507261a8c00981890dfa151c28f8c528a8f1b347998cbd20fe1a943848c52874b1a8c2a385390bde0e4c6298ac700250e4e35185470a720e4c41f87ab0bde0d0c1d290e7233d20fe35187ab0a8e))) (q (q (ReplayFast.packedGroup 6 0xcaa1ebc3d70abf21ac0be888c88ff143c5c7421f868a087a206c4f30cca121c90643d7911a0dbc03f88aa871b0984851422d845a08a46fc42b58a021bda090c0110032021a015c86b117a22e200fc12105f6065c01583110242067414f853b0a9a19cc09080b900560c440ce8197053e0d8c1b285490a8614ec00c801f2216188c2da840d07ae0364214412180560d841b182b51216244c1b2892311ea223409086d30abe150c29d81990a9a065c33a838d06ea462c23f91bf0b6a020c33c447fa3160e340cb8719123e18fc23f82e9030621ec03f884e88ff376c71a82031d1d0e3619e8199032e399c713847f044e30cc36b42b582421b4c2af802b06c60d841b285430a76153434d8675071a0ad448482df0d123a441ba8f08856b0e3429d854d02421b4c15a86750abe00ac2bbc54d06ca0d842a1869b03321a2478486f106ea18f48c542b5856a0484369855f00560d8c1b083650a92150c29d854d0c461a6c33a8577120a2444122894e8aef152429d86d30bde15dc477890d0b9e31622bbc1990d121bc215ac1210da6157c015836106ca150c29d854d0d3619d473281991bf6006401182b5055e36ac71a8301026904864468121071b00ac1b288d4824300ac2bb8121071a19e6011802b06c2006409a8363003e03641b2834b0a86153434d8679109e05ec43d4679833219e405e86a3048605ec43946a39a5a34dc15a8d268cf31b140b5884d108a20e4344915682430e34351802b06c6006400f80d90abe0d8429d854d024223d44278243017a19e469a41218a9a00ac1b283610a861a6c0b58509071a1a8c1b18019003e0364362834b06de06643cc884d108a1a2416f8261235a20b43c086f30df20aec15c85f90242258c36c47998a9a00ac1b283610a861a6c1c686a306c6006400f80d90abe02f43cc87ab0496090c8d888fc8f571a2469b47998a76153448086750d12090c73246a380560d8c48785430a7606640cb8301221646fa1c6c02b071a15de1b18898871b0e34362816b00560d841a585770f3244143514799a20a246a2bbc89f0d8a00ac1b0834b00fe15da351c901145a24822bbc16b0aee28b4351438d80560d84416838d1236244c86f86f3122e151c48c438d80560d841a5853b0a9a0e343cc882d21751e6649086790fd10e36416850902d60e3486f88a2871b23ec1c6891e8d4723ec0bf88728aef247c0bf887a8ac717e43d58229044e34c22afc89f0cd622e21c6c1ed06721e62160c66711c100ae29d854d00561b3436583191e2219d42af82c106fe1c6c31287d102260f0436585490332065c61e8c5518e208041018bdf19ca47742bb83f10812336c64c858107190b06015831906fe157c29d802b0d96152438c85ef0581157e788853b0a9a00ac3658675110e331a05cc2fb231500ae015834301720bec1bc440d8a86020c78540b98056066c0ce8343065e134c03085c704b614ec2a68678805700ac2af80b906ee079c2e3864b118a231a05cc8930abe00ac2e3853b0022066c00c819d003e0cbc26984e501be23a405b840d0d4602e404083a68173065c29d854d0cea158c00c802301720bd409a88850fda080c5fc814318191fb65ff8143181d1a8e29d8011004615340ce819705fa043c86e45638022008c0b1810c8abf224c1bc802b067e23342e7854d2316459c2b185430a7600440cb801f11be16d42af8083015d158e2a6918b22ce16840088197003e16cc3dd889f118222b43f684a109de157c90180af104201fc39586a310d5157e2af8207040a37522afccf5040633fa23fce67040637da05cc19718de30ec10188928057018479f833f005602e41bb883d0022008c03f8ffd113e1fb429d854d0cea365c3fa886a817302e441e41c59bb238c41008d0681730e042a4853b0022008c2a681970172462c03f855f22ce04347478dd91aea0a1444f40b9a3160e042a4853b0a9a157c8b3807f0022008c0cb810d038a02e444f41c5832e053c43c827f050637d205ccd751b2a0a046b3402b838a392c008801f01b602bc2a4853b003217bc475802b1c72158c8c580b908fd158e2a4853b0ac500ae8ee83f10a9214ec2f786250056158e2af8c4e8057065c0038563005606646fc80db0022006472485811bce23dc8c548eb81b615242a1853b0332066c2a68ceb11d608e459048eb8c7634020e2c011003e036c05785490a76006407188eb0bde477431283f119d623b431d8639070234444798223038a23de1e0847f8602021a0e2c19919ee16040cb80070ab214ec1c681c51a1211fc68648f381b617f2476c19901c633dc0cd82391f5a3452475c0e31a2523a60088019003e02bc06f48e5833606741a091ed23d60cba46fc9190cce252246dc8630cce213246cc3410022066c0cb801f1f7647b2468c0db119722ac44648c5919a173c44948bd81fe227a455c8a7030220f23e8c7ed0fa2246a3f6c6670fd9221e47986671201221643c8667110d1fd607f88b88fdb19ac49e47d786220b3a3e8c66512290cae0e58f90859b026454042b19396266c4cf85cd134108f66d18e3d1c520ac471d40b180020cac16682170c7608f200ac015001602c23bfc511076a19da39fc12305be1a2c1ab8f2a898b1b0c27986e8888b0fdc26284448da3159c7b446cf8c42405234ac3631e2106560ca843a8d1f1a5434781b48277) (ReplayFast.packedGroup 6 0x195c225850911ad112e22684c502d6112c45d44c582d6054426246578dde11340be8656889b1134351866d073e1c64454466d919e1a8c22690190cd9112e361838507160e242798665089519b62268fc1073e13a433686c302d60e141c583890e061ed445a90c311911a8e22686a3073d055e27a85cd02ad1ba6361816b07160e2438186e9103620b483d86a718351a8e46787ab0d4611347e084e9099e1334286836f0e3a1f441da9117207210b423c863d0c16470401d88350a6e1a6c097886c8fa31b0c0b5838b071224e44a3830b0a1243023d5c6a3089a3f0426784cd117e1b6688b86fb20711a8e2268fc109d21b0c0b5838b0712141c381881b20f6199445d468f8bfa22ea33ac4f5116919b62848657915218d638888d68c2b11341cf45fd870a0e2c33284f31fca0c2a2d5c16b098b131445d45858e220e7a2afcfc1089b12b4226886c898b13cc2a9444d894e120c45f817d098a113446b811711511136283844d1ebe20bc87644c5894e157c45f84830a0e11340be8f5f105e161427484c5124a04148768940898b05ac1c58389098a233a2c2c50702d6153436188ce8ac7199427984428abf129c2af8507117d157e3e48483089a22fa2a9c38507160e243618665207a1322226c38b070e047422d4449889212ec226454f85e2433a2a6c38907161ba22a4c635100e41ca2a1c2e105c60b7c50e453b80c61e82296c4f904b5136e8f3866c87bb00ec1ee87f289b30cd490444bd89de416486f442386ce0bd45b3440b86c2305c89881cb064619fc8c88238881311542288db08803079415143df8a1a42b20e0cdb11b6e11446da404d844a01340e041d18ada16fc05c4011802207421ebc011080106560088194877f004429641278022049a108c01104210ec6008868e86eb004430a42c180222242054c011015109c6008827080270044009423d80220efa0dac0110b55066e0088584833300442a941978022153a0a3c01109b1048600884bc822f00441d8410d8022045a05cc01103690096008802481630144846402b802216f42ca84230cad008e0a381531b41007e1ae8f228033142460a401187ae004400c80b9003e1a8c03f8850803302e400f855e8023066c0cb82c11196007c45c834103fa08648b183f10812006418082fb02420f0429d854d0cea0044011810d032e00ac3e88d69179e360200cc2c11196007c1a08197033608642e3806110f222e48b1840907e2102c0fe88d90a8614ec0cc8019004615340f4837906c202c41ba91bf0b6a1a6c09a83c10dae0f7c26d823c86eb1b6441e42c187ae229c0cc819b032e007c1a082190a9244bc00f83410a92308c46a801f068215242fe87ab06ea0bec0f386490bf214ec2a68675003e0d040cb819b0432171c45c80ab03fa02c44668e670ac641cc16048b98336065c50f801e846707b411948b3867a43ec2e9905e915b13bc6d78f4091570d1443a48a3a08e43b244fc2e7182522660d88c8a912713ec12d488d8d0e2d9424a91b6836f06dc2ec48878dbe2372442c26f210d04ee0af813a90f714cc110455d8aba080c5e0487389de199c7ee877690cf0bdc34e440182e212f481941d186ce07c411b81d10d960d2420084bd02e245b2200c3490d960d9c0f890331f2a10023eed14b0fb919b63368cfa88bf141422f420d80020832431c2dd2309217e1b390e490b70d048b248578a1248123bdc5dd195107fe10381fe837b0b7c3bd4193832606f2427c3431f3916162888584808b323c02243bf8aa60efa420c33923551ec612791b28ecf15943b347998aca261a145c001051506360c68fde8f030d5c84d46f186c22f42296c513032b0d0c1b2870b032a14b233cc26f025240aa30ac7090c2906761a485eb20e102c644980b1017319e43cc40b18172224c0cc819b0f0202c418890b7113102c60ce80110046226481d836301621bc23c0c0b911261e042a488cb0f6222623c0c19903360c441a08899046e034c465467986921e022bbc0ab1fe502e644980b9033b0f5c45340b9868247b42e380610cf2178c2f280b90aee18fc0cd819d0bfa221419745fd8106044a2bbc34123da19e42f185e50b8e018443c837f119a158c1b088a321ce233429d854d0cea235486582c10aed158e416881d116613d436d833b21ce227a05cc5c700c221e41118199223621cc431886710ae213c27a885b0bfa210443d85630c7241cc416881d0172236c36a485b8e32217c083885a90e7088c07088730bfa355c31f888586ea462a439c1990f560dfc31d8cc3044e312a33cc3410cf21524439487b8ac6357c1128e2290f3066c0ce86cd06ca0cba439c83d11b2092c463486b8d96469a3d8c223033200440cd81970dfa1bc41a083c91376044c10b900307820fc420484210332065c43587b1184e2f3c622486b985e2f3c644484d86ca402a2a4c5490a76066c0cb821717ba47b241cc4ad1f811e6633c88390f312116130878e907301fc2af47f58fca19da2afc55f114d1fb6256839e8cf319e43cc85430a761fb41ba893723151fb636587ab91ca007a33cc34306fe0d9482d836111aa15342a1869b0a92188c33c8f0711451e66351883c8f03178c8f646f186c62392351c6a30db323040c1888c8d430ed435046d7894e3f02351d1030e2e234233cc899118e17fc46a45ef82ba059c23d432b85e2)) (q (ReplayFast.packedGroup 6 0xc245438aeb15a2298405e863315ce1c64729485d8bfe216e2d3854886130d941ff85f9150e2b4453080bd06121e34573855314f120f638e91148f6b2adc3da897c906b0b845e9480795ca1fd64be818314c11f164be80b50f8a3402298c70f1595002600485308f97478c57547c595a2026453c47bf815e1e4a0eec61303ba19220c9c7f518f1055e0ab81928a63055c29847b982ae4272004c15700111ed60c08a608f5b19fc2fc84228e071c0c4f3479398b643347bf41dd90b6077437e46ed98b61bb47bf477984a229e2382c71122291c0e4be817b14c118ce2ff83098b9a092c3ce863306120c1478f46ed801a4332347c3690bc31c342f046759d92323c74b466d81fe363a31ac2e910e5186670286188b571ddc54b45638cca42622a6c667113d13263bc8c1a898b13d4906448581760f2222dd0491e8e437a1bac34906e91136388813c88970ed41f3911082c31c8c8b7415782c2055c46143cd80f645cc038802482c3058424c88ba8797022c02b803500490e2e37a86f70cfe17e4226438983da007a1c3c11910ad0e163c087830d1d065687d82410f2505860ab88c30896055c46181610a021b141c58389098a22a40ca888f02d613243e18563117506561a181571186058428086c507160e240ca87151192223c0b586ed106605fc41f90df10da226c83388a4832b19b41a181571186058428086c507160e243768833032a223c0bf886d1f5e1a2445241959836223a0b0c161117e055c461838507160e1c1c488d70a26223c0b58503098a22a41b281950796233c385843b117605fc43683cd09921f0c22191270cd622821e6ccb308d633521e5c1571186223c28185aa832b055c46184e909de06544674161911e12140b083cb11ad058626288a906ca05ac2428157118613fc1e6838b0712058408c8123114a0bdc62488cf0d861534381867f103637bc3bb88a082c31314454848502ae230c27f83cd08b61b0c467870b189233540b08c24898b055c4618185111d12160ab88c3089713ac45d43cd879a21b21fbc05d0fc90f361e6888e87eb03fc26243cd82ae05fc461415782ae235c33a87ad022e18d445d844b070a0e1c1c488af119e13cc88a913b116a23242e683f50f721d2c1e641578c6a44543e58485119e22d433687cb02ae18d433a838507121c143da83f507ee171c2e98097112a0d046789180890b055c45d844b0f7e121406347bf8cea1fa432f87a30b8e22ec1c2838b0712110c3df87c50e0a1d640b583f511c51f2e31a88bb09e2445445a47ad8c6a120c1cf415782ae22fa31ac157117e18d433a87171176112c45788cf090a13cc1e546358c6a19d21e5c66d07951c161c583890d8a141438146e98e1204f22a6c38b070e1532347c82f183517f62d386b887971b141c583870712141434387ca82af055c241844b070a0e1c1e588bb115e17f42b187c50e9a0f321e5c68f0f8a1d3433a81570906142c2258385070e22d445783cb0f6e169c38c88c88d1f19d40ab84830a1622d445d85630e2e1eda2b1c563119d17f6278867502ae120c1c2838b07121e8c3f485c70cbe20f22b1c3850716158a0abc157115217f42c288d68bfb17f433a8ac1119119d60ab88a88bfb142c80c85fd0ce9149627c87170a4919d60ab866d0d8a0e141c58389116a22a4882888f119e14242e687048cdb05ac44745fd89d214940ab85fd0e2e22a22fec675119d116e1c5838708b5055e34781570bfa406424188d70cda22fa2fec807203212a443644c58cd611220abc157098a17f456389328bfb13140ab8835125a126c2fe468f82ae22d2262c4c509064062262c68f0989163e2c785b4898b2b1c467415782ae217449d844b0dd21eb44488c350989217637487ad218d1f4627c88788dd31f4442e88b911ce055c49d87ad0896249c2488939094a220c28490b1210624fc27486e89173112c453c49b018d224624d892890bb055c46488bb0bfa1eb442e48798e26149242ed0b1119d1f463d6815712a225043e890b110b91f46225849b12551eb63d681570fa2254424189410bfa22c44a947d190f21f4427c873c8fa3120c3e888ba8a9b15347cb487982ae232242ec5fd12a51eb624187ad09522174441817d11cd21760ab850b119240dc3e8c5fd119d1eb624181570cda250c3d685fd116225123d6c4830fa1131649d85fd1295055e447816b098a14240ab88cf0f5a13c427c817d1f82220c24184a90fa319b449c47ad911e05ac26285090d8a0fc4225838507160e1c1c487030a9a1eb43da882d20e60fd431380c70796120c3e8415787160e240ab485180760174043483d87ea217422148358896031a262c88f07e21f44241816b08960e141c58387071222bc46b880710da12a445d88bf09e2141c26285a7119e0f2c38487ad0e0633842398c9c900f05f444747f38d1639fa3e8c7d1116a1fcc28488cf186a235a3f9c7f3186a233a3f9c16b08960e141c58387071222bc45d88d709e21b14376870310661eb43da907307ea189c24d83ca8fa319d419b8385071222d456185cd1fdd1eae25386d7073e1a8e27c871c8cdb0d4c1c583870d0e2d9428291528caf09a4179891c8c2b1334358445b8a9a1f2422d455f8cca3f922a9c7192301112e225888e898b13cc24385528897112c27c855e8897185422588ce889b0ed485f91168897) (q (ReplayFast.packedGroup 6 0x21e62f1876382fe29722f1c5e313b2178c43643fb89da1dc43b183fa8bc7178c43c89ef13d6275489288330ee227bc280910913c921e60bf84ed14ca29a441f850110f1178e2f18fd490db05fc5294497892e22b2325c959030627c22f1c92b199e21b438a838117a20c740f1851709be27bc5e883610e2a27540b589dd21be20b448f90e713b5078e38a83430bc608640f1864a9257333c436817f0e2a0e045e8836105b6295c53490df0d12128c417872b0d7a297c33590e714a916762ce8a0290db24ac496886d0a2e137c4f789dd13da477c4f2486d999e37ac4f689db13ca27bc1ae886c925b05fc28b84df14d2299c28084a30dd524ae495892d13aa140c4f289ef13ba40a424c8a41106524b64958ccf1bd6275428189ed13ca276c24c88ac925705fc66781f514d2295c5338a5f1ba624a62808882924f174457949258ba62efa491c183130924861a18a20923f0d743628a2c923b0c745e848fb81322942116ca6712362b0c532422791f608b469982271a5d246e19d8a54923317342e88a0e922f17342e88b0080cb019423b4915a04e2032489c96f013229aa166c2cd130924461ae89f291f7393470b82251aa11f8e25184a112b9122638591c4849b23ec06d824c824f2dec09341dd8e320772147c345051d08ce122823287eb127c1fa4189891206221e8c3d10fc521461e888508d4307c44e0432b86ce0caa145c52f03e20d8c8198341051507fe36181fe83ab41ac0ea85950d41243e1a7835306a22c12486c665156922ee28888ba89871734261490b89da13ac52149098b4e0e541e745cb8b963ec20cac33703291e7619e82450f39241609080e692032404512490389461a9628086a49203140486f88330ee228cc28d48ff8d12289247ecb550b9a2d5a47dc8fb16c2094459448fb8496090c5a2424d84a62da41268b2e8b873ad476a83c51d39049e81381268b33164423b41fba39e18fc0fd44b595463bc20fac341223507561da898f076a144483584b50f9e170a0e6c34103e2466c7a78363202a0f240e6859903aa46540fa80b88c7318b477145bd8b7a163431c862291f3162c1d941f583ea293a47bc34121d123861408bb0839f07c47a7919b039e23840cb48f58a261bec24048f38d5a1acc77441cd879207343f848ef8cd62c7a145c28b042d1b363668c18872719fc2fc839291db15948b448eb864603ec1dc48e98a2641da473c5371e950196032847891cb06b43bc44b5876a12d2471c6291d952216098888491c3465405c479f8a661e7a46fd00d11be3b4c3158edc91bf18a43168ed491b713bc2768a4691b335c471681451b51170e2e1862291af163429f819a918b08742b882168bbb2dec31185dd118923562d791a4808b0e842b98044848f091c54548d18d2e0b52467c4eb156904b6255812c8833106423348cd8cd625c2465c337130523260b891508fe31fc40528024918f33044bd48c583ea0872461c95f12c122f617591c891771f3c240427384e6421a2a1c543117504b61da812c8a87150c45e48c1826604c401248bf835a3c3245ec2eb05ce286a45dc543144a0ba45b848b9a0622de43328b76916b13346ee45e98932128c4b2428f86460a3a2eec5e90bba02e23f8c7f1004922be21a8480888f199422348a586a60d745ac47f187721fc221fc435087d21860978860913f184c8cb47858a2e1a4c196878511130d947b747859112145c349832d114a260c3c2897111370bf444d4785913e22244528983130a140c28b832d0d26482c180910b12e6260416f88af0f0a169c0428976915f19ac4bd48a59112261445289710a2e0cb434982fd23c20d0450b8f0f12e60c6c18e90df105a20740d687270f163c32454cfb1018d229644489850a2e1a4c1968341142e228625e8972913f22244b5489b9e223fd418d831d212d22568628e329113145c19683410d264194444488f8cd6297a444c1830a2e0cb4349889514ce22248de8a689113060c529888f14ca140441f88330ee2222244ac18314a6145c1968693111e299444a8a5520961b4c421c5171085225627783410eee206c78a883f213e29a2448c5f90cfe222a447c183184629a41a08a170306295c86f88330ee21404444d10914bd220e33282e3182921e62518b908a73437c34482df20890fa629c883e825b40bc09683e890db14047a088ad1036120c24b8f150716031a1c6c2dd0719219e8848ab4900f0c243da8717100d1de64449095054518de0d68f35024a1b7c7ae45cb9caa20fa0d1d14721f1068600b82ec801306840d180088b4b16942e5863686130c24381897d100e219c436906f12fa0c24433877890db2adc1268a7890cf1c0c3da834120ca201c18487030f6a25f48378ae704962a1a3e2cbbd0d122e6a2d9c70d0c1e1c043248103201e16cc29d47798ef22b9a184c30915d119f629b867c827f016409f45ab895a436a184c8070e061ed418485ab14c21f14573847f0e321eec17b88670f9639a23e2c4f7089a2bac41c8ac515b6169c27986650a9242642fc85cf07be29e403486fc8b57201c3da830906c6298456885ab15ce1c648c087c48b5713d42e6844d15d60d7c2848f550bf21a542d5881b1e2a1bd433f84230f952176273865b054d0c2640387030f6a0c243828a8714c22bac27b911510721c64562885d15cd0c2640387b512fa) (ReplayFast.packedGroup 6 0x276a1a7c235002227a4882834f148a282c4fc8a47067a43b431a882c869f00444f4910513da08d44f389d506be040e08189d6848327541af89e722d6014211ac01113d208d40e489ee846b27a400889e313de1c4488285f313d62464771420b8862111a0e9cd1b1f263a8a008c01113bd040e11a8b648023004460340ed872a342a028c4f521f61ddc503401193c627a4008805101da27bc1a98fdb13da13d44f286650616206c4108f150f862d944f38103094e120c06383950886112425f80fd20521bdc4ee85f9110a3db40e9410381da27bc7ed89ed06a62794185881b1e2a2d944f388210e561f0c332810306e201b404180c709360e5435e84490d1203f44ee888503a724140cac0cd00ee0092081c083018e126c1ca8e591c7601142fb40ed8e1a1cf4863860f0c0e040c807864901a23e62028c01113d2143402889d901a6222a028c1d3116227bc8eb89ed0d8a0d3c4ea89d702d614242e981ed0482065487d86051036208c3a28f150ed61e243b490ed21d6082c340809701ce02ec42b822f00a203b20e9c8b10e1a1cf486385e10c1e181c0818369201e03442358f9922ba35942fa8640802327a400881d28987129c1f040118022301a19bd0ed0d0e124441783358e5617f2008c9eb0022277a124c6d7094e133426786d9073d004600889e304921b4c38e83371586208c39688210e56206c78a85cd09ea1c041cf84cf09060cd450289fb06a62d9433289fd0f56031c2d3914106e21b0219ac33706a227bc5b2801b224a279c2fc89d901a6324a124c3371586208c39685cd21b227641248334802300444ef42318b4e18ba008c9ed158e08c44ec84f901a63f04008848313ba0b844ea89ef0d12306c417872b0d7e0dce2d3875e84630dcc2e384f91f82120c1a48f650a5a197c1a7824913aa27bc89285ff105e20c4395876f09860b6c17082e713ba276c13481ad053a2f9484b8bd9007a07ac7da914f0461130e35e86c111fe169c49c437393aa27bc28489a683a7301c4f189eb13be074c369891909ea130c411872d13ae093c19ad1410ebd074e4f18c0713da27ac4f489df13ae13e449981d3066a093c2e889d901a60dcc17089dd0c96217a1b9c3530f2e0dcc4f389350f29074e4f1893313aa24dc4f5850903a6275a49cc6d7018d24de4f585d113ad24d639686d707f124ce4f78933220627b2499c70913d91e2e0d682fb1e222f643c591f28c6719fc21140dd89ea173431980dd20d124be29d842a923727744f286651829240617a87ba91ff1a1c4f3438b894e0e2a12dc3490bce159c12d487992aa02644eb4863903a1b5433289e48c6b20748248a428bd30d142f4448f952603fc5674287891e18d2016c02d050d192e0fb86c888170c541bd424d849a2662064c2ef019100b6667802d136a0fec01690ff227605fc276840b14ca299c27f848f1b5e192a3b1c2e9135918662ca86188dd70c8c18a82a08bd306b47c3402da3ca21cc1fd8b230bd2102c66784ed02fe123c532851b0fb63c5441f802d14a5192e48d8ac28c6b1a1c31a45e98bd2333a30ec86314ad17a60bf83fb0bd22984247861d02fe29a453386870c6a1a5452a45e989da102c0bf8a6914a64324416881d0bd229543bb886314ce1bc452b45e982fe29a43438deb0d3a04e452b84c1823e0b8c17d8db6881705fc53043fb845a0a1a1c9c2f5081508b6116839313a908b611684c107f6458466743fb8306140c1c983fb0f0a192c4b485e90dd50fee11683930982140c28b89ed125e137c37584a107f6031a260cccf23ca13041168343072613b44f7917b13ba1a94250875e8983333c11684c1072627b44f783630a2e202c38d903b067e276c25e82f513b913068f2822d098214c466744c1830a0e4c11684c10c3a28e430e818509da1e7448044c1830a0e4c3b18a390982282451b90fb10363c5460d887911fd130611684c1199d24c62b78573242524be86c822c925b2bfc2e98b2687270e4c8f2481981a62062495ca650b9a299a481c33714cd0fee31083fa87270e4c667488ba1ee178e07383ef0bc521e63ce822c87f7034c835439387f608b40bf8a67005a43fc534402d894613b428089030a36295c3ed8f1501a6072c17a89c104760e4c016487382fe29a2298c5130a611e760698fce87f71b4c11685170f3a144c29890d90be6128c0bf84df124e43ec41283fb01a608fc8bf809714ae075c0ed82e303891e76369822d0a2e1d8c38d908f094605fc26f8a690a021baa3b1c22d09820d8c069861321161b2607385e3806a02da260c36303e22eb2116c22d050f1d8c4f1422d9faa178c66790ff045a333c14385e287f34504063428793aa1e7489d84ed06ca145c4ab89ed050e137c0f6833d1e221302143c9ed0b9a0d941a083791e220b6c0fe89dd13da140c27689db067609843bb866709822084411882503d61d043ac8771050e146c884819f0942085c364809707f11e7689d83650a2e23a42fc879d140621e4500479d8a2e255c43c89ec898305ac1ad89ed13ba276c3618261214d08b62f18ccf21fe333c2f1817f0a2e299c89d8a651256295c4da82e314ce29942e684a309da295448d822d071a098433388731042208c412867f0e821cac3ac877111160a1c360851b0bf2169c260879d234124ae1b288e90bf221e63ce90e109bd178e43c85e313c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc1c7427b80fe09ea13ec517241d09ee529818312dd09e65c890ec84eb07842bb423d8cb609d2104c2fb0541074e12281d283ff1a2c4dc41e385c644ca075c0eb0bd60a5c90a41bf89c606fa0dec2e10379074e28085ff0ba23d520dec68b081905be33e82a682db0cec361827c825304a48c1407983da173c361807904f207fc2e440798d86446413d8dcf041101be03c806f0049026e0b6823d21ce08f40b6809b03a605041a481ad05f618dc3bc80a702de09ac087416f85f6425c18e8f1082db08f40b6809b06920d8c1e4837882db08f40b681bd15321c5404d839b03a605046119177022205bc0e9809b15e2463c554868903c635ea0deca9902da074c0de832515e106f65768a8914c617fc0de43258136122411e430f8b2210a211ec23d03a50a5e14b880a83c724740f141d38136074c0f5c0ab0bd6292a04dc09b03d60e0c211422b8e2a441a0f5c1eb013608ac38a90e6845708ac0e142dd86261f5a15cc68909920a220f5c07f03d5099e46480a8845705040e941eb89be08ac04d81c307060d0c38a892115e22a641ac86c500220ce481d8689151207b40f58a6284572aa404d86f1038507ae130816b061e1e0204dcaed00fe026c2a4869509be152404d82fb189205b457889e915520b8c3448a89048a17fc0cac8951c6d026e26f854901360d0c7f0836321fe2a645788339223627a436291bb05b6034c04180c703b6169c2528237047607ac2fc81bd161e09841ac86890dce204435f416f85ba155204dc549013643fc0b684fb0d960f9c036816f0a2223240ca832482df2bc409c89ff0d3a2e646e3409b8a9227a487f809b166e2d4c0b68b3f0d120e1457e409b8a92026c1a18fe105b643fc4f4816d15e22b4c0b785f901a6076c11d416f8ba205ba0dec35f20e62aa48d7882e82df1d7c11885a7094a20044028f150e5641cc35f8689161d05b62a481578686446a04dc5e113d215242dd8afd16162c0c58b8b25227a17fc2e881ed06720d0c88d8b0f05ba09843798689045620b44178831037a1d9448f87830cc619a487e84c702da05bc15c809b04ce055a2ddc9e90bc215241a1911b0b762cdc5968b53167e1bcc344882f0f061e022ddc5490686446c0b585e115122a6457885bb1551178662685498a922ae22e4c245147508d624a82348b77247c8b8455585d22dca2a9c3070e610fb682e883087630f9c1d843e58cfe21821d8c8c9064b144420b8677024e0ef41f242118a2613ec36583e7215619dc46483ed077a02a420987ff04220ec421a83250d9915261b7842380fe070a120c51501a609021f2c0a90b6d090631090aa847b05040e14199847a066490342358d0e411486441f381a200920f7c2e717a5074e03f801081f707cc86840dd863a0c6c17f909680cb0f942fd85c903de16ea028c25b101900464f4801100a2278c07d80650e3227944588ac113da129c06383950cca3bac0e98ea30bee011443c406593c603ec032823513ca2554211854913da173406e8241211e27622a4c50b0209108e278823500ca1c5c4f686650b9a1b5440d8f1512aa03744ec89d520e6306c86585f90cfe108c4ee423580ca27bc08b871113da17348e2824083bb092c00f41358bfe092c2a440fb81f6278a081c5050d0e43cc7b0904881f703ec2aa81350da61c6408181dd20760cfc11a410381f62b042418555026a1c0c08185530f760d8416d85051235040e081835f1221155607d88b113d903ee07d89e2870f199c19d88a283ab275409189dc81f70194882830903aa03ea120c5f3016a21e469240fba20a03ec38084e9061227bc4f289ed0d5619942e6867f0daa20843958b9d21e903ee184806501f6075628289e509e21a1c4f685cd0cca1b5440d8f150f8e43b48648beb21e627cc4fa8119072503ee38889ee80cb3eac4b34051802227a403280fb026a1c642859037073e0e0416d848300a227e45238a430a12199460a8901145101460288719073e142c2938553063a0c6c1a084cf07023fe4873811100da0484843846d1fc5014638c850b206e27b487389d500a2206c78a90cb1202277207dc1d513d20044032910501f609044f140fb8e320e7c259806f0e0213341c083410aa60c6c18e83611ff204e409080fb21ce0442120c71921ce08d612089ec83ab00440328135a27627ba032c06513d5041627c87170a4d01964f18105046a00444f49105026a17d403285cd140628645269125105e20cc3a5874903aa031c2d3839509360f3a0eac6ef0a16129c1da86d703aa133405d838708f1019603289d909ea2754892886310590196377850b1406286452691250bfe20c43968231147e129c1da80650dae155433584cd16f6288c23b8deb1e9115561da900f0dad04d6082801113d244142f989190aaa0d8c06980e70d9247fc00e808d046e072c6a789d5026a05d46e1455593da0d3c561881b1e2a276489289d4869f0cf44eb4105846a004408289e880cb142c22783c1094e0ed436b900f099a409c5bd87eb207201943398f491c42155476141058a1627bc3558711020a41341c0839f099e0c4c19f8a1508d604440369087032a109a11ac01113d208d41a789e30bea17844f545f58a5e0f2606981db0791178688289ed13aa1bbc4f385e11bd604e434e89dd02461a346e345e18a1213d422390131422199c45144478676) (ReplayFast.packedGroup 6 0x3b6275818314ce2994128840c80df033c03f80ed0762007c4b5897113062a4440d913b1e2a2614037835f16ca306c17b836112fa19fc09782d30626285a076c96b1302260c2818296819f031c1d8807f019e1c541c180b507260cd40c18a4901da297219ac3b122760cd21c9c3830e2a24c41d04335803e0ec44b8871506862614466853921d225ca067c07f0762145c21980cf0e16111425783bf09f602d468d81831491033e1d8801f03060cd42758a6914ca14041cd80cf0a36294c09787db1e2a0e4a19ac4eb1646146c5308a6914ca29543ef86870cd60cd2219c3b1068613ac03f801f0866112c1b2870b0a2610ec33f896b0a06146c3ef872b12e219ac35c85a71301112e27583eb130a0e6c832896e8867145c257897d086611163858ed0886725ac1f58985119a0cda1f5ca65030626021f4c3e919fa08144e943e99be2308472b43e594aa060c4b843c98b4e1ae4448862e875b19ac570439b8a0221521c7c7390f8211121a7c5cf17690ce67698e9907e63442150c251067109f66e38ecf08a63ae213dce79040638aa115c48b052d048e17c9130812b1a1c3458aae80df22844c1401f812a007c27583ad02fe279200fc095003e01bc8ed839b119d01be04a84eb04f9007e091809509d609f4037827b012a146427584bb0972476c1d688cf14ee2b8c11581ed21920a84343882f048a17fc7af8bab003d09f60c28a5e824702547cf84eb14be06144674095812a0194667409580fe019461b40758d121afa032c34f012a29440328075228a299441b88250ee21a5403784ff091a146a03ac09500ca1a5413d806f14a20cf453490c9105a20748248a5e80cb01fc17e833f012a299c62480650e2a0e0c7d7807514b9019604a8a5f012a299417e8c49093201943fa869504f6048c5344065889e1a5403240cf94ae1a945344095812a09f428b886f030a2af419e8ab5030a140c82488250ee2219a04ac34f20960f22035c09500d6033c1c743c98792061455f851710de09f455e833d0e3e0f94037890d11450f9628b886f030a09f455e833d03860f94416881d0db620dc2e3864715750f9686590ed18362a841f28ab687930d3c13e81830d2a01bc03f8985130625b419e88a30cca25ea13ec27d070a0e6e624870b05fa416c083427d870a09f41a7c695020d09f603f827d03062614876882f1ebe25ec22e83259bd625ca13ec69500dd08b688d8a6e837f13940df41d591fa2d320e9c49914ed06ce3328aa4819723ec5248afa814722bc339409583ee032c1f580a3012906760d990b8825b36fc22b8eae8257075c14f410780de041c13d412389fe2e448544107889e04ac0838ccf024627bc24690ed0d0e20bc4198f5f0e9237ac09c869d13ba07548e3845f1b5a02ec11283ab085228bc6cf412382562752023c123008d04ae0838ccf067e446c0bf8ccf089e04e434e8a6914ae1a1c2604107999e0d947888cce81bb13bc4f6406f870a01940378081045601fc184408194c205fc4f3406f80ca0e1413d8a6102fe01bc4f38f0f15ce0d94575883f105a207444d839b0f162ba2037ca6102fe279c13e8a6102fe060c4be89e705fa312453c8ae715d609142ff808110b6031a032c38504f601bc1f8822d00ca041c03f83f1045a45140c1878501ba04b4491410787e208b403f827b0f0a041c06ec3f1045608b203ac4ed14d204ac3528a5680cb0fc411682fd0a2e26d489583f1045a0bf419f80dd00ea26d419f8065064a2bd41f8822d09da3e143528aaa80cb140c0328a8107d229da032c35b0a060fc411681d3048a2b8c46984992212019488d8aae80eb01d44da83f1108608b203ac3f1045a0bf419f807501bb0e0406e837880eb0fc411682fd189201d2083c96b14a21e34533407594a229a4532835d03a501be1c2827b00ea01bc083819d030601fc4bc419d830604241a7819d00d50d3e1c191450f0a2614096c96d13060cf44bd8deb08b625ca083c503136a041c56a8ad9224a20cc3b89109159d041e42183c90306140c4c08985224a20cc4bd8771221101ae073806b015101be03a838504f647940bf83fb136a27bc03783831bd627b44ee89e5020e116c2e39085069d01be0bf89e502fe26d44f78957224a20cc3b8874910621dbc281833f11520fec288895702fe27bc3bf844b076a02ec066823310ae21a408c80ab0bba165489a806e81d7090c8164075870a09ec075812d14ba0bf4084833f00e904b652e878508660e0c5339145025a031c1c4ca6914a2297c280833d0fba3ec2096c5110f0a04b43bf85f9017629a44b58a510a02090c1c44433a096299404280c714d2297c28085ca881b169c5288a5f0b9e158a03ac379063a01d40358025015243421e4c1090422067606880cd071d03ae1c2827b01d6374c1fd838314ce0cfc5108a691bd627542808a5f1106295a075d1e501d637ac53389d514ae128c52f89b5125229a2075c3fb0a2e13ec1df8a65079221a40ce831d01d50f260f68a690a020fec12285ff003e02ec10843b18a2e01fc19643ad89d6297a1cdc4ef15d10e3e03a8024870b476461b4265a39e3c2a032c7db0fc21dc4032874d0e5a09942d285a30f721e9448480c7075a0ed42558eae84cb1984219868304ca193a19cc5ff07110c9624c8ade854313ac56f42118a221b2c27d8211076109ee13d8fd4852f)) (q (ReplayFast.packedGroup 6 0x188438e900713620a8608888c71b2d0a2e08888850965062e00f80110516062c4d6817d1311062e0c5817d05ca26544c88993092a199c34384c4831726344e389c5031626f2145c01f0022061c0bd8fab16262c1c5888b15231a3d1c3be408b811603948c44287957a05f453342798d42034c045918884eb07c48d18f3c847b129c35d42338aca0eba115c1d7047107ee1888cf083b301741764081831a0c047b7920b1fea0d9483c831b063a02040d6909723e63c340fd871a8127007c578408181b607641999079040a092c7b7831d06ca0d04040808500e2031c80e85a71c9207940ef82190b7a089a040cff51ede0d940ec871b01b60ccc83c820504960c8418f831d24160c041a08d2b042e231436f85db0dc2024c040869d1cca38dc35981e51cb9024e0388ceb01b60ccc102824b01b2144404984e7086a02e41dd842503ca43147d141d99fea3dbc18d907924160c0406d910b045608cc10281d900e208f4695863b0a2240bc1dd8147087e012480f423da4163dbc83c8301221608ac10281d900f601c41198321063e0c6c042901f01b640740b28ded210e00943f8808f09fa119c2888463117507667b7831d20f23fd4180834101b618f431f8d2b04320764038901d044d08ce180910b0bed08ae00f80db061208145548a630e8e2a62102c01f151107fe45f90111e6907160e28203040a33ba0fbc41b08cd074e00f8a98831713d41c34185830a2c243328b0c830b199c4774183830612d45518e8b0d5e3bf20c1c65f0f0e2a8c77986b51d1905fe09788d082c303846a94157803e0582083c6590c1a1a6207cc61106d6072c11c81f7079903b60e5917481bb007c5c040cf969e173c2e68b4681571a1c0ff4081803e2eea037c5cf0b9a2d02032c0bd054100b643b801f803e06140c5806f13a9007e055806f070a00b48f2806501f208f4145801e80cb01940bf80cf14d200b48f284bd14ae1e741b180cf0a2e0bd44054065819e27bc4ea835f0a0200b425e8a9113ba206c78a86f50f5a41ca016c4ef01ba05fc8f2806501ba041c436817f019e29a41ae802d0da6145c5488667050e128c40d80811e2a0ad42fc83e72222044452f85f720ae19b206ec10713b20e448f2823d088e2754076895704ea275c0f689d501da255c06e808102d608f406789ef06ba1b0c25e8a9113ba206c1b087451e2a1e24839825f0bf2105c05d82f51f7103b606789ef0a0213bc82c8bc880df01fc03740ab81563ea406d806e8157055c05580cf04560e0c38a802d01da3fd44aa40ab8156055e4c1807f077d02ae0c1822b0466055c11e80ab003e0d0c7f082db09f601fc36580f92236074c040824181a6144407d83e704ce039a0e9c24113ba21144ea41578306055c03f810701f2074c0bf8a5702fe128c447853883a701fc7ea815703a601fc08380f9047a09044ee89d513b22fac0b581eb105a247c434424182fe1872119d1e500df1e14037422b8a2e108c4ba41838456033c0c18a68845708ac0678984845701fc067887313dd08461f3901a83a708f403f89eb13da279c41f81eb042220c44eb80bb0ede08ca0e7c17301b1033e06791d9186e033e0e980cf048208f207cc39313b5033e3c280cf03a6458411581d3039e03e483c806e81f30fec2ce80f904f20c220e7c1d3039e01bc8f2433585ea443c88d41cf86820d9436786210dfa1dec0e741d3a1fe074c0a08107066a0e4e0bf8a54866b0e4c0e98335227610340bf84a305d22a4433388210e561b042d3808314b510360bf8a6487270e4c0e9433583a608ae0a091e483a708ac0e9839113aa479428189e5092e1d7a115c3bf03a72224037801f23ca276c43483bf0cce1d7c89d8335106e208c39688210e56173c11581d301010fae2c982d4812b02543e543e5a3ee43ba1e4cd551a52115c6a343bf872627b21d8c1ed0dcd0e6e07f8ab4852b0e5406340ab815617ac1a48f3c81bb037414a823d00fe05fc1cd84ef00cb08f403f85170386295403281068737145c1c9838303850a561cd80dd02fe0a541438a68872705fc533429581ba08f40bf91d90706299a06ec23d00fe0a548ec838301ba0e444ed806580ca0a2e055828a8723041c4ed429580fe08f422791d907220e0c387829513d90e461c8807f047a47641c180dd13de0e1c4ea42758156179413a8d2a8723476411e838300fe27b214ac2770a2e17dc14a84b10cce3bea11ec07f07f602048ec83b1072603b403f802d047a03e4281839113b6436403243b180fe00b408389db047a0e4c03f802d01f2140c1c8439ba276476211ed1d921fe03b6076807f07f60202076c07f072600b411e80ed13dd0e4e03f802d13a90e461c889ec871322945b18355171507ce04f81f2866b255c532420b89e6082a199c3eb15d90b4e2828acc83df0ccc0f742978fc628f211ec02d121503ee06889e081f3236c00840a181f208f204fc0a101f500b60a0802c813b0d144724003813e000c04e427989fe0e42116c4db000d08ae27f822a83a712841e4406f80de29dc0378297045a09e4281806f03a622b453f422d80de0a5c1d8834305a60ec403781d30cd614e411642d380de0ec48de8a80852f007c536427980de2942076c503091a09e2037c06f14be060c03f897b00df021403740cf803e0f92037c499018e01bc06780ed03060ec4533913b0711) (ReplayFast.packedGroup 6 0x88c19682fd098b47bc10244b986b212e2238c8410cce204a06bc3e70a1a188410d83df0856035c23841a3834616dc2628c78899f17ac1a484cf0b6d168e88a801089730b8c34481e3223e204425c913880431744010459d8966148a2cac97106ea2a4a065c0cb12d515de1ba8ace803f0f0400f81d28ac737046dc83c51b79156e7ac8f388aab1a5c56444cfa1f202b4267436782fa25aa076c36701d915260fe85cf04a22eba29cc0db07221a4c040c07f01020ad21bec34306f9032619f80c887db0d741f686f88a2f1c4c62843938a2e2a6a053c3d7014d0e0e13c85390726118c2a4801107063e9a2a9c44b0d12024a2a4c3930a920c040c6454988c60e4c13c910b0319026606d80988727118c29c82790726026c8d889548727026c45b409986ea02641c9454781361a4a29cc1410d26026c23141c7838e150228dcee11dce18a4728437f86c60dfc18a838101a6156a1d6c6670759146629b88968a2f199c3358bb88a270bd41b18379062a217a283c4f90135140e7a08332838b071430f450189ee0f9c6014099856a02641c244ff8b222daa011c8d90046358c0a68d6c87370e6c54744fd9c56053c6b744fb89aa170c3158e131b9a3ac2094cab5157e2a840948abc89df2a943448ae289db403c38044eb918e26c46cb434f83ce077c70041c7869e071c6be81451b71071e1e281c7028a36f2274c4b7052e3a121c6c38d08950dd604c811686970d2c1ba890e89af135c52e44099c1a387422b8d9c877b1024739425b89f2096a1dbc3bd076e12ca11acab7150608d455f44e382fa29844468a6889bf119c8e944d782fa2aca267d0cd07463ca4449449b899e202222fc8b52105117627b84d721b50b961728aba87ff127c09442e587fe0b944f543ff82820ffa1fac3f516c90ffe03f89ea87172a6c07f8ade866f04844764233873e1a8c291412985c604a2118c66509e64832094c68906b219940f18fb30aa6203a08bca51072208c41ff896d022e2a043888336822f08c408b89d7072229dc22f8a7d071629c438b8a7f0cca13cc0948a6f219620b4417881d1ebe1b5422e84df046629e2094ca7704620e441c58a710e2e29fc279811713ae0d8417b849b14da3d041c3881b14f23c54254812f183631ac33f803702523e6a24dc38b1bd629c222fc3ff12da126c19b43ff822e01fc4eb4231846229c41c5c11713ae01fc0c0896c866f06045384231822e3fd44eb411782fa29c424d833715020e2c53e8a730722045c53f83ff0bf21c4428787b714ea13d42e6823110062074321877714d90e2e0be8a7107220cdc5408711073e05f45388391066e2a0408b8a7f0d5619fc24184a714f229dc283811d1e621f243e387c1101e082c0a790f4866f0e4419b838b094e29e453b8407823a43b41fac7cd05a50e2e1c8833702fa29c424d850906be0e7c38b8a7f071629e408e849521da20bc4198f5f0e92117c0bc83ab017610b21c5c39114fa142c36b90db14ee13a453a86650b9a1b5440d8f1507150cde0be8a71093629f41af8a730b4e101c53f83f514f20cdc446866705c629b46f58a6e880f05f4538910507210fd61c88a7702fa29c424d8a7d14e6138c2d381130a121d0c33284f314de0fd453a84f7080e171c36a881b1e2a2f240bd8a6b048225b21fac4f30cca17341ca86d5104237ac3e183f514d9101e53b8141072213dc1f38c5b21f2232420380411e520e9c5fb856914da03fc6c844e38a1a0e4224dc39109c6275c24d88b114fd126e53b83910e321fb4539849b22762a0427582fd0f7513ae53b866509e61b4c1c88a6d0bee0e1c77d84a914f1138e1c88719028213ac53f84e322762a02271c50909c513ae2a3839089c729dc4eb86d30cca1d0c27144e58a161c643db44e394de0e9453681110bee448226fca7f0b9a29d2067c0cf16a1132680b8c1a8983130440344c787ce14343d381270855068e27b81a318b513168fb87e50f4d1306318877c897b14cc8ad44bb89ee43e225ac4b5165e174c5b644b58b9e1734595434f9b8239dc0a28d86859b0b3456c41d583aa12d42e8834e896b24945d944ab94ea173c56b4489922e2bec2e78b1a88b724b458c43bf94fa249c56a432985621e8c22d83bf0ba21222193c171085e065c005829d81be211c194831700c2171c10c8bca80030c9c000829c836f026c39140a7868a0cbc2ea81b7014e12aa258c113119112be21b908711d60c4c10c44ab86264402251c4f30665007e00f918e8137007c04d4011803e00420d5c01f0355128600f916e8933007c5c34497803e46ea246c01f2279122e00f8a0c8913007c4e84463803e2bba22dc01f1391112e00f8aa8888b007c58e4433803e2e4a20dc01f176d105e00f8ae4831f007c0c7440d803e298a1fdc01f166d0f0600f89e8877f007c4ce4393803e2d221c8c01f14f50e1600f8ad28667007c56e42b5803e25fa13cc01f15d909d64738f50846712a480c41af82fa295a0c5c279232e227c0c58233120d062e13c9197113e09d41a081f11e6a0ad40d881af031509c66be81c79b0e0f146c1418b8ebe302430181c70bf2072c0f082710f56062c18441af803e0ad40d786a1066600448b9819686670f040a080d301ae021a15ac279232e227c13a834103e23cd43508125075e15b406982b486432aec172c17d14c90ad60e581e905f2))) (q (q (ReplayFast.packedGroup 6 0xc4416581990bca022c25243af8d3a0a4c07180951a310da628680db00d20f7c212808b09ba474424e41cf81b640748e181cf01b21e4c04883ef06d20ebc45884c303fe47a2261c0db093b17dc25243af8a1a036c089824d1e6a0db427c885d10d50db62fb84931fd90da606d80d907de02448e1901d0622127412682170582075c286836d06d22b1c1d7879f23950db61b682d50f220b5c212449d8a1a22c42d9836d093a109422fc04908bd1276188831b01b6182c24e887d22921296071834f1a2d12761b6831105aa075c10b91e889270e4c12988b889231a2c3438b9e888b1a2c34384451741122680c801080571f9c20e85370055117e03482d488b711ac383445394ba06044bc441f96ca20b440e83c520910ef68d485b6838307041de8e7108ae3a1a1dec4530779100e8a186ec87eb44ec04943d7876a130a178c87505e23d721e7c5d107f10f1e75982fd1d350f1619e811683e73e2c76340c7852a031c0f987ae87873a645e28e9a8617157c18543a9953e2a5452a8a9d151a229c332801887372a945718a5f15c214248da43979f1626021cac619083d0e3e30a8fc087132ad452f818112f50d9e1b388a714bd0d9e453897b03022ad21a9c3530302243455e435392f619944c1434f917206140c089b0869b3adc74f82fd1d990d2e3b08e9e818f0f3c0634347894a031a194c397018d0c8e24980c686331244063430f878e031a17ec3c3018d07ae24381ea85cb12a422f42d38b8e0ca2167c63d12290afe1cd89de853f0d4c1fa429b8282029a149c0e50af50a461a6838880030c640004191898a0d1a03cc33d00f100260c880088517050c0a78db2850b12740634271953626945a2426b830224ac52e424789420ad211dc57520e508d615a8f0f0a51088e4ad845308a236b210ecda512b61154721420d83e20d041b1832e8417091c55d41f389e20e3a0f5c8290416199427983050f8642820e3c48908b506964d982e7135504862c8810f83ee0bb2078c2eb0ec5029e803836712e9027603b806d004900be03b802f01ce01fc365850701360ea404e91030dbe2b1c053802f1f8207cc06980d1220a07ac1a4801109ae020c81980c7096610dc44281f706da03c410b869111d60c0c2a1846f1cd639fc1ca84ee81e3031c10681e103ca03d40e340a78136440c04e86df005e141c7e081f320660ea42869105013e07ac7ed83490d96004c07980f102ca139c0fc8011083a0c8404180c7014e07840f285410292158a053c217063a05940638007014e079c0ef88651eba0b3c2a18e2b1a0639f41a78db31cfe3c8479380b0814f031c1e2856305fa13540a48f210a821d3c0ed8f2509f5027604d9103005e141c7e083a9220a07ac7ed83490a5a049410e8323013a059414d8110813b027426b8050813b04940f0808303ca031c0fd81f3013a39e45f2807f03ae150c008888505a20c8440f88de813b0ce404e83f31c7218b4172409d9a1233ec68183950c5a0dc45d2405180fe0042017c0e5005d012e0fb84b2805f01fc01781eb0022029c04d83490096441404f8fdb00da020c012809d0642322c0f889c103c2150c028409d8106026c2838fc1220a02741458542813b020c063809b1fb607ac00891050642141c1a48f650e1214b432f80510606221411a834b0b4e138a028c50706923d9473c84fd0c5a18a473b80511cf500be0f580110136141c7e080a70692012c7b2852d075244147ed81fd0d9609dc148866f0ce2167436b819b0806031c03681ad013a0f5c5ec81db0832182400382d304e215e401781a50e9e3c9419084d50d8e38543168e12814f026c28380a71f82059414240a78136141c1a4804b0a5a420c14980e5014e141c04d9083069214b4365805b03ae04445ec866f0ce20afc0cd40a781363f6c283809b21061b5c08882990ce20a6c20181e880970ea404d9105013e07ac7ed850701b60d240fe86cb0b8e179c109820f00c201fc09085a50e121b7c0458fc10b3a1b5c0888fb5021e2ea4063830f04ee09ac053829f05e2076c1b68223047610641e2800705a6158c2b081a70e9e1cd4025459d8136141c152cfc1050b020c25941218136141c3808213013e0d2436f8121054a01b42ec4121875201fc09080e50b3a1b7c04d85c700c2084c2f391051fb6141c3658083018e0c3c7e084b3051616ec1818543083239f41388285000d04860368120861f203418785b48b3b026c88286df0a1a141c2de80830b3916f644283030a8635cc73e8e6b08822a52165c439232a28ac165869c8b77066c214865d04e51696881809a8807235c78543a983d6100c2f383a888070d2404d81eb080614b20eec09b03b9131628384f903b912362b78fc6875f1d9c1d744458cca199c5c240ab815625f21e2ceb71d3e0f1476b43ed852e12dc2fb81110932007c6c7437d917a230a17ecd0d1a220f1468442d39a86351c1e28d4c83bb1a4c24682b50da60cb429c82fd098a3124121809303ba112c1c185ff0942201c5f588310e5a435460441dd856a0cb417e8c49012614e426281ed048612341b083a506fa201c13c90c90d0e14142ff882f03ba0fb47af80bd037611145fa811905a5123615a85a50b7608141968c49012612346f580218a72090c369844b070617fc37988310ede1cb407590d5004202ec063877f070916ee17e818c8b4b) (ReplayFast.packedGroup 6 0x331423c810918d601740858079016a024c0109063203d024e17981df0da207948f98be880f3131413484d309a20d140d6872707720b1436881e880430d9c43882ca803f026c196401b8012070c06080db065a00260048093003e024c0e9802121fe006c1028081022e02fc1808078817f44ec0104093936a0086004844b003608141aa80930d8a008416f82e303a60f040ee808108c6045c1e28497081a07b428490cb105a1b9c05f80c180fe0ad2010c40d0012112c010826103a60774231830701261424814882d103a412419940bf90661d24418876f061a0d5405e853904860acc0bc402181260024225801b040a0d5405f84630f1e026c20b8021056902fe049850902d61b14004844b003608141aa8553205220b44178783057603741e08081022e0f141d8401b803603ac049401b81da0024225840d0d2a074c13080bf0182006c410872b0e82206c39b82df0cce1cfc14484170a6209e40b683c102a20dcc360416d80fe03b6206800908961a540e980bf0036206c39b86d3056a1a4c29c80eb01260b7c333873f082e14c4180854904f103ae004844b017e006c8cc840c818302fc1b1800908960c14183833106760f141bc81d301020b6c1e0840d046a037486c83ae817f118c04d834320ca1a4a00dc01b022e14bc16d80810782002422580bf1846024c2a98359081a03748658509105e20cc3c18749057a05e40dd8484817f006c08b908f0da61c6c04090d90d25019673b8e6b0ec239ba004c40d00121bc404d82b509421c2c049850904f20d0c29c917b00ca0812004c009040a144c05f87d5081900261b082f500123d1408b400985ea118c004836100f23c440e9407984f2091423185cf03fa10341ad849704ee01e4718867d0cf6315a05fc3c100fe118c00482b5094202fc1028335035502fe1b0823503a60ad4040811703da103405e835b020e002413c85cf092e0d8403c816d105a1db4408912501d6024c2fc851511d21c1c20b867f0cce1af4042831880373de4199400986c2103400d8513040a07d408b8deb0012074c1c282f522360e04189870f0126140c40d87451e2a43248398fb9229a105a00dc2b5003607f429c401b87ea045c15a840d0036081412180bd0181006e2068361046a045c05f86d307ce184c00d8417222e0fb409780ec817f0e1487d80bf1036184c78a86331835030608b820503da44ec049840d06be142424b86c506c20f14199904910361d1478a876b0f1205e460d822f04be0b6205fc2050f1a002415a401ba276024c20683610a2608d437881d308c6128c1c34009881a44ec049809b08c643ec2be8deb03a60d842068497040a44ec049835d03da026c23185d309ea07f41e286c30d0243ec342881b00361d1478a87890c02097c13182f51f72030405f8229001222ca20dc34306f10e3624f84b881bb112c08d840c803f151c1e081d3003e0e3424c841b0866037425182e321790e361c68462888f04446c742a5854a0f02007c01d001e1efa152c011054a4452090c06302410a9600884f70e2227bc152844688a303941e4444793aa004480c84830e2e27b440388ff21da20b440e84510f4e0f7c05d85f9223a27741b089e520923c442234451a1da20bc7af85050756116421889e487933df43ff8fc687370c44859427d81ee448a096c27d025a11542288dbc85732ad414a8ab284eb229c0ff418d831a0ae4083830107021c5c388906f01c6006406d808503ca09d422983911e9a0e6c68283c91a3d0e6e2d088a7154a2a5416f839a87931aa469043919e1e09948f9418d810a0ae408380e100320c041c0906f0e2209d41c8818d07921abc3538d3e8793358435a8d4087231c4413a87171a7a356c35482651ab10e0e6848d111096343a15cc301020e0e0438b87110032407c8aa8f8e831b0c041c0871720de021413241078102041c1e480d5072203f40c683631e1e18941c1830120ca0e0419881d308961c3c13082df0cce024c15c840c879303541c8818d01020bdc08381cb02b242d21c8c40d031a0e44071801901b60f2417b8a1718d6081418a8417010a270418c84531a1d0f260c680810032041c22583010d2a0d5c1c0816903a61c3c08c826105be0ebe049855309910e4604082430721041e1c8824304090066042801881ab09e412885388033120c06a83af020e02041c8844b04a2090c13c8383040a1a5418081d30702199c16f870f01260064206410781aa0ebc04082f7142e0e4418982430792081207cc0f9020d0f260af8c16875f038c07080d50952036c0af81670f760e043888807075e1ff40ef90b504ea0f242298ced1a1a115c68c43af8952036c0b38381100e1c5c388815f075e00d42298071039d114e02b829320f240721d7cceb1a0634446768057075e34343b084571a12346428c8fc6875f0bb48e786b31a2d0db655d818114c9035606a818c86d3036c165c453156507fe06d838881ab035406d84a900f601c467581cf8a1a048c3f288168247143433b88151fd10356254807b00e2059c0af8165039e048c03d850d01aa065c1e681ff0c42086c37482d7084a0f7c26e808b23a20db20ffc0e30d3a02541d78d19011613dc267883c824705940af816700e201ec25481ff039d041e0768123020e305a0ffc47f01b601ec3098197116203b41b483af11aa07c40ff8f530bee)) (q (ReplayFast.packedGroup 6 0xc7c22d40cf8a6616c42b385650ad2079c004801f0ad6001c04c84bb007a1c4412f85af019e354c6a383d31a52052400884a90f420d3c1a980151eba087c0e340cf8012007c01e85b10ace079c2b58711019d03c614781b8819f077c11f80cf1c7e382c1b880e11fe1033e1e987fd00ba12a446885c10546150a04cc4bb090639e476f80991d6603740a48011016312a43fe409b86e203844c640999d3600cc77c874f1fae3c940ef8e150132161c329844f1b860aa409d4081810226044bc85cd13050206135836906da173455e401f807a00242b3856503ce15ac2b485af0b62154400f80810976097c04d807f0022042c76f8e791d363b2417e814d1d661aa46e180c31dc1026e15880b0810315442d885af0ace15942b4856b03ce00f4004801f09761c4412f808103be1e6404d8981136239f476f8e4f1c3203c431480111dca05fc37d81a5055e3ba204dc1e70f3202042a885b10b5e159c2b285690ad600f4004801f09761c44036807f0022044404d83471ce9026e008854301e2221419b4081801215942b484bb0102022c47640818ffa10b200fc4bb0e22097c00f80811d2e3b3473a8cb501362b541c98295068a0bc45d282e11729026e00381fd1fb21d5c7c187530fee39d4766828100663b2465a809b073a1aa43328ecf0bae1bec2dc8eca8137173414a8ba717060b841a282f1172d02063888274803f12ec06d82bc801300f42d881e70ace16bc13c8009056a007c19683650e163c4424c80cf1c9d007e00482b5003e00f4040870b065902062b285af0b62055c1a0808111320a5c04d8e46819f094408383fb09d20ba424540098b5e00240db40b19cf23b7c35a8ec8813709e41258204803f16bc00f856b000e16bc13c803d03ce15a42b285670136077c0678e7d1d3e393c70c83050c521d3c7728f250df63ba47fb80b100aa37141e98eb6819f15ac01e870b0b5e16c40f382de813700f4385856b03ce15942b385af0b620b7c76f409985b21aa411b8eb2807b006c2b2803d0a6616c404c81e71cf215a474d856b000e159c76f80331df21d3c7eb8f250fd216bc19886b503be3854764809b0b0e0b643298dc3089e0aa4429409b9d92147c65e81131d6604840ee4099807a079c2b585650ace16bc38e8191000e39e476f82810a96392a01ec56b0ad215942d785b1007a033c04c84bb01361c7412d82bb016a01fc11780108137075418b85650ad216c42d78567019e026425d851f0ad6001c08981e70fd20d0419f8243040e026c11681a90e9e3c9408082d306ea33ac0ef8b4b0242199c7f6830a8203081c2d785650ad6079c06785b1013215a42b384bb0fd2075419f8243062e147c003803d0226039c08081df02420b3c186862904f5081e2d78565019e16c404c8569097607541a0820683ab15942b581e7019e16c42d780990ace14b438e904f0b5e15942b385b1019e0264296871d0ad212ec0f3856b03aa026c103c235016907562b285670b6216bc06780990a5a15a425d81d50e3a15ac003803d03ce14d4299820706620de41218363109a09ec2ff84b5166109ee77282811cf5026e38e80071a2e340c1408c3f048502662b385650e361c8404d83431126026425b40cf8b5e159c2b285690ad6079c067801b04b209ec38e84bb1f8209fc198824284ff15ac00381e70ad2159c2d8828104fe0d346c587fd113a077c45a90b511cd09ee38e84bb000e30fc121828104fe0cd46c542598592006a06ac8e31c8d026615a808101aa02d404c8cfa819f079c2d780cf0e36026c15a80d51c55033e01e81e70ad615a42b285670b5e16c400384bb1cfa39ac73a82fd087a077c7378e2b04f618a473d82cf08420e6c162852d019d090e38e83d904b100f60f3856b0aca159c2d7803d066616bc13c85b103ce15ac2b485650ace090c00384bb1cfa39ac56a88e1065205ac0ef82ab1c56380469d80e1044a157219ac07f0221090e2d781e70ace09dc13c8fc11cfa13e41c9403d8b5e079c2b585650ace0ccc2d885af0ace15942b4856b03ce00f413c901915aa001c14082431d3d00f613c800709762b541988a9b050209fc74f8e4f1b160c141f9820306e21d4c68b8775007a097406d801924420582199ca9b066306448f98f110e390cbe69d8d530d523552186c56b000e079c2b485650ace0c343ad8751060a38e2186c1e70ad216c4185ce2b1c7237e471f82fd00aa161c3298e471fee369c1548e5108de35920cec0db1c0e38647058e1705fa0a042c186291c2234bc54d8019033a4882183c305034e486c735430580663f6413d8ef91c9e080c76f42df8e4612dc1c8849885b3015447c401f803e1c8a162c39b11310af605a82bb845a045a159c49313610a262e6828684c701b43d0425f8e120e62121c29515bd08de0248ee0846b14342d785350a6601dc0f381df052602dc1c0808d011e1c442158623109a08da117c4d70ba2045a114c2951d3107b614a83c2801713dc1de8c5b0f2612f400582ed07bd07762fb8edf030a353c0ba80dc83a71a1c5b2903f0d71070e27a829508620c2a0d5c1751b6505b624887c482d740d4681410b877e045c2e884aa81db0e5421d40eb8dfe0cba06ecec91d66019c6e140c188e635fa05fd00712e9024e26b8ea3052a01e652f817d1569008603f84c5003612a409784cd099611ec7c284f705e6) (ReplayFast.packedGroup 6 0x97c0ee826b04fe10b421183e1069a100c35a83fa87670a34164827f066209ac12f842d082e0cbc2f9852f0f3e0ecc2fb8c6b0ece17b42a2869b030510b631f879f010a081220bc33104d617dc14682c902d2097c0ee807f082e0f84211c4750305105e13585f7069e060c061834c851b0cc412f81dd05b20b2403f827f04d60f0c2f782ff010a079c180828d069e0452019c35300660e22206c0b5011a3c32201ce751cd60bf473743ff8632229c56d43fb9d2e3abc3b08ec680371f4400d43f78976006a1ebc3d7003502c6058801a87eb41bc00d438f871e006a007c00f0035073e0e7801a87e7100c00d43ed8b46006a06bc0d7003508f611e801a87d7139400d41a38346006a1f4c82b00350f7e382801a87b33fa400d43d58a02006a1e9c4ed00350b96172801a879343c400d43c788ba006a1e1d07d00350f0624d801a846708cc00d43bf898e006a1dec68f00350ece2c2801a87631fb400d43af9202006a124c24900350416082801a875720e400d439f8b56006a1cec6e900350e66226801a872b2b0400d43918a4a006a1c6c7ab00350e1e296801a870b0f7c00d43738f4e006a1b4d0db00350d9636b801a86bb22c400d435b8d56006a1acd11500350d563db801a8393072400d433b8fd2006a19bcc7900350cd65f3801a8667319c00d4331a106006a197c7bb00350cb6563801a86531e8c00d431fa226006a18bc87f00350c3661a801a8617213c00d43058f52006a178d07500350b7e7bf801a85b3142c00d42cf8a3a006a164c4a900350b16253801a857b143400d42bb895a006a15ac71300350ace386801a8557143c00d42978e12006a147c71900350a2e38b801a85031c4400d427f873e006a13dc527003509e6291801a84eb148400d42718a3e006a135c4f90035097e27b801a84af14f4017879e849b394c31c8eda8153006c1f380a904ad090600d9019048e3dfc12680e504bd064e00d81130a1a13dc06982410325097e3f28c7884b71d8475a4257803613dc36b8f67082600ec8664255a032006a121c243002208dc1ed83d5049b006c27b8f7d01ca1e9a121c01b002213dc11b824301520f22121c011048608dc123c01b09ee0f4422887a68487006c00884f7048614347be83e701ca10ac1fb86768487004411fc01b09ee02a47be42378912006a005c01b07ce13dc286800b034647dc8d484bd239508d662d801a844f10440a782239aea05ac247406f815601ba10fcfc100350876380801a840f36e46de87611b81081600285b4820f0d847898a1681f7145408340a989ee0f9c28680fb0dae12c405441dd8ade3a0a0dbc173035705c401241159dae3a7c4258ecc8043006c25481ab1582406489681f50be601ec17c8c6b00e201fc7e080b5004217dc08a801d22e6036467589b105623b7a0d5c01b00f604bc254901905f23314635807103ba01fc288839f1f8208cc28b81ab004206dc08a801d232645cc06c8ceb0f5226c41678ef10136033a0eec555003506de2d081b683ab3e2c0dcc36d130106ae00d84a90a223f041198517035506de17c801b095214443e88fc1203e06ae01085f681370e2404d81a9852a0b2a04dce6d1b7635140ba809a834f0fa408b41a585f20676002817f07d616d20bfc0051ea1055e4638d8a824726f414a89be824346fc00281e8820f00142c74101814e0042078c225146103762ac81a6819f38e44258e488163129c43f4099800a2032037c2d30be63b8202ac33f05f63c440d691f311ba413a01ec8230da900ce332899280630ffc0a1838c805b088c10e401f878e3b22004ce9b1da61d8475940058aca15a400f84bb000a159c1cc80090ad6001c0f385af07023b8c90b820304ae015200fc56b000a079c2b382470846486401640099ca600160f3856b0ad215942b385af0b6214cc2a88113007a0024388801f0906147c00384bb006201b40ef807f00ee00444248033019e00143a78e2b1e4a052418583d31b4d00ce73c8e9b1c2a0c140a781490e9e36246e180dd1fae310c22782d8800b12ec03f801103be01b406d800704be033c101874f0ea63c947eb87350eea01bc01983d30242098c7cc8419065e089c002825505d606aa037c01100de380432982d90552047c22781391b6501be1b882e900ab2af413885cd00de26945ba4033800e080c03f80111cde3adc1b88281157a09c42e684d6806300cc01883ab0a6616c42b385650ad2079c004801f0ad6001c04c803d0e2216bc2a881df019e1d3c7928fd70ff20c2c0588055089e12a437d869705b206741be40cf860a0c1c1018e388163077c01883ab0012007c01e87110ace159412f81e70ad615a42d785b10616015437d8d6508520aa402b86530b82386415182b280ab00c41d585650ad2002425d803d0e2216bc10d824d11da00d40458122806700c429985b10ace15942b481e70012007c2b58007013214dc7358e2b03be311c700874f0b1601547928fd70766424c22782a90d3e1fca018c5b10aca15a40f38009003e12ec0188e6f07a602c4008828b1ae601742d640318a6616c42b385650ad2079c0898009003e147c2b58007013212ec01e871104be16bc06781011d2a3adc0198ef90eaa1cec083814106a600c41a781c722b203c2018ceb70062360a09dc16505460d3a083c011029e360c01b922082031454090853b0842)))) (q (q (q (ReplayFast.packedGroup 6 0x14c31d82b50c7e0a3c08a82cf04e20154031803d028e2af40ab8ba30cca07cc2b690810145055e02a8053051e0ad408a8271059e18fc31d8c8f00c6051c55e803d0906171c03c86650bbe0a5441087c3089203f409d4147807a120c0be842514be1374240867f05d608c4143403d8b8e0184089846b08ce0f8c1f781f70776027407380970b8e01e436484d7050e0a54278814707fa10e43ac865f007904ee1038143024f0bfc6c34063946a045202ac053051e0a6a029cc8f00aa04541678b8d00c6036c09d81fd005e17b42b8805302ae03940ba836f013e001c059812704ba1dcc3a88f891fb23422093c0b3024e18ac12d417580fe00447c5832082af015408a8063027600bc21487cf013e1c7447a8a3500a1027e01782810bea1faa029c055022a0b3c5c68063027600bc2f68571013e07f415685c700c209c408980071b823ac474c8e4900a6055c03f80110292050c73b8d8703b6384c04e8fd901e61d3c2738f25083a3c6c76a41579c923a6400380db1a9a02340ba81db1cee3f640a483710ea61ca40c7413b80aa045403182ad059e2e342f985f1051615c404d85e307b102ce71f87611c71026e059807f00220c847c5809b000d018e02a8115059e2e3409d8bc50be215c40038063016607b404dce491a22080408b4063827617cc1458115065a01545e285c70852018c2fc82c902ce075404d81b90982042209dc055027610a404c821302ae350c7c582c11301055e3b08dbd1a8e05d452f829502ad084e6e08d4d1d3205d452f829512f2038472441f39dae0d2c75b413b80aa04541678b8d027615c410981ad0bda1b7c02b81e503c217040f68d871d323b5c73b844105062a5209dc11503e61b8c1a083450f3e3f1410281d5014e3b5c0b3813a83e7022c7fd821683db07cc3b08e3f03da34320f9cd091c7207b6071839683a33ae476c87611d4106a670587611c0d023674c8eb11c92384c9118d4c80c717cc14580a680ab015412b83bb0f3e16442cd880705160cb4031822b1db1018e14581d480ab045413885c7022601542f9828b011a018403181d90bc6119a0abcf8b15a9049e74e862b1c7102362e38c8f059607540f6838880ab081402a808d191e043e16581d504520e22031c063021d023602a8115059e09c42e38113191e027c01780610e3a07cc0738097006a01740ec808d0092009420c80110e0e0c6c84380fd00f2135c0d4832080ab081408a82cf04e2171c089828105163f0c0ab85f5191e018409381f30856076404681d10022015408882591f1637040a18d8684b30e4c1c58d8a83e7034408741578b8e0184145811504e2044c647805d03b202342e081f721de221c02a8ceb1362055a08ac2ed051e0a2c3cf82050be6323c12c88870022045402a8393068e07ca176cc8f069e0e0c17685651ea208143cf83c3061a05a41a6880685db323c1c1834f015d0966105816300ba0bb412c879e87070d3c647863f0566082c053808d100e0b5c1a6434f991e01fc1828010869b08ac16583ff07120a54755433186323bca187c96f04a62a0a182c4d7051a01e217fcd830ec235f2172cec71c8e352c3f78e10855f2fcc18142ad8c7e095c102428d852a0a1474b4279851e3d42105c20b07f5029e0538c0684571a1c0844211a1d20d8478941a99f16229c0634109821226120acc08d010a01ec1648255074504265348181157d02be1c481b905960d9c7c582951d4902460d48388811b0564042808d051a0b2416c827904d601fc08485f706ce0d3c754408d859202341808e6b1d2e1adc74c408d85920b6413c808504d60f040b183e900f601fc1b382cb012221c40199189011a02bc08a88bf0bed05660ac82c9010a0f040b183e9004201fc115821105960a3616483c307ea05a2108c3c107d225e476382cb031a033a0acc2c9010a0f040b183e9004201fc2d0884b02b208ac1658301042108b670182ad055e372a0d3c125034d02be05780b5011e0fa2105c15904163a6206cc0d91cd50846763901f1f1e3e2c2cd917915aa0acc76841ab85b207740d58210845701fc048808502d70a544bd40d99cee212c73a4091810a0fc4662807f02c602440f280d9052a05ac0929189011a08641a0838882d702140b1807f07e2331404881e503ce036414a8021016a0dd4116816b19f62cf40c682e1168503661f880d91a1204941ba40d99c72022c0708d428123021404882c907e23314115816301b20a346a182c181c238e2146c0851096352c0708e4684570b240b1808507e2331404880d91d8e353407080ce81b30fc4210808b02b20ce2048c08507e23314038807b02c60b2416c809101b1082e17e8eb081b3021403f807107e2058c164918907060dd418283f1231203647db812503f608aa048c3f1003a0fbc2158091032e022c43883830672212c1ba8e9d1d36189c16086451c720d04105415987f60c3c4258e94821304241da815882130b24084816307ba079403d807100fe0fdc012840d024a0d9c0d3415985b20b241e18477066209ac368815905fe10020acc2c905b20f0c0ac847883bb097c0b98f3a82d30b64102817f0b31058e164827f066209ac12f842d02d20b2413f816302b20b9484082c9203d05a60b4856d07660a34198825f04d60774781906283bb05a41d9833104be09ac0d6906282d30a3416481690662) (ReplayFast.packedGroup 6 0x3b601982b300fe059c19780ed003103d64798ed88033027c0b382c90f6a0aec1158e7f1d42394400c8371024503b604f803305660d74164807f02ce0cbc0b282bb009214647b480ed01e7049c03281f307121acc2208e9881db0b24159869d00920aec167816702be026407c8071205d00ce076807f02ce0cbc01982bb05920d6404f87b504560e2416582951d5900ce076835d00fe0d6415d82c90a323da47e38167065e00cc77540ed81da012430340ed8c1e0f4a075c35901320e12074c26b06c9029602b83e704be104c0d180a5079a407206cc3e7057a24bc1c240d5829e049a069d22106e50316243897a81670d0404181e503ce413c01e838081530eb454a86651539028e15e842481130aac076404d81121f94026803d0c8901363fe87e50c91000e31280830006013405181e702fe081473c8ee120422202051ccbd0012237c02e87e51dc609c408984188007000c026c083198a02a41234037815212ca001c083009a17dc059811300fe020c062862d049a09c446f8243006e020c0f08007040632e40678e9901b6076c0468c4701ca1d4c68883390e66000a01bc0a3006e034a067c05d08321f92062c8df00d2318402e87e5049a09c420c40b38c4a079c0bf808f0a3602cc3148e2b0d52393a059ce7b0d523b92026c62501060ca401780cf0592090c02681e703be05fc047820520420e1c189831102220b4427e85430c5203146bb404d8106033c13586cb11be013431680b318c21062026c8df0652033c164807704863a6472480d303c2076c18180071c260aa4623874f1e4a194c0268eb108423532069ce77014605248028dc0819f020c03f84b2818b0afc1c5824f022d030e4f58019130102e61fb83e704be119c05c40bb9e4e193205cc23507aa01041d385370a660684153409f87b63312044c05d048101a60598e4880a3279c0288aa6803f0af400f83691989007e13f80bb0112027c03480e5078e00f44388ad50172007c04780d480d302ec0348d4a8177036404440b9813e0344044c08900fe0d1c1214089841601a404f8e471a963b1c072842104fe0f1c765803d0c5621c456a4069817601a404485910ff50226069806980d202e4723822500fe090c0dd80bb01b63b1c17285810eba1dd43ec80c504aa0224364817d1f4102e606180b900fe090c0a88d7c8173030c05c82fd00fe090c0a8809f01a2360a05cc0c300fe090c0a880b8818701a406d803701b2082c067805d01d2030c0778025011203ac4258ed90b120312075c037041601740778025011201a406d8e990b020312074c07f048603a40a58db881d301fc06c82431096052c6e040d981b201fc12181e702aa100a06cc09f01a1034e04f820480d301a4069807f0486381c4258e1301b235ac01b81e71f6a38040a68d9a81b3054412140d380fe090c0ef80d30172076c06c814d006e03a44258fb51b8103a601b8fb51b71034e0a981db01b102e66be884b1b0d01a605c8e110b3e027c102806903b603640698dbf08ea3e3a069c07f0292090a068c591040902e6105809f1c22164c102409f813e01fc11b409f843e09fc12f828f0609026e135810c811f1634102405389ae0a241904051823e046c530401380260b3c21580e7011e00d401e80b700a210a402e82cf0856039c0478035004a01240a08053013606c4259846d04e6066a04dc2cf17b20154383846d027207d438e405388520504167804900a62f64383871d1e220442029c141035a0442009c053013e004c662809a802711cc029810b002605fc03f8011007a3b8407281e503ce0994151822704461aa46ca409b807a026a04fc05304e2044c04f81f90216018204fc2710226138403f804a8027034416782710226004c26e84e101e6137c21240138b8a014c06682cf04e200f40898037085e059400981f900ce026e085800880a700f4029406782fe3f3202ac4af0965014e072812503f6079446f807f002207847a28320807b044c2e3811504e20b3c01e805300aa04a4030805901ee0fbc01280f500ce0fbc2e38061083a1b24073802f013e083c10a80eb0e39019e01e805302520ab402a87d3022a095c0338059022609c416785c700c203dc1f7802501ea16fc0af842901ca034c00980e903e612cc23788c1087e02e43b382db013617cc5f982af075a0a041d4409b8226045413882cf007a015409485c700c2014c156825700ce03dc2df815f07de10a407280e90966016401280f508de10fc05c8571005e0a2c04d40f782be139c23480f7026d04a602a803d1bda045202ac053007a045402a828b0be6057c0fa904280ab00f408a815f00a9028e6c3814f1ced015603b80a680a700f408a82710906171c089828f0c7e0acc15a863b00c2014c02a806308d2029c214881907de01dc64780e501760044460801300f20a1c05185f70251028e00884d7052a13c41488c8f0b8e028c83181298cca07ca051c11917e6197c36a881b10421d143e18443097e04a40bc81af0e8629a2031c11500a612ca02ac115007a4294029c03d02be045201ec11500a60a3c31f82b3056a323c01e801102c60154403816702ca018c05181f300670b2c1c48033052a006471c40a382c6059c0b2806300d2076402481e90f360b540d680a3136200642228e508147025477440638ada19542fb8bef20c50156028803d991e)) (q (ReplayFast.packedGroup 6 0x37420a8306815f024c01b805b00e202bc05cc23f007902be01b809300da037c00f805b01ce044c1388077010e01fc3228411083a004407b84e723e204ea049c05b0c7e07940578093024a136c08b40938126016a057c1e5000d024e07291fa806f00dc662408780fe0b6405c4037803e01fc01b405d815207ca02dc27f0106016a005c01907da021c13f800b1b92050c0a48e8103ce024c02e85c11b19024e00c80390275021e00f805b80fe002c25982d906aa0044049807f003e12cc1e4826b0702439c20780a91dd500ee03c8665050d002e005803b05b20d54662403b808e007a005c00b015e214401d9221010e016c06181e7018a2ea405d40c5807621442b980d3044102ee0628de11b0a383c6a48ec51d8202ec72240c5818a355c6c68e1b1dd6001c72980bb81761fba062ceff1aba387c6f98d931cbe19342c58de8818700ec043805b015e0f740f440af82b600ec005885101a5029600182a481430b641628334813f26140bd8a6880a70c84117802f00a5026632882f0812307840eb806510b206a203dc37512e501c6023820a80df1ed419d830880d703fc4ea40618d0e040c0f581451f65015e0bd897a808f005c2594039975216b201acd4d1a861d846a3402d82ba0062015c08f0709009e12a801782be005a00cc0850032056416b807f002e0954005805d0f42000c3da803d0006006c0dc81d506320454777822b052e020200cc01b003205fc00c807f002e079c0ef800308fa1ed40e082d5063200b42048371045a2a8200cc01704aa01fc001801b198a02ba00bc07f00160aec1648019002e027c01d83d1091a3d641b98385014a015c6188bd680330b3c15d82c90006006c04c87fd02fe0364038902f0436006200bc07f00060aec00d8113001609c41648017040e07543da8cb91d323ac4048845706e60fdc1c2802b1db1005e15d82c900fe002c0ec805d0fca01ec3d980270576044c13882cf066e3df41ea852b203a035c00b402780fe000c15d801b021d005e1cf825f0006006c267871c801701fc1ac827f0576027c001838923720b2a001c00f0602006c00182ab0502412c83685f701520d0413d825f0be6042c76f4003802e07d400b80270576006c001815f0349000e01a8039001e0c0403f8003004e0aec0ac801b001617cc0858e790d5a3b4a01ac00f00fe000c01382bb02b2006c023800b008e009c0ac85190576006c0bf8017001e0c0401a810b0742057c22f8008808f07d400b4039802e003c03f8003004e0aec0ac801b03ea002c01c401782b2009c03f80950d3a005c15d801b028239447c580c2807317cc0858ee0802f056434e8095002e3b6401382bb02b214ec0758038802f0564013869d012a0aec00d8017040a16441b98039804e003c15d801b040a473c3cf8ee1021647540548ee8802f056434e80951db1003e135828b0439000e1b1801b00060a2c847912706b20c2a001c039004e0aec08980170006097c1b1815900360d64787804706ee003c0d183f703e23d6410c400f8b8e01841ea80a1041a003c0b7404784be14bc4d4800f034605bc1ea403985ee009c83281cb02be0b7200bc003004e0aec03580170325000e01382bb02b2006c01c851306fe3e7c140803d0bee1a74001816d07263ba201cc01b004e0564184839920f2057c08580b50be600e40658dc3059a03cc0bb841f0aee25ea01cc5f3016a042c689402782b201fc180801b07020a2c40380270072011c50b8341022e260412a89790be602d416980c5021a395c1228912808f00e400d807f004e26040ac83010702201c140828b0d3a02ac12a897900de25ac0628e5b01f23bdc3f58d2b1dc2464c2e6813f008e26da07cc62b0c523bcc2168ee080730c0403f80270a5e05641c0812300720954037403986c60c041bc831504720e6c297802702b201fc1c0880705020a2c00d81070cf214647ab8255032e00e407c412380fe009c180852f02b20e0412a81cb00df0a0434e806e822b3e2c198402784aa045401340cb8be6032c0e38d12822b056403f83010702201c1409193016a0d0450b869d031a04fc01687fd1c5d009e0ac807f06020e04403828b0036021401e8d2b004e0c64086c10b1a39009e0ac807f06020e044038281051603cc16683c50aee07ac013810281f302d406281a680df0a2c147835b00dd03d618e840a81e7260c1ba8ad681db10dc25940b98966007a024c1250091018e15e82328093071408b40358f3623c434c403389ea13c44e7401b810a006c019839502b209fc1598035003e1ed417c815d0d3a04b201ac03304fe0ad40ac81d904aa14fc299859709fe00f40cc401b865e056400d8035009200ec43d81d8809300cc12a4035806600d4024825f0b6e0e1431d83328093006c019806300760564024406387ba006e0ac8033006a006c10581e5006600d41058159003e1ed418c81a70c7e3b4200dc2bd05be006c3fe81d90a7e14cc2cb84ff0332018c3244049844215cc0248182806b00cc0ac8255003e00540458035039d012628c83bd1ac900ce076803305660d740b3832f02ca0b2403f82bb0172012428c8fc71ed203ac07940b981da00cc15982c900fe059c19787b5045639fc05c905507ba03d205cc2bb0592059c19787b5056608ac0898271199202e407581d0817301743f283d101723df419b85e50525) (ReplayFast.packedGroup 6 0xc0088285198a3a9a00dc0070036003400a8003013e004200dc0150502006c47b8009000e003400a800300220d6c00d869712fa125433f90ff0502260408b82b10be602d401284711a4a37ac2ca4025800e002400680b50be60ac40798d248037001c004801506b619fc87f8281001a000c008801b022e0ac42f98983000e003405a897921f63494410802b0e560b8c797897a8037072400ac00712ea014c15e800906de01540038009130200344bc836f002e0c344c1883b104e1cbc410874110361cdc27a802512d60d4400a89710f620b9c333854d03de045c1878c29031625cc130910d033e006408c82b7037600b400d4015800e0dbc4b58351001a25e400b830d130600941c4801512e6195c4be8085009100560048007130200344bc883b104e1cbc00a82e1106a13644b785e9022d0056004800706de005c4c0800d12f202d402e830d004a260c41d88270e5e01844b88015071225cc0de88350f6a25bc12481f1027a186c01e8fa480c300240038981001a25e41b7803f002e017418689831076209c39784f506a2464c05a854d03de0c3c1e5861a80bb0af4004836f00ab005c119403f800e25aa00ac007001a0dbc05a83452326005413482f3071200fc00c90010772046409788ab12fa0a7c0844053800e00341b78100804b001c465400d80a6001c006897507be0af40038105004a02944be805d03ea045c0038055139e101c4c940558012001c24a868713020cf423880611bd626ba012c009000e260412a82c502263e2c02a828b004a017e00482c505ea06746f58043800e000c463805e804b0af41628131026611b4237846503ba0094003828b000607d402188c701d6017a021c00905ea0d8419f82690656010c2ad81bf0dca0fa202fc007000626c42fb81111b2101560038009058a000c1d2800b08de04444638d93040a164c025400d801a01541ef805d800e261202ac00712e9013615e83e70006097c365828b11920134199805f1426109a026c0a10015003615e800700aa0034026839f017d0136004800700aa00344d18981131a4494417872b13660954241801706fa3e2c03a400d8dde000c028823d0226001c11e8255009a0034910404d857a002400383e704be109c1df8f7308c20edc2db8f19015a013202ac2bd0012001c377825f13020f9c12a805500a208f40898f8b00b6109c7b980d108d611b45f88cdd183a1a244c5405b857a001c1f3825f1192005c0cb832707aa119c21a8385036a1ffc05683e480ab001c12a8017017d014e003836f004e029a028c0070156007a027ccb908cd013612f81aa80970bd41084049914e070a01dc009071900160028278806f0b141c74035858a1ac2018c2c52071006e00d81208013001c004835d00620c2401a832f051e0ebc05282fb007645f42e38aad151a1b745524035800e006c0534031806e006c025803506ba17dc02480090036044455083eb00222ab455281b300622a3201ac049001200d455082fb065d012e1d79006809300dc00d90088077011c13f4037800e00244b98035800e006c1d780a68013001c004828f065e0d74207801b05f604442758009051e0cbc1ae840f05f602a473382bd000e0024147827b065e0bec12f835d081e02a47f680b5211e44dc0b0403181fe362a004c0310012061c15e803105c20d7400d801106d20c7c24189ef0d12279411889ec80130af4003803105c20d7400d8009002225a41b4831f090627bc344823112c90026003801b006a001c018835d001205f44c9400980620b841548079093e00241184031800e25d400d803713be05ec0188a5e806f001c00d8035863e0402018c35d02f62af43328031162900be00382ca8057001c03d4029867e082200fc01f014a000c028811f023a295a00fc00302721a746e3401380d62952004c029000f020c03f801f000e016c03682710226002404e817101da033c02583d50056098c0268013005e1b22015c05b0226002404e817100fe007c07683d5007a09c4003804b01ce033c03b80b7005e004c32280b300120274003801f00b6044c138817100fe03b41ea80cf0096039c03b80b7005e004c01e864500da11b40f2805501fa168404b8011090601e406384d68013016c089801f04e2001c0438173019a0fbc067842a800f007c0038009040a00ac12b80350652023c03f8243010e10a405180cd09ba079c0f280e5013a0124033814f00a603bc6c440358056007c0038009011e021c807801304f500ae003802b001300dc038823f006e016c03f8007048600d401e8053001100d601b807f048600d403b8fb501aa0194043810505f617dc02e4035806e01fc121813b040e0524032811105320bec01b81f300b601c403f8243007602e40c84007812600dc038823f00fe004401b800700b60a3c03c84d7052a3a52003c093006e01c402d806d015e00d40038008806b044c00f8271010e00f42028266800f02443b08037012602bc072803500d2189406d808d00ca0dc40278e1303ae2734003404f809e162c3de408d806e024c05780e500d207840ed800704060232048c037012602bc072803500b601a431280db1d3215fc0488007085218ec004820301760dc403281db1c0e03c436340bb806e024c03480af01ca00d402d86250122001c00482030ab20ad406d8d9904ba06a43b981db0ea2))) (q (q (ReplayFast.packedGroup 5 0x1dc00b8255005e3e2c0138079008600b41ce813d0c420dac08b8abd007a3afc03685cd0116348a01bc03f009a006c01b8051008a00ec0134045800600441ef89ee804f3e2c01f807700f2005c1868027157a00bc2e684f50089014601f804d006e006c052805700ee01e400b830d04aa2af401785cd09ea00147c5804580d24262002c03f00ee005c12a83b1000a01a42438ecd00aa3b2201bc045007e1bbc2ff823b0232014401b80a500ee005c03040519f160172026c9d900062a0a023c00d00e2000c03140418692045a005c00b0226097c023833700820144032404780b6019a005c11307ce097c14583330016011c02684690266014a023c047066500ee124803a801300240754065858a005c03282de8083005c1f383f70b6e0dcc7b98041076e06da003c00700dd01fe003809e8073001c01c40098012034203dc00706cd01e6003810880ef001c05f4075800e0024040400583fe0012038c00913d501b600480fa80d3001c1a94067800e0fca032c00707c9018e002800906d90186004806280bf00240ca405d826a001202bc0070f690156004888680a7001c14e40518012408a025d007000901260048fab0009011605e80048087038c002403f83020012019c00914c900b6128800480570384002402584a6001200dc24b000900560e6852e801b05ec002c007001a00540018011000a127c02b803e800b00240038015004a0a2c002800d0006004400d8979130200cc01585cd12f6199436a88210e56078c4b98deb0bee231c01681eb058a25f2016c007002a009414580031362111a015c007002a00941458982804b0af4003800d002a000c0088025072200ac6f5897305c600b424f82fb1d1100b6003897a804b0af400a8105002a00946f5802b800e00544d885f700060a82012c005058a005400d86ef00a1001615e8015020a001c4bd8009000e2604002897d1f16011c006801500060044191801b12f2438c14a89731bd6010c4638111018100160048007089e003400a897913023e2c016803d004a00ac002820508e6164c0b5801b1d423a5470386890e4900ae0048007001a00544bc89811da6173416989cf005608a2012c009000e00944c08f8b001a0054001801108da034402f8dc112d6046c4b9402d804a002c2378009000e26047c5801b002a00340018011005a08142c9804b12e60b8c34481e71d2500b6003801b002a3c0402186890649009615e8007001200540068003002226040128275068e13340b48f8b1de90096003897b000e0024006803d002a000c0088979130200941698f8b051a00ae00a800d08e601140214025800e00344bc8295002a) (ReplayFast.packedGroup 4 0x4135828b01610006005800f01320d84328801f067e00045fa82ef0b520a041bd40018016003c00f833f01320d843288141026e185c02c82c718860b0c00e8171000217545f1828b01e9007e810801e801f002c0a0835b004200641b0800f026e310c13782f505a2075c064841b0bed003e005835b004200642ab800f0bed0086010800d058a321c006814104fa00c2010c00b06c200842fb833f05de0de2010c0e90019007e2fb8f8106860a2c04d4019812a007a006c00b001a0d0c14580050282002c024903b189e3e2c529801b1cbd0036002800b001a005452a82fb23de26d46f58a5300fe295c00d85ff05c61a2402f401582820122006c005028200e452f827705d201ac33585f71af2079c6c88f8b0091002e0a0804a800b00340238037007e002c052805700ee005c12a802f000a3e2c18c801504d60e7418b8abf007a0d7c87681d31062197c3968387008200b41e74015805e2af42e68077002e0ae433a4005807e01dc00b8255005e0eac1358abd0b9a0012005c00b007608f40018010801700dc08980190006004412a800b00b6005200ccf8b007e01dc00b802104aa2a840178357004e142434486f5105e20c4419872b0e5a1d2400c83cf07f2171c03a8041070e197c03d86b8803300fc03b802b10ae046400c4027807e)) (q (ReplayFast.packedGroup 3 0x2e000800300e2029400382c51f16004412f837307ce0024089804e800f0004001823680030004006800700fa05047da91f100690006002800d000e0b14039800b000205040078015067e00a42a782fb05461bac18d826d1eee06b40f281d700460dec0c1802d00363f2411c8af6800f001452f800d00e601f40db800b00020cec0038013003229540c48a6680330cfc014854f05f61bac18d801905020222009c00b00020504621801d02220cfc009906d00310076005814105f60442009c26902562fd2007c0050016297c24f8001067605040c280131b1d0006007801d001a0004368865119420f5a00ec00b001a) (q (ReplayFast.packedGroup 1 0x2144ea4009800200144ea801704aa2972003c32d0006018400b804a8007000400280a5000e0b1400180710226002c7c5801100b600244f9801b1c91) (ReplayFast.packedGroup 0 0xa000c52c8001000a00cc0038a67001200944818ca51f16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29258 : (runProg 6 (evenMask 217) (s29258,get4 s29258 0) p29258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h64 h68 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R Z4933 u79 79),Z1107,Z1107⟩,⟨Z1956,Z6192,Z1956,Z1956⟩,⟨Z2802,(R (R Z7580 u40 40) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u68 Z185 68),Z4088,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1322,(R (R Z5101 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨(R u60 Z3000 60),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z480 u14 14),Z4362,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u84 Z1456 84),(R Z5220 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2385 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,(R Z7842 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4764 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5633 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z7254,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),Z4987,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2022 103),Z6280,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),Z7624,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z276,(R (R Z4139 u14 14) u78 78),Z276,Z276⟩,⟨Z1356,(R (R Z5127 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u60 Z2259 60),(R (R Z6570 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3050 u124 124),(R (R Z7746 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z529,Z4506,Z529,Z529⟩,⟨(R u93 Z1492 93),(R Z5298 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),Z7020,(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R Z3315 u124 124)⟩,⟨⟨Z900,Z4811,Z900,Z900⟩,⟨(R Z1759 u106 106),Z5707,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2628,(R Z7332 u88 88),Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,Z5020,Z1203,Z1203⟩,⟨Z2156,Z6408,Z2156,Z2156⟩,⟨(R Z2887 u104 104),(R Z7653 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z317,(R (R Z4170 u14 14) u78 78),Z317,Z317⟩,⟨Z1395,(R (R Z5148 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R (R Z6614 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7786 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z565,(R Z4671 u106 106),Z565,Z565⟩,⟨(R u93 Z1528 93),Z5455,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z7126,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3427⟩,⟨⟨(R Z957 u20 20),Z4854,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R Z7371 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2217,Z2217⟩,⟨(R u60 Z2949 60),(R Z7683 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4202 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u60 Z1420 60),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),(R Z6671 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,(R (R Z7810 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z601,Z4740,Z601,Z601⟩,⟨(R u93 Z1580 93),Z5538,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z7170,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z4911 u14 14) u78 78),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1865 u104 104),Z6108,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2774,(R Z7538 u64 64),Z2774,Z2774⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,Z4955,Z1117,Z1117⟩,⟨Z1969,Z6212,Z1969,Z1969⟩,⟨(R u103 Z2816 103),Z7590,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z194,Z4116,Z194,Z194⟩,⟨Z1330,(R (R Z5110 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2246,Z6536,Z2246,Z2246⟩,⟨(R u60 Z3006 60),(R Z7717 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z488,Z4370,Z488,Z488⟩,⟨(R u29 Z1470 29),(R (R Z5240 u79 79) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R (R Z6993 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,(R Z7852 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u16 Z795 16),(R Z4771 u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7267 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,Z4993,Z1158,Z1158⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6354 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2844,(R Z7633 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z286,(R (R Z4147 u14 14) u78 78),Z286,Z286⟩,⟨Z1360,(R (R Z5133 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2275,Z6578,Z2275,Z2275⟩,⟨(R u60 Z3056 60),Z7751,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z541,Z4575,Z541,Z541⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7060 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3325⟩,⟨⟨(R Z906 u20 20),Z4822,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1763 u106 106),(R Z5769 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2651 u20 20),(R Z7336 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,⟨Z1210,(R Z5036 u106 106),Z1210,Z1210⟩,⟨Z2160,(R (R Z6418 u40 40) u104 104),Z2160,Z2160⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7661 u40 40) u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4175 u14 14) u78 78),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1404,(R (R Z5153 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u45 Z2312 45),(R (R Z6622 u40 40) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7798 u40 40) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z571 16),Z4714,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1535 93),Z5476,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R Z7144 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨Z962,Z4871,Z962,Z962⟩,⟨Z1832,Z6050,Z1832,Z1832⟩,⟨Z2737,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2737,Z2737⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5072 u14 14) u78 78) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2222,(R Z6472 u88 88),Z2222,Z2222⟩,⟨(R u60 Z2961 60),(R (R Z7687 u64 64) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z406,(R Z4240 u79 79),Z406,Z406⟩,⟨(R u60 Z1429 60),(R (R Z5181 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨Z3207,(R (R Z7815 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z614 u80 80),Z4749,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1592 93),Z5549,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4916 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1905 109),Z6132,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R (R Z7542 u40 40) u104 104),Z2779,Z2779⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z4966,Z1139,Z1139⟩,⟨(R Z1973 u104 104),(R Z6248 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2822,(R (R Z7605 u40 40) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4124 u14 14) u78 78) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5117 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u60 Z2250 60),Z6544,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3038,Z7730,Z3038,Z3038⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4418,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u93 Z1484 93),(R Z5259 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7010 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4775 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5671,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z7280,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1170,Z5002,Z1170,Z1170⟩,⟨(R u45 Z2084 45),(R (R Z6370 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2862 u64 64),(R Z7638 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4152 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1370,(R (R Z5138 u14 14) u78 78),Z1370,Z1370⟩,⟨(R (R Z2291 u106 106) u124 124),Z6596,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3066 60),(R (R Z7770 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z554,Z4608,Z554,Z554⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R Z7106 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3341⟩,⟨⟨(R u84 Z922 84),Z4836,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R Z5798 u106 106),Z1789,Z1789⟩,⟨(R u84 Z2670 84),Z7344,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1217,(R (R (R Z5058 u14 14) u78 78) u79 79),Z1217,Z1217⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4184 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1408,(R (R Z5159 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z578 16),Z4719,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1556 29),(R Z5492 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R (R Z7148 u40 40) u104 104),Z2522,Z2522⟩,Z3489⟩,⟨⟨Z979,Z4894,Z979,Z979⟩,⟨(R u68 Z1848 68),Z6066,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2750,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2750,Z2750⟩,Z3735⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4056 u79 79),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u93 Z1293 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R Z6484 u88 88),Z2229,Z2229⟩,⟨Z2990,Z7698,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4316,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1441 84),(R (R Z5186 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2334 45),(R (R Z6951 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),Z7820,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4755 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u16 Z1623 16),Z5587,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),(R Z7231 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3545⟩,⟨⟨(R u93 Z1070 93),(R Z4922 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨Z2783,Z7547,Z2783,Z2783⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),Z4977,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2015 103),(R (R Z6264 u40 40) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),(R (R Z7609 u40 40) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z263,(R (R Z4134 u14 14) u78 78),Z263,Z263⟩,⟨Z1349,(R (R Z5122 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u60 Z2254 60),Z6560,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3046 u124 124),(R (R Z7742 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u93 Z1488 93),(R Z5281 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2448 16),(R (R Z7014 u40 40) u104 104),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3310⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R (R Z7312 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3974,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1196 u88 88),Z5011,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z6384,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1382,(R (R Z5143 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R (R Z6606 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7774 u40 40) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4651 u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1505 29),Z5439,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3413⟩,⟨⟨Z927,Z4848,Z927,Z927⟩,⟨Z1799,(R Z5848 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2682 49),(R (R Z7354 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4016,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1224 u20 20),(R (R (R Z5062 u14 14) u78 78) u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2210,(R Z6452 u88 88),Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z7670 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4188 u14 14) u78 78),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1412,(R (R Z5164 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R (R Z7806 u40 40) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z593 68),Z4736,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1566 29),Z5521,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z7155,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨(R u84 Z1019 84),(R (R Z4907 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1858,Z6082,Z1858,Z1858⟩,⟨Z2764,Z7517,Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4070,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1309,(R (R Z5096 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2237,(R (R Z6502 u40 40) u104 104),Z2237,Z2237⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7707 u40 40) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4336,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1447 84),(R Z5209 u79 79),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2358 109),(R Z6971 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7830,Z3237,Z3237⟩⟩,⟨⟨Z750,(R (R Z4759 u14 14) u78 78),Z750,Z750⟩,⟨(R (R Z1653 u80 80) u88 88),Z5606,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z7245,Z2575,Z2575⟩,Z3563⟩,⟨⟨(R u93 Z1083 93),(R Z4928 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1947 u40 40),Z6178,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2787,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2787,Z2787⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z4935 u79 79),Z1108,Z1108⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨Z2809,Z7581,Z2809,Z2809⟩⟩,⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4095 u106 106),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1323,(R (R Z5104 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨(R u60 Z3003 60),Z7712,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z481 u14 14),Z4364,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1462 u124 124),(R Z5230 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z6984 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,(R Z7847 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4766 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5636 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7257 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z4989,Z1148,Z1148⟩,⟨(R u103 Z2023 103),Z6288,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2835,(R Z7629 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z277,(R (R Z4142 u14 14) u78 78),Z277,Z277⟩,⟨Z1357,(R (R Z5128 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u60 Z2261 60),(R (R Z6572 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3051,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z531,Z4510,Z531,Z531⟩,⟨(R u93 Z1493 93),(R Z5302 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7022,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3316 u124 124)⟩,⟨⟨Z901,Z4815,Z901,Z901⟩,⟨(R Z1760 u106 106),(R Z5718 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2633 60),(R Z7333 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1204,(R Z5022 u106 106),Z1204,Z1204⟩,⟨Z2157,Z6410,Z2157,Z2157⟩,⟨(R Z2888 u88 88),(R Z7658 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4171 u14 14) u78 78),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1396,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R (R Z6616 u40 40) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7788,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z566 16),Z4679,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1530 93),(R Z5457 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3437⟩,⟨⟨(R Z958 u20 20),Z4855,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1820,Z6040,Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R (R Z7372 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1260 29),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2218,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2218,Z2218⟩,⟨(R u60 Z2950 60),(R (R Z7684 u64 64) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4219 u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1423 60),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),Z6674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3199,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z605 68),Z4741,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1581 93),Z5541,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R Z7176 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩,⟨⟨(R u84 Z1030 84),(R (R Z4912 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1871,(R Z6122 u88 88),Z1871,Z1871⟩,⟨Z2775,(R (R Z7539 u40 40) u104 104),Z2775,Z2775⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,Z4957,Z1119,Z1119⟩,⟨Z1970,Z6224,Z1970,Z1970⟩,⟨(R u103 Z2819 103),(R (R Z7597 u40 40) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,(R (R Z5111 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2247,(R (R Z6538 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u60 Z3009 60),Z7720,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z499,Z4374,Z499,Z499⟩,⟨(R u29 Z1473 29),(R Z5242 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),(R Z7000 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3294⟩,⟨⟨(R u16 Z796 16),(R Z4772 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7269 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z4996,Z1161,Z1161⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6356 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2847,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z289,(R (R Z4148 u14 14) u78 78),Z289,Z289⟩,⟨Z1363,(R (R Z5134 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2277,Z6580,Z2277,Z2277⟩,⟨(R u60 Z3060 60),Z7752,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z542,Z4587,Z542,Z542⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7087 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3333⟩,⟨⟨(R Z907 u20 20),Z4826,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨(R u84 Z2661 84),(R Z7340 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1211,(R Z5037 u106 106),Z1211,Z1211⟩,⟨Z2161,(R (R Z6420 u40 40) u104 104),Z2161,Z2161⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7662 u40 40) u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z329,(R (R Z4176 u14 14) u78 78),Z329,Z329⟩,⟨Z1405,(R (R Z5155 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u109 Z2313 109),(R (R Z6624 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7799 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z572 16),Z4715,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3469⟩,⟨⟨(R u84 Z967 84),Z4872,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1839 u40 40),(R Z6054 u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2746,Z7381,Z2746,Z2746⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4050 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u93 Z1286 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R Z6474 u88 88),Z2223,Z2223⟩,⟨(R u60 Z2962 60),(R (R Z7689 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4248 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1432 60),(R (R Z5182 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),(R (R Z6893 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5550,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩,⟨⟨Z1042,(R (R Z4917 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R (R Z6138 u40 40) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R (R Z7543 u40 40) u104 104),Z2780,Z2780⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z4967,Z1140,Z1140⟩,⟨(R Z1974 u104 104),Z6252,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z7606 u40 40) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4130 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R (R Z5118 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2251,Z6546,Z2251,Z2251⟩,⟨Z3041,(R Z7732 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z509 u106 106),Z4422,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1485 93),(R Z5266 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R Z7011 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4782 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7282 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1172,(R Z5005 u106 106),Z1172,Z1172⟩,⟨(R u45 Z2089 45),(R (R Z6372 u40 40) u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7639 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4154 u14 14) u78 78),Z296,Z296⟩,⟨Z1374,(R (R Z5139 u14 14) u78 78),Z1374,Z1374⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6599 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3067 60),(R (R Z7771 u40 40) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z558,Z4615,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5432,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3375⟩,⟨⟨(R u84 Z923 84),Z4838,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1791 u39 39),Z5813,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u84 Z2673 84),(R (R Z7345 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1221,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1221,Z1221⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4185 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1409,(R (R Z5160 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6648,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R (R Z7803 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z581,Z4731,Z581,Z581⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),(R (R Z7149 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨Z988,Z4899,Z988,Z988⟩,⟨Z1852,(R (R Z6070 u40 40) u104 104),Z1852,Z1852⟩,⟨Z2754,(R Z7505 u88 88),Z2754,Z2754⟩,Z3737⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4062,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u93 Z1299 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2232,(R Z6488 u88 88),Z2232,Z2232⟩,⟨(R (R Z2993 u106 106) u124 124),Z7703,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1442,(R (R Z5188 u14 14) u78 78),Z1442,Z1442⟩,⟨(R u45 Z2335 45),Z6952,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3233 u64 64),Z7821,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4756 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z5593,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7240 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨(R u93 Z1076 93),(R Z4923 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z6148,Z1943,Z1943⟩,⟨Z2784,(R Z7556 u64 64),Z2784,Z2784⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),Z4979,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),Z6266,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2830 103),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z266,(R (R Z4135 u14 14) u78 78),Z266,Z266⟩,⟨Z1353,(R (R Z5123 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u60 Z2256 60),Z6564,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3047 u124 124),(R (R Z7743 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z518,Z4462,Z518,Z518⟩,⟨(R u93 Z1489 93),(R Z5283 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z7015 u40 40) u64 64) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨(R u113 Z2615 113),(R (R Z7324 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3976,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1197 u88 88),(R Z5014 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u106 106),Z6390,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2868,(R Z7645 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z300,(R (R (R Z4163 u14 14) u78 78) u106 106),Z300,Z300⟩,⟨Z1383,(R (R Z5144 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R (R Z6608 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7775 u40 40) u64 64) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z562,(R Z4659 u106 106),Z562,Z562⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩,⟨⟨Z936,Z4849,Z936,Z936⟩,⟨(R u103 Z1808 103),Z5856,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2705,Z7356,Z2705,Z2705⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4022 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1226 u20 20),(R (R (R Z5063 u14 14) u78 78) u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2211,(R Z6454 u88 88),Z2211,Z2211⟩,⟨(R u113 Z2939 113),(R Z7671 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z353,(R Z4196 u79 79),Z353,Z353⟩,⟨Z1413,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6664,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7807 u40 40) u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z594,Z4737,Z594,Z594⟩,⟨(R u29 Z1567 29),Z5522,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z7156,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R Z4908 u14 14) u78 78),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u68 Z1859 68),Z6084,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2769,Z7519,Z2769,Z2769⟩,Z3758⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4074,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1311,(R (R Z5097 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2238,(R (R Z6504 u40 40) u104 104),Z2238,Z2238⟩,⟨(R Z2997 u106 106),(R (R Z7708 u40 40) u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨(R u84 Z1450 84),(R Z5213 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2363 109),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,(R Z7831 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z4761 u14 14) u78 78) u106 106),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1654 u88 88),(R Z5610 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z7246,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3564⟩,⟨⟨Z1091,(R (R Z4930 u79 79) u106 106),Z1091,Z1091⟩,⟨(R Z1948 u40 40),Z6180,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2791,(R Z7575 u88 88),Z2791,Z2791⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R Z4936 u79 79),Z1111,Z1111⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨(R Z2810 u39 39),Z7586,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),Z4108,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1327,(R (R Z5105 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2244,Z6528,Z2244,Z2244⟩,⟨(R u60 Z3004 60),Z7715,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z483,Z4366,Z483,Z483⟩,⟨(R u29 Z1468 29),(R Z5234 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z6985,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,Z7849,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4767 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5637 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7264 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z4991,Z1154,Z1154⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6291 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2840,Z7630,Z2840,Z2840⟩⟩,⟨⟨Z283,(R (R Z4143 u14 14) u78 78),Z283,Z283⟩,⟨Z1358,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1358,Z1358⟩,⟨(R u60 Z2262 60),Z6574,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3054 60),Z7748,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z534,(R Z4527 u106 106),Z534,Z534⟩,⟨(R u93 Z1494 93),(R Z5306 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),(R Z7030 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3318⟩,⟨⟨(R Z904 u20 20),Z4816,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1761,(R Z5734 u106 106),Z1761,Z1761⟩,⟨(R u60 Z2639 60),(R Z7334 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z5023,Z1205,Z1205⟩,⟨Z2158,Z6412,Z2158,Z2158⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7659 u64 64) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4172 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1401,(R (R Z5151 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u45 Z2306 45),(R (R Z6618 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7795 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z568,Z4687,Z568,Z568⟩,⟨(R u93 Z1531 93),Z5460,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z7131,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨(R Z959 u20 20),Z4857,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨Z2731,(R (R Z7374 u40 40) u104 104),Z2731,Z2731⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2219,(R Z6468 u88 88),Z2219,Z2219⟩,⟨(R u60 Z2958 60),(R Z7685 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4220 u79 79),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1425,(R (R Z5178 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R (R Z7812 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z606 68),(R Z4744 u106 106),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1583 93),Z5545,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),(R (R Z7207 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3527⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u45 Z1879 45),Z6128,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2776,(R (R Z7540 u40 40) u104 104),Z2776,Z2776⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z4961,Z1128,Z1128⟩,⟨(R Z1971 u104 104),Z6238,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2820,Z7598,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,(R (R Z5115 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u60 Z2248 60),(R (R Z6540 u40 40) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3018,Z7721,Z3018,Z3018⟩⟩,⟨⟨(R Z506 u78 78),Z4406,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1477 29),(R Z5245 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7001 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3298⟩,⟨⟨(R u16 Z797 16),(R Z4773 u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5666,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u104 104),Z6360,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2853,(R Z7636 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z292,(R (R Z4150 u14 14) u78 78),Z292,Z292⟩,⟨Z1368,(R (R Z5136 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2286,Z6588,Z2286,Z2286⟩,⟨(R u60 Z3061 60),(R Z7768 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z547,(R Z4595 u106 106),Z547,Z547⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R Z7095 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩,⟨⟨(R u84 Z920 84),Z4827,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1786 u39 39),Z5785,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u84 Z2664 84),(R Z7341 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1215,(R Z5040 u106 106),Z1215,Z1215⟩,⟨Z2162,Z6424,Z2162,Z2162⟩,⟨Z2893,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4182 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1406,(R (R Z5156 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7800 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z575,Z4716,Z575,Z575⟩,⟨(R u29 Z1554 29),Z5480,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R (R Z7146 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3471⟩,⟨⟨(R u84 Z968 84),Z4874,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z6056 u88 88),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2748,(R (R Z7493 u40 40) u104 104),Z2748,Z2748⟩,Z3722⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z4051 u14 14) u78 78),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u93 Z1287 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R Z6476 u88 88),Z2224,Z2224⟩,⟨Z2965,Z7691,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),(R Z4252 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1434 u20 20),(R (R Z5183 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2331 45),(R (R Z6924 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4753 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1604 u79 79),Z5555,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2553 113),(R Z7227 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3538⟩,⟨⟨(R u29 Z1044 29),(R (R Z4919 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6140 u40 40) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2781,(R (R Z7544 u40 40) u104 104),Z2781,Z2781⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,Z4968,Z1141,Z1141⟩,⟨Z1975,Z6260,Z1975,Z1975⟩,⟨(R u103 Z2827 103),(R (R Z7607 u40 40) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z244,(R (R Z4131 u14 14) u78 78),Z244,Z244⟩,⟨Z1344,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1344,Z1344⟩,⟨(R u60 Z2252 60),Z6548,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3042,(R (R Z7733 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4442 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1486 93),(R Z5267 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7012 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3305⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4783 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5689 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z7284,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1193,Z5008,Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z6378,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7640 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4155 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1380,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1380,Z1380⟩,⟨(R Z2293 u124 124),(R (R Z6602 u40 40) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3068 60),(R (R Z7772 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4616,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z7115 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨(R u84 Z924 84),Z4839,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1796 103),Z5816,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2675 u124 124),Z7346,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1222 u20 20),(R (R (R Z5060 u14 14) u78 78) u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R Z7667 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4186 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1410,(R (R Z5161 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R Z6651 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R (R Z7804 u40 40) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4733 u14 14) u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1564 29),Z5505,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z7150 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u68 Z1853 68),(R (R Z6072 u40 40) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2757,(R Z7509 u88 88),Z2757,Z2757⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4065,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1304,(R (R Z5093 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2235,Z6496,Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R (R Z7705 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1444 84),(R (R Z5189 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2337 45),Z6956,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z7822 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4757 u14 14) u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1639,Z5599,Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z7243,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨(R u93 Z1077 93),(R Z4925 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u40 40),Z6160,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2785,Z7558,Z2785,Z2785⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),Z4980,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),Z6270,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2831,Z7616,Z2831,Z2831⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4136 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1354,(R (R Z5125 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2257,(R Z6567 u64 64),Z2257,Z2257⟩,⟨(R Z3048 u124 124),(R (R Z7744 u40 40) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨(R u93 Z1490 93),(R (R Z5293 u79 79) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,Z7017,Z2467,Z2467⟩,(R Z3312 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5701,Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z7325,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3978 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5016,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,Z6392,Z2150,Z2150⟩,⟨Z2871,(R Z7650 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z308,(R (R (R Z4164 u14 14) u78 78) u106 106),Z308,Z308⟩,⟨Z1384,(R (R Z5146 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u45 Z2299 45),(R (R Z6610 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7776,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4666 u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1509 29),(R Z5447 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z7121,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3422⟩,⟨⟨Z953,Z4850,Z953,Z953⟩,⟨(R u103 Z1809 103),Z5859,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R (R Z7362 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4028,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1227 u20 20),(R (R (R Z5064 u14 14) u78 78) u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2212,(R Z6456 u88 88),Z2212,Z2212⟩,⟨Z2942,(R Z7676 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z355 16),(R Z4198 u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1416,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6666,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R (R Z7808 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z599 68),Z4738,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1568 29),Z5526,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R Z7162 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩,⟨⟨(R u84 Z1024 84),(R (R Z4909 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u68 Z1860 68),Z6086,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2770,(R (R Z7523 u40 40) u104 104),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4082,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1316,(R (R Z5098 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2239,Z6508,Z2239,Z2239⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7709 u40 40) u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨Z1451,(R Z5217 u79 79),Z1451,Z1451⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6975 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3245,Z7840,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4762 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),Z5621,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z7249 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3566⟩,⟨⟨Z1095,(R Z4931 u79 79),Z1095,Z1095⟩,⟨Z1949,Z6184,Z1949,Z1949⟩,⟨Z2794,(R Z7576 u88 88),Z2794,Z2794⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨Z1967,(R (R Z6202 u40 40) u104 104),Z1967,Z1967⟩,⟨(R Z2812 u39 39),(R (R Z7589 u40 40) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u68 Z189 68),Z4114,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1329,(R (R Z5109 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u60 Z2245 60),Z6534,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3005 60),Z7716,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z485 u14 14),Z4368,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1469 29),(R Z5236 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),Z6987,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,(R Z7851 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z794 16),(R Z4770 u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7266 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3581⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1155,Z4992,Z1155,Z1155⟩,⟨(R (R u103 Z2025 103) u104 104),Z6352,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2841,(R Z7631 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z285,(R (R Z4146 u14 14) u78 78),Z285,Z285⟩,⟨Z1359,(R (R Z5132 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2273,Z6576,Z2273,Z2273⟩,⟨(R u60 Z3055 60),Z7749,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z536,(R Z4563 u106 106),Z536,Z536⟩,⟨(R u93 Z1495 93),(R Z5308 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7056 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3319⟩,⟨⟨(R Z905 u20 20),Z4820,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1762 u106 106),(R Z5736 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2645 60),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1209,Z5027,Z1209,Z1209⟩,⟨Z2159,Z6416,Z2159,Z2159⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7660 u40 40) u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4174 u14 14) u78 78),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1402,(R (R Z5152 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u45 Z2310 45),(R (R Z6620 u40 40) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7797 u40 40) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z569,Z4691,Z569,Z569⟩,⟨(R u93 Z1533 93),(R Z5474 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨(R Z960 u20 20),Z4858,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,Z6048,Z1826,Z1826⟩,⟨Z2734,(R (R Z7375 u40 40) u104 104),Z2734,Z2734⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1278,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1278,Z1278⟩,⟨Z2220,(R Z6470 u88 88),Z2220,Z2220⟩,⟨(R u60 Z2959 60),(R (R Z7686 u64 64) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4227 u79 79) u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),(R (R Z5179 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),Z6696,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,(R (R Z7813 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z611 68),Z4747,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1590 93),Z5547,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z7210,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z4915 u14 14) u78 78),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6130,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2778,(R (R Z7541 u40 40) u104 104),Z2778,Z2778⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z4964,Z1131,Z1131⟩,⟨(R Z1972 u104 104),(R Z6246 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2821 103),(R Z7604 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R (R Z5116 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2249,Z6542,Z2249,Z2249⟩,⟨Z3037,Z7724,Z3037,Z3037⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4414,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1483 29),(R Z5253 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),(R (R Z7009 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3299⟩,⟨⟨(R u16 Z802 16),(R Z4774 u79 79),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5668,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7275,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1169,Z4998,Z1169,Z1169⟩,⟨(R u103 Z2029 103),Z6368,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7637 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4151 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1369,(R (R Z5137 u14 14) u78 78),Z1369,Z1369⟩,⟨(R (R Z2289 u106 106) u124 124),Z6592,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3062 60),(R (R Z7769 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z548,(R Z4596 u106 106),Z548,Z548⟩,⟨(R u93 Z1499 93),Z5427,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3339⟩,⟨⟨(R u84 Z921 84),(R Z4831 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1788 u39 39),Z5788,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u84 Z2667 84),(R (R Z7342 u64 64) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,Z5042,Z1216,Z1216⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨Z2916,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2916,Z2916⟩⟩,⟨⟨Z332,(R (R Z4183 u14 14) u78 78),Z332,Z332⟩,⟨Z1407,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6630,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7801 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4718,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1555 29),(R Z5490 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R Z7147 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u84 Z969 84),(R Z4887 u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1844 u4 4) u40 40),Z6062,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨Z2749,(R Z7501 u88 88),Z2749,Z2749⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4052 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u93 Z1292 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z6482 u88 88),Z2225,Z2225⟩,⟨Z2979,(R (R Z7697 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,(R (R Z5185 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z6948,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z7818,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4754 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,(R Z5568 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩,⟨⟨(R u29 Z1057 29),(R (R Z4920 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6144,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2782,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2782,Z2782⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),Z4969,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z6262 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2828,(R (R Z7608 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z247,(R (R Z4132 u14 14) u78 78),Z247,Z247⟩,⟨Z1348,(R (R Z5121 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2253,Z6552,Z2253,Z2253⟩,⟨Z3044,(R (R Z7741 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4450,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1487 93),(R Z5280 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z7013 u40 40) u104 104),Z2435,Z2435⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4799,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,(R Z5691 u106 106),Z1725,Z1725⟩,⟨(R u113 Z2613 113),(R Z7291 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3973,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1195 u88 88),Z5010,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),Z6382,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7641 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4156 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1381,(R (R Z5142 u14 14) u78 78),Z1381,Z1381⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6604 u40 40) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u60 Z3072 60),(R (R Z7773 u40 40) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4620,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1504 29),Z5438,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z7116 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨Z926,Z4847,Z926,Z926⟩,⟨(R u103 Z1798 103),(R Z5845 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2681,Z7351,Z2681,Z2681⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4014,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1223 u20 20),(R (R (R Z5061 u14 14) u78 78) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2209,Z6444,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z7668 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4187 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1411,(R (R Z5163 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R (R Z7805 u40 40) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4734 u79 79),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u29 Z1565 29),Z5508,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R Z4906 u14 14) u78 78),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u68 Z1854 68),Z6078,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2759,(R (R Z7514 u40 40) u104 104),Z2759,Z2759⟩,Z3739⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4066,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1307,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1307,Z1307⟩,⟨Z2236,Z6500,Z2236,Z2236⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7706 u40 40) u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,(R Z5208 u79 79),Z1445,Z1445⟩,⟨(R u109 Z2357 109),(R (R Z6963 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z7828,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4758 u14 14) u78 78),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1645,(R Z5601 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z7244,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩,⟨⟨(R u93 Z1082 93),(R Z4927 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1946 u40 40),Z6164,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2786,(R Z7565 u64 64),Z2786,Z2786⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z4981,Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z6272,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),(R Z7622 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4138 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1355,(R (R Z5126 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u60 Z2258 60),(R Z6568 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3049 u124 124),(R (R Z7745 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z522,Z4494,Z522,Z522⟩,⟨(R u93 Z1491 93),(R (R Z5296 u79 79) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,Z7019,Z2473,Z2473⟩,(R Z3313 u124 124)⟩,⟨⟨Z883,Z4809,Z883,Z883⟩,⟨Z1750,Z5704,Z1750,Z1750⟩,⟨(R u113 Z2617 113),Z7330,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5019,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R Z6404 u88 88),Z2151,Z2151⟩,⟨Z2877,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z314,(R (R Z4167 u14 14) u78 78),Z314,Z314⟩,⟨Z1385,(R (R Z5147 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u45 Z2302 45),(R (R Z6612 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7784,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4667 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z7125,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3424⟩,⟨⟨Z954,(R Z4852 u106 106),Z954,Z954⟩,⟨Z1815,Z5871,Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),Z1254,Z1254⟩,⟨Z2214,(R Z6460 u88 88),Z2214,Z2214⟩,⟨Z2946,(R (R Z7677 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z356,(R Z4200 u79 79),Z356,Z356⟩,⟨(R u60 Z1417 60),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,(R (R Z7809 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z600 68),Z4739,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u29 Z1569 29),Z5531,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3503⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z4910 u14 14) u78 78),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u68 Z1864 68),Z6092,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2773,(R (R Z7531 u40 40) u104 104),Z2773,Z2773⟩,Z3760⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4083,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1321,(R (R Z5100 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2240,Z6512,Z2240,Z2240⟩,⟨Z2999,(R (R Z7710 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z475,Z4356,Z475,Z475⟩,⟨(R u84 Z1453 84),(R Z5218 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2383 45),(R Z6979 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3246,(R Z7841 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4763 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5623,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7250,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩,⟨⟨Z1101,(R Z4932 u79 79),Z1101,Z1101⟩,⟨(R Z1950 u40 40),(R Z6186 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2796,(R (R Z7577 u64 64) u88 88),Z2796,Z2796⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29258 ok29258)
