import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s14505 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1062958375522631750) (lf 548875) (lf 548875)) (lf 101717107974313) (lf 135805928259766) (lf 6715389547731715719196)) (node (lf 7527046286980775231620) (lf 1613893) (lf 3359055) (lf 810742499382820908)) (node (lf 53330676293661) (lf 6510223433) (lf 85767678877724) (lf 954868682575216704)) (node (lf 11068532865973856059404) (lf 16443547813) (lf 8456503363) (lf 8707691946493453205524))) (node (node (node (lf 4630814725) (lf 140753864360052) (lf 4630814725) (lf 4630814725)) (lf 516157) (lf 1711431637323710524) (lf 7379517370382741323804)) (node (lf 46732801155093) (lf 40136939708425) (lf 3440993) (lf 954857684774584364)) (node (lf 8412526040113757855906) (lf 134154714382484) (lf 94568939520044) (lf 13288128539)) (node (lf 12953460909) (lf 1908841) (lf 756688306724732952) (lf 936856480001851424))) (node (node (node (lf 13355786375) (lf 130855037943876) (lf 13355786375) (lf 13355786375)) (lf 4094074925) (lf 3391773) (lf 918820092333621276)) (node (lf 117110136283269) (lf 1044949476249747592) (lf 3375485) (lf 900818889976905780)) (node (lf 57727112241161) (lf 6241820701) (lf 954863182198366262) (lf 107761266884616)) (node (lf 64325255864341) (lf 130307833233580) (lf 810731502253277208) (lf 11812503588))) (node (node (node (lf 11409653899) (lf 1153049061915164752) (lf 11409653899) (lf 11409653899)) (lf 11806208975238779568160) (lf 3424567) (lf 864783493874843688)) (node (lf 12416393365) (lf 1062963875027648652) (lf 900827138058944536) (lf 918834385984782390)) (node (lf 128105521160329) (lf 1892515) (lf 109964249792584) (lf 140749300662284)) (node (lf 65424767508519) (lf 7852679221) (lf 900803496814116888) (lf 1044931881714122790)))) (node (node (node (node (lf 1138823) (lf 1071971072335528016) (lf 1138823) (lf 1138823)) (lf 12416639145) (lf 17248985321) (lf 7822194192156302082076)) (node (lf 14027202701) (lf 7822338331541218279556) (lf 3359063) (lf 819749696624312364)) (node (lf 1351843) (lf 1744981) (lf 85770363232284) (lf 918844281589432392)) (node (lf 6936768500368374268044) (lf 7986798663) (lf 6715317487938654404632) (lf 1153051256911921172))) (node (node (node (lf 13221568645) (lf 17181376568) (lf 13221568645) (lf 13221568645)) (lf 516123) (lf 1720444884563640382) (lf 819740900531290140)) (node (lf 117108257235091) (lf 57729796874309) (lf 3539297) (lf 94566456492076)) (node (lf 1368103) (lf 188024407908434) (lf 864790088797028387) (lf 792723703497785352)) (node (lf 1581233) (lf 15638012073) (lf 7084324427007554584600) (lf 140750776483872))) (node (node (node (lf 9740061028098481635332) (lf 1153049061109858372) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 499757) (lf 3178789) (lf 954848891365916700)) (node (lf 7822230220957683957892) (lf 44535388872717) (lf 3473789) (lf 954862085505450036)) (node (lf 57728185999369) (lf 193520556802128) (lf 900825483422728227) (lf 127552476479496)) (node (lf 134702322573477) (lf 130307430383788) (lf 7527091320773662916632) (lf 8707691955289546227748))) (node (node (node (lf 9887797121270128132100) (lf 17181802604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1441187619047669792) (lf 3408193) (lf 900812292907139112)) (node (lf 18143888187405) (lf 7449747527) (lf 107212585041944) (lf 100064014549046)) (node (lf 8560118009301034123400) (lf 1990851) (lf 112155958018115) (lf 1044925280483049486)) (node (lf 1107986675685277862) (lf 16443662549) (lf 918817895323631640) (lf 17181229094)))) (node (node (node (node (lf 1597587) (lf 15973351534) (lf 1597587) (lf 1597587)) (lf 12953526453) (lf 140753999134904) (lf 6715425576528734748700)) (node (lf 114361021595784) (lf 5839069255) (lf 3359067) (lf 7822284272944942678060)) (node (lf 1351717) (lf 12544308438262509879364) (lf 107213658783784) (lf 954875276960628812)) (node (lf 8707709974640019669132) (lf 15638257863) (lf 702645110525100056) (lf 11140382752))) (node (node (node (lf 11074183301) (lf 1153052358839484472) (lf 11074183301) (lf 11074183301)) (lf 1548459) (lf 3449251) (lf 7822284264148849655836)) (node (lf 99516339658901) (lf 110514274869385) (lf 3457393) (lf 819754096684089396)) (node (lf 15503646887) (lf 680011) (lf 918841538447507508) (lf 8707610875103090622472)) (node (lf 3691421747) (lf 1941613) (lf 774702704563159064) (lf 16509747232))) (node (node (node (lf 11342520453) (lf 134153707094086) (lf 11342520453) (lf 11342520453)) (lf 12953559197) (lf 3162407) (lf 774711501327269928)) (node (lf 1499283) (lf 100344827885064449117683724) (lf 3383707) (lf 7527136373262611120182)) (node (lf 128104447402149) (lf 106994141370981130044981282) (lf 954870336271843392) (lf 1153049057083326472)) (node (lf 134702859460773) (lf 16040935654) (lf 7527136356769936703512) (lf 114360215797796))) (node (node (node (lf 10537246853) (lf 1153055660998295662) (lf 10537246853) (lf 10537246853)) (lf 140750441906352) (lf 3547567) (lf 92367433154600)) (node (lf 103914386137229) (lf 7449665551) (lf 878296495806578716) (lf 900825485033406528)) (node (lf 1417387) (lf 7852564517) (lf 112158642372675) (lf 9932374036)) (node (lf 31339772813337) (lf 16443416757) (lf 83571340132376) (lf 936849889374634040)))) (node (node (node (node (lf 4630585349) (lf 140753059053672) (lf 4630585349) (lf 4630585349)) (lf 12953526441) (lf 208914994790492) (lf 810733700605444124)) (node (lf 1220629) (lf 126457193447558) (lf 3539291) (lf 900814489917128748)) (node (lf 99517413531813) (lf 16376307908) (lf 900827139401121836) (lf 116556689047636)) (node (lf 15973351594) (lf 16040911015) (lf 7084306412609045069848) (lf 129754184122400))) (node (node (node (lf 4764852231) (lf 114362363281476) (lf 4764852231) (lf 4764852231)) (lf 4362575925) (lf 3211529) (lf 7822320292945868685340)) (node (lf 117110136316053) (lf 128106595131529) (lf 3252619) (lf 864790090273521716)) (node (lf 22542605918217) (lf 794717) (lf 107214464335924) (lf 11812274184)) (node (lf 16308953267) (lf 892973) (lf 7084360455804573614104) (lf 792724804888477732))) (node (node (node (lf 13490266249) (lf 127557308317776) (lf 13490266249) (lf 13490266249)) (lf 4362592311) (lf 3457325) (lf 819747496929968168)) (node (lf 18143619751945) (lf 130306155323589) (lf 3539327) (lf 864791192469504054)) (node (lf 128104447402121) (lf 1876163) (lf 107215269396544) (lf 1062926485121400844)) (node (lf 9002857885867424759956) (lf 202317522337872) (lf 864774699795087384) (lf 1153049058962374692))) (node (node (lf 13758603405) (lf 614467) (lf 3391821) (lf 7527082324569524437036)) (node (lf 12617752716) (lf 663629) (lf 878307490923020316) (lf 918839883542921280)) (node (lf 24741897609229) (lf 15638241445) (lf 116561319559252) (lf 891809493175287828)) (node (lf 35737953542169) (lf 69826975162455) (lf 7822176177757792567324) (lf 1044942877501489220))))) (node (node (node (node (node (lf 1106053) (lf 1071965574777389126) (lf 1106053) (lf 1106053)) (lf 12416639157) (lf 16577896681) (lf 7084324429206577840156)) (node (lf 148435076464646) (lf 97926681079912863791333380) (lf 3375445) (lf 7084369473998944649260)) (node (lf 53330676293657) (lf 14027432137) (lf 85768349704220) (lf 105559559422016)) (node (lf 11068532865973856010252) (lf 15369543845) (lf 13087260768) (lf 114359142055956))) (node (node (node (lf 9463472261) (lf 107764488110136) (lf 9463472261) (lf 9463472261)) (lf 499755) (lf 210015244697710) (lf 7527091322972686172188)) (node (lf 46732801187861) (lf 57729796874311) (lf 3473761) (lf 954857687458938924)) (node (lf 8412490009117514285188) (lf 65426781003847) (lf 94564442988588) (lf 13959299099)) (node (lf 1450157) (lf 7047028777) (lf 756688308737998872) (lf 13153894432))) (node (node (node (lf 1368199) (lf 134153572876356) (lf 1368199) (lf 1368199)) (lf 4094074909) (lf 3473693) (lf 918820094346887196)) (node (lf 6641530511650192507012) (lf 630859) (lf 3391869) (lf 7822338320538517733428)) (node (lf 31338833158153) (lf 761933) (lf 100062001127478) (lf 1153029265873731592)) (node (lf 93089501971846011145191444) (lf 1067481769849749676) (lf 810731504266543128) (lf 1044931881579905060))) (node (node (node (lf 1155085) (lf 1153051260938453072) (lf 1155085) (lf 1155085)) (lf 1441187619047702584) (lf 3359035) (lf 864783495888109608)) (node (lf 101165338624136) (lf 129756332400780) (lf 918841536568459288) (lf 918834387998048310)) (node (lf 6789194545579406164104) (lf 1990891) (lf 109964250038344) (lf 17181016076)) (node (lf 11437512784544570728498) (lf 7852564533) (lf 7822338305145354944536) (lf 1153022670817132582)))) (node (node (node (node (lf 1597575) (lf 1107999869354557520) (lf 1597575) (lf 1597575)) (lf 12416639129) (lf 17248985273) (lf 774704903586414620)) (node (lf 14027202697) (lf 8412634141899923931268) (lf 3408215) (lf 819749698637578284)) (node (lf 1368227) (lf 46734814781461) (lf 107212853723164) (lf 954873078608461896)) (node (lf 8707709976289488486564) (lf 7986798631) (lf 7084252369413516525592) (lf 96768029392928))) (node (node (node (lf 10000375941) (lf 1153049060304551992) (lf 10000375941) (lf 10000375941)) (lf 417835) (lf 2105536) (lf 819740902544556060)) (node (lf 99516339626131) (lf 57729259970569) (lf 3162467) (lf 7084369478396991160372)) (node (lf 88859811120682653817520134) (lf 761939) (lf 878307492533633076) (lf 8707601867903835865096)) (node (lf 12953460909) (lf 1049465172316979368) (lf 7379472332187444281368) (lf 1071971067906097184))) (node (node (node (lf 10268778631) (lf 114362497499206) (lf 10268778631) (lf 10268778631)) (lf 499741) (lf 3195173) (lf 85768350122012)) (node (lf 1253523) (lf 59928551661581) (lf 3506557) (lf 98964502921268)) (node (lf 10920940896786378440740) (lf 193520556802080) (lf 900825483422752832) (lf 130851011411976)) (node (lf 134702322573461) (lf 1957999) (lf 819738700836945944) (lf 1153022670682914852))) (node (node (node (lf 10537246859) (lf 17181818990) (lf 10537246859) (lf 10537246859)) (lf 1441187618913452064) (lf 3473729) (lf 918826689403387944)) (node (lf 85837127663781805736280084) (lf 5436399631) (lf 83571339976728) (lf 100064014630966)) (node (lf 1400875) (lf 8929278100447367282850) (lf 112161125564492) (lf 1071946878649925646)) (node (lf 1515577) (lf 16443662517) (lf 954846689658306584) (lf 8707908129171172032550)))) (node (node (node (node (lf 7158066364012550996100) (lf 16376004724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12416622761) (lf 135256306679992) (lf 7084360458003596869660)) (node (lf 13960085644) (lf 126457260597442) (lf 3391835) (lf 864785692227010604)) (node (lf 29140078370853) (lf 12544200348022960848916) (lf 810742495423397932) (lf 954875279644983372)) (node (lf 8707709976289488437388) (lf 15638257831) (lf 702645111196188696) (lf 101166881374240))) (node (node (node (lf 13221666949) (lf 1153055657374416952) (lf 13221666949) (lf 13221666949)) (lf 1466539) (lf 3482023) (lf 864776896133988380)) (node (lf 117108525703317) (lf 128106595147913) (lf 3482023) (lf 7379562419573154644020)) (node (lf 8486322021408760414342) (lf 1558296054108602394) (lf 98961818411060) (lf 1153012773199069192)) (node (lf 12282405043) (lf 893035) (lf 774702705234247704) (lf 2097184))) (node (node (node (lf 13490004101) (lf 135253218738246) (lf 13490004101) (lf 13490004101)) (lf 12685058221) (lf 3211559) (lf 810740298346299432)) (node (lf 1499271) (lf 100344827939109294114947084) (lf 3408255) (lf 7822284278442500816950)) (node (lf 128104984289447) (lf 1892581) (lf 105558888177728) (lf 1153051256106614792)) (node (lf 134702859460757) (lf 7449944145) (lf 7822284261949826400280) (lf 130852890460196))) (node (node (lf 11610988677) (lf 140750441873584) (lf 3178821) (lf 92367433236520)) (node (lf 103364630315148) (lf 1504262754050588742) (lf 878300893853155356) (lf 900825487046672448)) (node (lf 1400971) (lf 6778560549) (lf 112163273293900) (lf 1062930883167911956)) (node (lf 35737953558569) (lf 1103514964915290292) (lf 83571340214296) (lf 12349472824)))) (node (node (node (node (lf 1409392645) (lf 1071986465498316908) (lf 1409392645) (lf 1409392645)) (lf 12953526425) (lf 208914994790460) (lf 810733701276532764)) (node (lf 15944596496389) (lf 1646665) (lf 3318163) (lf 918828887755554860)) (node (lf 99517145063557) (lf 14295793812) (lf 918841537910636588) (lf 9127026696)) (node (lf 15973351590) (lf 16577781959) (lf 7379454317788934766616) (lf 134152230699040))) (node (node (node (lf 4765048839) (lf 1153035866970128452) (lf 4765048839) (lf 4765048839)) (lf 4362575917) (lf 3178765) (lf 900805693824106524)) (node (lf 99516339626117) (lf 1044949476249747652) (lf 3449251) (lf 864790090944610356)) (node (lf 57727112241189) (lf 6510321693) (lf 878307492667850806) (lf 1044931879700856840)) (node (lf 1482805) (lf 7315497005) (lf 7527082313574408159256) (lf 8707610890496253411364))) (node (node (node (lf 110512261243017) (lf 129756331606096) (lf 110512261243017) (lf 110512261243017)) (lf 8523358271) (lf 3391797) (lf 819747497601056808)) (node (lf 31338296188949) (lf 114912724033677) (lf 878287699444989976) (lf 900819987475267638)) (node (lf 128104984289445) (lf 1925351) (lf 105561572532288) (lf 828759097855115276)) (node (lf 9002839869819446395028) (lf 202317388120144) (lf 7527172385566955733016) (lf 1153051257985663012))) (node (node (lf 13758734477) (lf 680003) (lf 3440973) (lf 7822230229749414133804)) (node (lf 103364630315148) (lf 663625) (lf 900827138327379996) (lf 918839885556187200)) (node (lf 59926403915789) (lf 15906676933) (lf 116556688949315) (lf 936845489449074708)) (node (lf 31339638497305) (lf 69826975031351) (lf 756690505747988508) (lf 936857585956028486))))) (node (node (node (node (node (lf 1204357) (lf 140750777352262) (lf 1204357) (lf 1204357)) (lf 106115288719529) (lf 17249001705) (lf 7379472334386467536924)) (node (lf 11879424137) (lf 117111747322053) (lf 3391829) (lf 7527091331768779194412)) (node (lf 303139) (lf 14027423944) (lf 85768349966364) (lf 105561572687936)) (node (lf 130303739125925) (lf 7047274535) (lf 6346382606463792283672) (lf 17181081620))) (node (node (node (lf 10000343173) (lf 1153029269094957112) (lf 10000343173) (lf 10000343173)) (lf 516147) (lf 210015244697662) (lf 7822239228152575868956)) (node (lf 86321931657363) (lf 44535120453641) (lf 3490145) (lf 94564443144236)) (node (lf 8412526037914533249156) (lf 1540295949585891398) (lf 107213927219244) (lf 15570108443)) (node (lf 12953460905) (lf 15638241481) (lf 6641602569237720039448) (lf 936857579513495584))) (node (node (node (lf 1630343) (lf 135253084520516) (lf 1630343) (lf 1630343)) (lf 499765) (lf 3490077) (lf 954848888681562140)) (node (lf 7822122132367603810436) (lf 1679437) (lf 3416479) (lf 918833286473154612)) (node (lf 57728185999397) (lf 6241755165) (lf 107214598307894) (lf 108860778528776)) (node (lf 93091568025198314593337364) (lf 130307833036972) (lf 7084369463003828371480) (lf 1062946280089419812))) (node (node (node (lf 42334217805837) (lf 1153052360450097232) (lf 42334217805837) (lf 42334217805837)) (lf 11806208975238779568160) (lf 3522875) (lf 7822320299542938452008)) (node (lf 237595) (lf 129756131000460) (lf 83568655622168) (lf 954863182332723254)) (node (lf 8560118009301034123428) (lf 1925315) (lf 954875276826345539) (lf 114354578259982)) (node (lf 11437512784544503578662) (lf 7852433461) (lf 918817892639277080) (lf 107763280150566)))) (node (node (node (node (lf 1204363) (lf 140751448440912) (lf 1204363) (lf 1204363)) (lf 106115288703145) (lf 16443580601) (lf 774704904257503260)) (node (lf 11812307080) (lf 8412670170696942895236) (lf 3424599) (lf 7379562415175108132908)) (node (lf 1400995) (lf 64327135158293) (lf 900827139132686376) (lf 109957605933128)) (node (lf 8707655931444491223180) (lf 16040927463) (lf 7379400274593406222360) (lf 11006148640))) (node (node (node (lf 11074117765) (lf 9003074058645175894072) (lf 11074117765) (lf 11074117765)) (lf 11584834534455200006170) (lf 3187075) (lf 7379562406379015110684)) (node (lf 117108525670547) (lf 114912455614661) (lf 3375473) (lf 7822239241346715402292)) (node (lf 12282306727) (lf 761931) (lf 900827139937992756) (lf 1153011673687425032)) (node (lf 12953460905) (lf 16040960235) (lf 7527046284777389129752) (lf 15570108448))) (node (node (node (lf 13490004103) (lf 1153035867104346182) (lf 13490004103) (lf 13490004103)) (lf 12953559221) (lf 3227941) (lf 85770363387932)) (node (lf 1253511) (lf 100344827939109294114947140) (lf 3539325) (lf 98964503003188)) (node (lf 101716168335525) (lf 1585320401323032608) (lf 900827140743299136) (lf 17180983304)) (node (lf 103916265447589) (lf 8523735143) (lf 819738701508034584) (lf 107763145932836))) (node (node (node (lf 11610988683) (lf 17181868148) (lf 11610988683) (lf 11610988683)) (lf 106115490054320) (lf 3506497) (lf 918826691416653864)) (node (lf 85837127663781805736280076) (lf 7449747471) (lf 107212585287704) (lf 7527172407557188288576)) (node (lf 3020251147) (lf 1876069) (lf 112156629106755) (lf 17181310990)) (node (lf 35737953558581) (lf 16443547861) (lf 954846692342661144) (lf 1153049059096592422)))) (node (node (node (node (lf 872488965) (lf 16510222454) (lf 872488965) (lf 872488965)) (lf 12416622745) (lf 140753999036600) (lf 7527082315773431414812)) (node (lf 13960085640) (lf 109964519030918) (lf 3440987) (lf 864785692898099244)) (node (lf 88255274414891845003001860) (lf 12544308438262509879316) (lf 878300894926897196) (lf 112156629188684)) (node (lf 16040468647) (lf 16577847527) (lf 702645113209454616) (lf 108863462883360))) (node (node (node (lf 13221798021) (lf 108864805060676) (lf 13221798021) (lf 13221798021)) (lf 12617924778) (lf 3514795) (lf 864776896805077020)) (node (lf 99516071190661) (lf 128107132035269) (lf 3178869) (lf 7527136372163099492404)) (node (lf 1384489) (lf 6510321749) (lf 98962489499700) (lf 882802293115224072)) (node (lf 12148170899) (lf 893029) (lf 774702707247513624) (lf 140753326932000))) (node (node (node (lf 11342651529) (lf 17181491270) (lf 11342651529) (lf 11342651529)) (lf 12685058205) (lf 3457321) (lf 810740300359565352)) (node (lf 100065759871110) (lf 100344827939107644646129676) (lf 3441023) (lf 864791189785149494)) (node (lf 101716168335497) (lf 1925349) (lf 107215269314624) (lf 792714907673067532)) (node (lf 6936804533563976614036) (lf 202317522370664) (lf 864774697110732824) (lf 17181212708))) (node (node (lf 13758472325) (lf 565315) (lf 3293509) (lf 6715425585324827770924)) (node (lf 10537304204) (lf 1712209) (lf 819740898585133084) (lf 7822338327135587500096)) (node (lf 1925291) (lf 15906709733) (lf 116554004594755) (lf 792723704303091732)) (node (lf 35737953558553) (lf 2023543) (lf 7084306414808068325404) (lf 891820490170613828)))) (node (node (node (node (lf 2483134469) (lf 140753327489132) (lf 2483134469) (lf 2483134469)) (lf 12416524441) (lf 208914994659388) (lf 810733703289798684)) (node (lf 29139004497941) (lf 44535120453701) (lf 3375457) (lf 918828888426643500)) (node (lf 125906229502117) (lf 16376307860) (lf 954857684640227372) (lf 262171)) (node (lf 15973302438) (lf 16577781927) (lf 7527028270378879615000) (lf 12348489760))) (node (node (node (lf 1122439) (lf 127556503011396) (lf 1122439) (lf 1122439)) (lf 4362575901) (lf 3244301) (lf 7822338307344378200092)) (node (lf 117108525670533) (lf 936859236700815496) (lf 3187075) (lf 864790092957876276)) (node (lf 31338833174537) (lf 6241820749) (lf 900827140072210486) (lf 140749300629512)) (node (lf 31339638464533) (lf 7315497005) (lf 7822230218754297856024) (lf 1153012775078117412))) (node (node (node (lf 7379454317793297612932) (lf 130855843250256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8523341879) (lf 3424565) (lf 7527136365566029725736)) (node (lf 31338296188937) (lf 129756332400836) (lf 878296495538143256) (lf 7822338321638029361206)) (node (lf 128104447385737) (lf 1990887) (lf 107215269642304) (lf 891809492638416908)) (node (lf 9002857885867424645268) (lf 16443662515) (lf 7822320290746845429784) (lf 1153052357497307172))) (node (node (lf 112710479093893) (lf 1614019) (lf 3457357) (lf 810742496698466348)) (node (lf 35736342732825) (lf 794705) (lf 918841536836894748) (lf 954868679890862144)) (node (lf 11068532865973856059428) (lf 15906676901) (lf 6443155523) (lf 1062946279015677972)) (node (lf 35737953443865) (lf 16577880247) (lf 756690507761254428) (lf 13288996934))))) (node (node (node (node (node (lf 1597573) (lf 1062963873080770640) (lf 1597573) (lf 1597573)) (lf 12953526455) (lf 16577798329) (lf 7527046286976412385308)) (node (lf 14026907785) (lf 117111747289221) (lf 3424597) (lf 7822239236948668891180)) (node (lf 319523) (lf 5839167571) (lf 107212853477404) (lf 105561572769856)) (node (lf 130304812884133) (lf 7449927719) (lf 6641530511643681980440) (lf 9003074038853966594068))) (node (node (node (lf 11074084997) (lf 108863999754296) (lf 11074084997) (lf 11074084997)) (lf 516139) (lf 210015244632126) (lf 819740899860201500)) (node (lf 99516071190675) (lf 57729259986953) (lf 3514795) (lf 94566456410156)) (node (lf 8412526040113556504708) (lf 188022327492678) (lf 107213927465004) (lf 9127067656)) (node (lf 1450153) (lf 15638241449) (lf 6715389545532692463640) (lf 13288128544))) (node (node (node (lf 13356032135) (lf 17181474884) (lf 13356032135) (lf 13356032135)) (lf 4094009373) (lf 3522845) (lf 954848889352650780)) (node (lf 7822230218758660702340) (lf 59928820162629) (lf 3441021) (lf 954862082821095476)) (node (lf 57727112224777) (lf 761885) (lf 107214598553654) (lf 1153030365385375752)) (node (lf 101716973740197) (lf 1067481769849749676) (lf 7379517368183718068248) (lf 140749300858916))) (node (node (node (lf 9887797112474035109892) (lf 17181769832) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1441187619047702560) (lf 3375425) (lf 900812290893873192)) (node (lf 1286173) (lf 5436432455) (lf 83569326710808) (lf 954863185017077814)) (node (lf 8560081976655523119240) (lf 1925283) (lf 954875284275494988) (lf 11006148622)) (node (lf 12416639143) (lf 13724904574675183108148) (lf 918817893310365720) (lf 108862791794726)))) (node (node (node (node (lf 1597579) (lf 15570698344) (lf 1597579) (lf 1597579)) (lf 106115288703129) (lf 17248886969) (lf 774704906270769180)) (node (lf 13959790728) (lf 8412670172895966150788) (lf 3490135) (lf 7527136367765052981292)) (node (lf 1466531) (lf 64327135043605) (lf 954870334661230632) (lf 109959619280968)) (node (lf 8707709976289488486540) (lf 16577798375) (lf 7526974227183351070744) (lf 1098968476816801824))) (node (node (node (lf 13221601413) (lf 1153051259327840312) (lf 13221601413) (lf 13221601413)) (lf 1548467) (lf 3416479) (lf 7527136358968959959068)) (node (lf 86321931657349) (lf 128106595147973) (lf 3408241) (lf 819754094670823476)) (node (lf 11342766215) (lf 761883) (lf 918833285130903604) (lf 792724803009429512)) (node (lf 1466419) (lf 15906726059) (lf 7822194189957278826520) (lf 16375513120))) (node (node (node (lf 10268778629) (lf 127556637229126) (lf 10268778629) (lf 10268778629)) (lf 12953559213) (lf 3309861) (lf 85770363469852)) (node (lf 1499289) (lf 100344237589254090412032012) (lf 3359103) (lf 7379562420672666271798)) (node (lf 92919941079177) (lf 193520556703776) (lf 918841539252813888) (lf 8707908112678497615880)) (node (lf 101716973625493) (lf 1040495) (lf 7379562404179991855128) (lf 108862657576996))) (node (node (node (lf 13758472331) (lf 1153051262549065832) (lf 13758472331) (lf 13758472331)) (lf 140750441906360) (lf 3522881) (lf 92365419888680)) (node (lf 85837127663780156267462668) (lf 7449698375) (lf 878294296783290396) (lf 7822320312737077985344)) (node (lf 7181017131) (lf 7047258149) (lf 112163273048140) (lf 2097166)) (node (lf 31339772813353) (lf 16443547829) (lf 83569326866456) (lf 1153051258119880742)))) (node (node (node (node (lf 2483101701) (lf 2097328) (lf 2483101701) (lf 2483101701)) (lf 106115288604825) (lf 140753864818872) (lf 7822230220953321111580)) (node (lf 1220755) (lf 1035937878814244998) (lf 3490139) (lf 864785694911365164)) (node (lf 88255274414894044026257412) (lf 134704470204565) (lf 878307491996762156) (lf 112158642536524)) (node (lf 11812552870) (lf 16040911047) (lf 6715371531134182948888) (lf 114361021104160))) (node (node (node (lf 2617319431) (lf 1153030369411907652) (lf 2617319431) (lf 2617319431)) (lf 1548349) (lf 3547567) (lf 864776898818342940)) (node (lf 117108257235077) (lf 114912455598217) (lf 3228021) (lf 7822284277342989189172)) (node (lf 31338833174565) (lf 6510321741) (lf 107214464090164) (lf 891809492369981448)) (node (lf 16308936883) (lf 893005) (lf 6715425574329711493144) (lf 140753461166112))) (node (node (node (lf 13490135177) (lf 1153049061244076102) (lf 13490135177) (lf 13490135177)) (lf 12684992669) (lf 3391789) (lf 7379517376979811090472)) (node (lf 1253401) (lf 100344827939109294114897932) (lf 3506559) (lf 864791190456238134)) (node (lf 128105521160359) (lf 1990885) (lf 105559559266368) (lf 96766418747404)) (node (lf 9002857885867424759972) (lf 202317522370640) (lf 864774697781821464) (lf 8707908128071660404772))) (node (node (lf 11611119757) (lf 581699) (lf 3375437) (lf 7084360466799689891884)) (node (lf 12617752724) (lf 6510223437) (lf 878301993364799516) (lf 918839882871832640)) (node (lf 1417261) (lf 15638241477) (lf 116554675683395) (lf 828759098391986196)) (node (lf 35737953542185) (lf 69826975260759) (lf 7379454319987958022172) (lf 13154779204)))) (node (node (node (node (lf 2483200005) (lf 140753461706862) (lf 2483200005) (lf 2483200005)) (lf 7084382990303170461848) (lf 208914457788476) (lf 7084369465202851627036)) (node (lf 46731190542357) (lf 57729259987013) (lf 3408225) (lf 918828890439909420)) (node (lf 6641602578041397330052) (lf 134154714382484) (lf 94563771899948) (lf 13153894427)) (node (lf 11879686313) (lf 15503777959) (lf 756688306053644312) (lf 140749836845088))) (node (node (node (lf 11208302727) (lf 129755526299716) (lf 11208302727) (lf 11208302727)) (lf 532541) (lf 3211535) (lf 918820091662532636)) (node (lf 117110136348821) (lf 1044945627757707400) (lf 3219847) (lf 900818887963639860)) (node (lf 57728185999399) (lf 761941) (lf 918841538581725238) (lf 1153022668803866632)) (node (lf 64325255864357) (lf 130307833233612) (lf 810731501582188568) (lf 891809494249029668))) (node (node (node (lf 1006739467) (lf 17181573200) (lf 1006739467) (lf 1006739467)) (lf 1581121) (lf 3522869) (lf 7822284270745919422504)) (node (lf 10268876937) (lf 114362968211596) (lf 878307490654584856) (lf 918834385313693750)) (node (lf 128104984289417) (lf 1892547) (lf 954873085252239432) (lf 1107982274752593932)) (node (lf 1499191) (lf 2007157) (lf 900803494800850968) (lf 11812519974))) (node (node (lf 112711552966797) (lf 1630403) (lf 3490125) (lf 810742497369554988)) (node (lf 53328528777241) (lf 6510223437) (lf 954870333855924252) (lf 954868680561950784)) (node (lf 11068532857727317475340) (lf 16443547845) (lf 13087260758) (lf 1107982275289464852)) (node (lf 106115288719541) (lf 16577781943) (lf 6641602571436743295004) (lf 1044943977013116998))))))
set_option maxRecDepth 524288 in
private def p14505 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x251e059831a928b0eec491494387760be4491494189aa109243bc877084924fe03c80f484df069c0cc420f849a083c13749219242131a49ec1a904d924ee05880f2899f0edc17f84ce9203026448049398686107a46ec06505a510a646e842882430df409049379126130449ac87f12670974484493180f211d2497c33707760bfc169492d8772248a495c34311a124a624a892785fa0d22169c2c305a5249617c83da9247096c4894921890e0c5248fc26308ce21fc484491d84b6109248dc2f706910ca612283e5083901ce246832880db01cc036491983ee098a036c06d0025245e13189159116107a489c3cf099d24461db82c3083e243e47782cc921b2374212490b87ca071612281c508391f8609c87e092130f3c2134907843609b2441c37d024910664418418920b092c1a383b1083d240e12781a104e124061ef81d891ff086c13948fd899612541a444cf899e109a25ec395097923ee103826c88cb0fec0d884649163027407541c59162071223fc47f09ad23e61c984d691ef121c188446588ca10a247ac1a904e123ce1fd842491e3090419e8065014603ba231c8ad08c5110e23e8442891b123426b48ef88fe132a476c07701f107fe0ff887a91cf00c408f4383825a065a14ac379024103c60228294819300ac07880c9021e1262146c383051903c601580f0859f122c192428d806a0a3215ac377056a0b3a149c03305250b3e01782ce86e7073c0924105837e04121b8c373050504161b881048fa700fc02e476b80f60b823b4c37902451d9e1c1812489a30e0c09144c5804e047a253c25501ed12961a58145093d0c5e0ba836a85db0c5c14742eb87e20c62159c76705d6129417682b30f9d0bb63b382ed094d12f61b18400897708c407c42ed80821f44176876907a612e43b542ed80821f441768299072e1f4a25cc39705310bae17587d0896700a41bb828a8957094407b44a58ece1294253c7d105d61f3a149c317052512960208294893301ac009449786760d2a167c27d0971045617b82ce81d703940754105820a0452076c0e501d903be07280ee88e307b425e444788e2111a1c9c4a70725125625384a488ff129c23f447d896611f222ac4b308a9117625d845c828b13140a24479898a11e2248c4d109210cce24c833289271254199449189220cca1c9c49706650516249833282130424473401f828a007a0a8c39302a1049e0848126824b0424092412182120482091c10902450a2613e8288851f09f4147411f8212047a1cdc24b09550a2e13e828a83bb0e6c0ee41578086055a25cc2db0515121611981e88397032c0094193839608d20c6c18d0462064a1c8c4c5090904ae44d8260808f011c25c4107820e04aa14bc39104fe010414b4463871a0eaa116c4d108c608b246dc0df00b90a3613e828c917f0944079438b820e0e2a099c10b02651146083803707170e2c46d40e181c222fa078c0f10191055e1c98156889f09fc158844e873f011c1cf429384fa114200fc105003d077613f829283b7077411781da91d708fc1248676805b0424016811e91d307ec0f781f70b890f2604b80c2878b0f241aa83c488b312cc22c48e78706049a472c3b91109238e04b80c691c302b407b446589b208b4238846491bf078c46ec4d508c312ec23048db83c204aa46cc10b07320daa46bc171032d235618884c3898e121e25d8486889f00a41464117820a113c08b442f898610bc469c49f06950dbe11f841a850709d4141401f837a0dbc00f8114859f0b0c19b82ce919b23341a548d184920ef420f48cf869a2336133832d894a129c23642d782e206840cc42d185a20cb416b48cb866a0d22464c343076e2212432c2fd079e2192463c34d118b109c461c87f093923060d088a282a30de40a883aa82af042c0f38157026522fe04b80d4897f08ec43c444b897e112a14ac27f05290f7613f8296873f09fc1cf41c983920e041ee83f2917b0eb41e8439f873e0a5a240c48109a2127205bc0bd015a004a054c0a9016e004a14cc27f053122ee24d834c897309fc1cf8298887b12e421e445f89a2120221bc43708bd122626884889173110424f4457898a115a24dc881093d123e24484d109811236253848e886310c4246447584a203e2227c4750936113a45bc24f113922d645688b3875a0f02450c1a51141133e26783d69163117425d84c6915f0e541e8436386ba0d8c1e848ad86a60d541e848ab886a132a454c06307622272453c3cf114a0f64267c4cf09a212b2258c893077213241eb8433886612c2449c247112522961e784229147093c13648a1842e09b244fc20f10f5043e086810f046922760b8818e90f30f3c43c44bd84b212f244dc4690883131422048999116098a22dc4c508b5225e18383289107220c1ed489581320f7c18e4893868e0ee420f48918366223e0b8825304692236072834701d5222e44084689113095405880f6910f03e407a8255018d12f60d881e289570d1c20e40b98172038a228c37f0519112622484bd08a111be26c8263085b10dc2374351885a12ac1a8488587ae107c441c4af11031314261487f89a2133a43ec063031d0836106887b849a09b243cc25b084e099c43bc4cf09a2119a222c07f04ae03e221ac435088921d617e834c84d702cc07b426984d60884134487381ca0cec11e810101d5) (q (ReplayFast.packedGroup 6 0x45a14bc407080a20a20c8c2910e8904761d28296822f10141c78403080e0e941bc837506ee0e9c4e583a1022e04741fa819106aa19a40fb882886ab10141c78403080e0e941bc837506ee0e9c4e583a1022e047412d83f5032208fc48e84d309b22204216832912320c6433241918d821afc17e88a6823b1acc1aa836d023a1bcc45683cf0fba06fc438411d8de6152c2a48825106620bc3e583e1076e0ecc1b8847306a20f341e88830822f045c4b98869076e0ee4376868d04a601ec0c8411783760db41fa8357022e18142fb81fd0b8e06cc2f0811d03ae096c2d58255084a0ee42c684d311020dea2fbc3f50b36195c0d9866903ae21dc12a80fd0bed18160f981f50b35045e412882f0f960edc1dc8021022d0d5e0ed809906ae1eec30281df080118164e68869077221cc302862103660472439c33910e604044e7c44111a5273636d81b310d204741dc869890ef096c43b8288939710140d4881693930a844e3c1dd10a927160d888de922b08fc1dc891504cd24861eb84330945247e12d891e921b07b413148cf9372044c3e847f586520f9449047498e920aac15387f4918b10b413444c38486130a25cc0450971119612e846491770ce445d412b847a04aa43ec8c5069504ae09580ec8fff22ac49547f992020bb4119887c8e931fe415087fe8e83107c440825b08d2098a39bc7b90e6d1cee11e88ce8e6f1d0448687488e6b1cec39a829f0e6d0f761a983dc867b0cf41a640f784b6233a05fc255017d02ae05580f6938708f407647b98f7220f4150884e921b0a7c3a247b9854e0aac41a4289847e1ee2017c02f0511079612e890d03c9270626886d292bf0cec19b83350c79091e19b83350acd02ee123895e805f095405d802f01e526fe3e087df02721ce24dec0750025073602c8094838f07340e34883911609a2006c07901f10026004800c8faf01543eb418f831e00c444149bb82261dd24dcc4b3024200b417049778152038a214c24b08822204176897700c610a2473c02d11ce03ca4dbc37511651216104812d090a0e0a4dac109024e0df416e49a19342196c32981ed0cc126ce093803101c526c611d891e935f096c11f891e935b0f7c20b407d815e01f21c3c46f09a103ee12b80fa870b0e141c383d480fb01f407a427184a209c24b6c3b712d9226e0fc889b116110a61d8818c86cf097421481e486c30d841b383d093570f9419f80a1038926a60fc812b1161269e12c825b0dd5269606785a093470ea40b4490b83da1baa0e0c24b0381237e12e83fb11be1342446c035031907062208881111a07041cd434184860d0405180ea91530d1c051890a8ecf092c1a3844111020bb4454841e806b00d43b349a193421abc0fb86d6934307bc0f986ba88430d1c125842105d9267e13e8318933b096c484499b847605f20c0c23b030126660128162932f0f3c2c1499583b2009c0ea473385a223bc495431786be0e5418b8012827f04fc399426184b209824c9c043033507660ea81d9024526461ad83c0931f034c068801292df15ac02181968ad706640cb83990265099e11d8266870315ac2b7801283b307541c081d88fc312cc17247c383ae0df44b747b984b6099a210c4470841062e0b8819f03151cbe1a0872e8e531ca43e187e10e751ca63948141028e1ee2397c09f01d51ca6394813b0e5d2636125888c931326241e8498b879e1eda4c4c3ad12d110862668420930f130443f84d09307260c39941438fc61ccc0a187bc807f00fc099498589d207f428849838e5a04ec3a8498184b207d4132497f847e10724bec395080125ee45582ec92f308fc43c411d84a604741f781d6839703340e540fb80fe03ea4bbc347083d06d60da888e815702ac05d801292eb08cc118810e92e708cc11881d692e30cfc20f496f83ae076401881228a431484292836a92db0ee434e431782e60672087c10f062e08d244dc89b04d106de0db823492d3094c4b4400d801a03524b5c28505b925a60c581c7838e08d205fc0bf01f5073e0e7818c92cf08fc49c49658736258e04c83df063d041e224810692730edc49c494b850a0c7a479c1fd04d10ff61b583fd026207a21ffc3b910390ff61fe83ff06d5110e1238442862b091418a418385ee060a261c0ff098522c612188b091db091c4a544d184ba23ca176c24b05d90dc60108370825f069c0974329867e0ca21bfc25711d909ae128826a80670dfc01944b3806a134215cc2b90965042601a810892c30cdc17f834c92970d144a5495f868a099444d894a92270bf4489490184960d1c220888101d624041cd495d867e027c12580ea92b702fc1f8831c92b301dc49d495780f225224aac34b067b230c212433385860cf41994119846608bc08c818a85db0d1c076403380660bb24a9c2b70052017206fc03d012e037c06a4951834e04ca45dc8bb083d253e1bc815b07550dee1a3824b083d0a0e1bd8029056e0a0a18ac0a106292536196887491b300cc1e442d9875a2362145c27d04fe0afa141c2d90515045e08b828292970194076444385ee0cdc03280ed0886060a261c33b1161088e0b9819883070cdc169417f8306088c0bf4315867e0f9421084c306291f5e0d38094862b0c1c18a47bb8162076a097c231025e065a395c72b0fae05043dd4949816603d249dc2551275234619b88fd11a1) (ReplayFast.packedGroup 6 0x13e44a385510652132c24a88750ab100ee05881bb06b2001c1b4827d0076016c092815d0a22031428389470af20fcc1f2878f02261e6c0d0852482bb0ce401d80b1048a05740628375069a127c4408329083a13fc1ef899e83230314285415d86b2001c05881bb0076016c092821b06d209f44a383f30f5e1e740df878c807702c40dd801706b20da401d826b0abe0fcc1f287ae8077005c01d40b180fe03140ae80c50162057e10d893c82bb14ac44484f88163094412684f280ff02c411f827d02ba14dc19c80c509e60d2c24f8881083e0ec408b83b90a62145403f82e482bb06440af819100b608fc062815d09de07dc132825b0a15064600b827d0ac2031427d894706720d2c2af8161893e2204194415f847e02c40ae815f067209f402d894702c2143c217832882c307dc134415f802e158429b805b0a2207dc132825b0b050576058827d08d222040ae815f0a6e251c194857882bf11b424a80fa82bb11b424a80c50a0e03ee19c834a8163031444485070672253444480c5002e13ec02d84ef047e02c40f982608163085407d8289002e158c02d80c50a1606cc0038255016222440ec40fb847e031400b8359000e14f42a284f700b60ce4058834b093e22044bf83df0f76048c07d81170a7d054e2158410820b230c1a44069834222da01dc0c509f500de17c83b7124500861db83b90a35006640087bf02f61d7200bc02100d2005c01b8018804301a400b801902c205640ae815f020a04d413e8409080a1fdc3f987c10fbe204c40a8021007607841c5401984fa041400c8016820b09fc13e883500d2005c082884b0552213c0af87fc820b09fc00b808b0ff901a600b827f04fa01a400c88350ffa213c04582a91095006600c808b101e0a7c3fb406985360d7c1ac83aa8033006441c829f10b10066151829d1079005e14d835f06b209fc13e81910f720eac13e827f03221ee400b830b032209fc13e88270542208a00bc13504fa09fc0c887b905360d7c00c82a1061a21141878153129e1f943e68069002e114c225810505de210a187c19100320a8413e87f6861b064413e827f002a1ee200cc27d04fe06443dc801504fa09fc0c887b900320bbc428401984fe214c0c8827d106a00641af87b9053604d43fe8153129e1f9c3e781e100d10c2e207801c85970edc2b7419184fe06442bf836506be0b2a177c40900390b2e1e883cf0e95041e02b82be818b0b2c062810705de0a7c3d642ef84fe1e9a083c27f0f4e041c3d941e188920412083c2cb05420a6c1af8359002a102420787270f5e1ec43ce8389075604d40ae81590f1a1e44010803b03c2041c08242cb84fa1e8a164c37313190b1e3ff88ec85730d1c487837a818b0b2416382cb05720bbc2bc80e704fe0044003827d057a015c27480c5013e1e0a177c2cb057215e417782c904960d1c07280110016001c007830307020b0c49c84c1099610d44c6830b092107fe0d481fe857309f41ab84af05960b1c164824b068e00440058007001e0ae4181838112720edc2658435131a026418f83f10a6e22c4274805705160e841ed42b985960c24163836506b20de415c83bf076e216a165c2c7068e0d34165830d059209f424f844111020bb41bd806307620c0c17042cb85de0c3c24f844111020bb4165837a861f0b1c1a3834c861b0b1c1a3834d05de09f424f830f06ae159a02dc27f04fa0ea402d82be85df0b1c1a380e5071e0d3424e849f088222044c6839b075e0c34248836506be09fc13e883505de0f4442043af84fa0b1c1a3838f069a127c440837b07621104176806305ca0d5c1e68566871f0e3c16383af05910f361258116875f092c1a380110016001c007830312220e021c7c2c704fa1e82163c2c705910de62bc82b90add0dde12d8264858f0bf41ba82f506ca0d64008800b000e09f400784e906ee0efc1c082c7076e20fa1bbc36506be0d641b4827d057215e44ae8447099a0dec44983b10ed614821bac2f504fa09fc1b8c05705790db617b84e285930dc41b6855e858f0b24163835486e722ac1bd436d86e60db424f4373892e15821b8c561068e09f43d188d3061f1104440898d061e0e6a199c44706650db613e8357888222044b2898c86ab25ec1bd42b984fa0c6416e82df07be0ec40318420856b0eb41d78198854b1d2439a429784920ee419c841e83bb0bbc248403180620dca034c13d08a100061f384b5096e0d4421e800100d1056e2ed83bd0b55045e17f83b71175037612483b91175012601e802511b500761aa8854802b101408b8015053600dc1aa89c6802b101400a801d0286045c01bc15f102d007614d81dc802b0ad408b8405002a057c3b08015022e05740af8405006e00743e34037802a0ae41628283022e057c2028403052e04d401b8821020a113421e881d02f601a402f876c806f045c0ae815f080a1f1a00ac357080a0ad43b1811701ba0a943f48405080621b408b8297006e005409a8049002a04d421c844b020a1f540ad881686af10143a640dd880a037414b42a582a6205a06ec74d01ba1eca08bc29b022e0e3c1d541438e9a2154152885e826f050c09e81370e59047608e885486ab1d341508846823b211c14e885e822f0d5408e8117080a215208bc40506ee045c1aa8847053a205c045885e86ab0ddc2028847080a1d3420283a51392))) (q (ReplayFast.packedGroup 6 0x1e003803b0015001e00780170166002c0e2824705fa0d24254842d039e033c003800b0a8e096400b820500fe22242938539047624320e7c1cf002e02cc0e284d7092a091c493427d9252135a0e7c99d000d005e0e78007001e040400b84fa839f001c0078101000e142c005805704fe09f44ce84d311020af418181ce800f001c2ae800b0516015c003827f04fa155415e82bf05ea0e8445383fb019e14ea154c17103310a2e00380170a9909ce243847a82c305841a440b38166002a0eec307066a0d2424e887f091210942118325045207720c8c25b119901fe0b881a30331002e00b800f00160644003820500fe10ac3db4191801609cc154828b032215cc1bf82f711a2149a154c007040a10ac4c5428b86ca0d6413e830305ba0b7c03d83c084e7002c2b181a58672048e12d80bf879e21f2008c8b90551002e007812300160dfc003800b017e00440d2854f11a2145a05fc303017d069608184dd09da00444964123800e153408184e0818708f41bb407f800e0f3c2ae4011800e0db4081807e8017001c06184f901fe137a003c123000e06ac1278011001623ec06a4123800e093c0d58906818b01dc0c44007824609cc17a800f000e13c4058c339053d001e003800f0246031413980ff09ba003c07f833b05ea224c1dc84c908fa005c058830311ba138a062c0c5001e048c278827305ea0372099c1a503b1048e49881a904e60c1412888fb040a0d7c13f800b04fa04cc15f8059024504ce102835f00160ea4091c133033500864c18139028e1fb2003c007035a081445082310331001e0d48273000e0c0c02b802105160d941ac83c104e60bd4007820507420b44091852685a30f6c25782cb91020a5a091c3cf1035001e1b283590782001c09180170a3214341dc87c50226227c296429f91fa0a5a139c27f04fa0b2c1b8829f05960b4413982d304fe09f404282bc85a7003c498820505a603fc17e850b079e2022169c20509da0f3c17e880885a3003c17e820504fe1e943d582f10ec90b2e00b800f040a158c1e782fd10b909ce13e827305c10aa607f872e854710bc20f429f86ca0d641e1829f0042216a14fc2fd001d028619f830701421fd214ec25d118d0a6e3a1829b0e8d02fe13e80be85370a7c3a8427386ca0d641e042659076213414f88608443088449c422f8776110a102c36506be0f420f4c1a111ad0766128826c839f259c27e4181893a0d220b2c1130565057e240834882bb0cb413240c38206040426d407f85ee153a007c00f0ab2030c283807f04a2057a083c25111e901fe0078559035201fc29b84e9001e1564061850704a209f447d8545036207c408389ab063215e2083c00f0ab2030c2838271001e1564061850704a2102c136407f801e156406185070422016e128893c801f09fc13e815d001e041c151400f800e0044007800b00fe13a407e850700b614dc12a800d070208fc1bf80f90a4a07642c180631256096c26484cd08b210b40c0826302d607d44c281a7070615120aec05b0a6e01fc008800702ba059427480fd0a0e256c03c888682cb0a8c02b8303039d057616580070022003c005838107420d0c11f841f099210cc492405b80b60f7c1f2899f0af1016e03f805b0a0e03f4274834704fe09f400b856100ae0afc0e783a105ea106418182ca80b706ec0ae836506b20044005800706d2003c0b2857907e60f9402d80c706fe24fc1e3838103b21e1a02dc1650af20f940dd835906d20fcc1b2827f04fa005c2b081c500b6015c15f83bf0596144443481f7081e20b20b2c165016613a20b2c1f90b06096c0b2823908dd02ce059829a839f09fc13e8017057a158205fc07905bd01fe0ae836506be0d641b480c50a0e01fc11f82450492156429b8521126201dc0d583bf05961dcc0e788a280ff031428380110016001c007807f12620e0449c84c1035202fa0bcc2f905a502fe43f80c50a0e09442c188fb1266151203fc559018a141c1b2835904fa02fc03f84e903f209a42348881127205e42b741c586ca0d6413e817980f20b941bf83c0817f0314283827d0a6e05e449c856f00f20b9405f83b112e215e20bcc559098221fc4ce858282cb265c213412581fa226a061c583024a06a40f0853701ce05741ac8011000e240c1398525024e086c10c80c313761442092c359000e07840b281250a2214dc1b28179040e230429283c102260ee40d487c482f30d6400381e102ca0494288854503c214dc0f781b101ce0574008800704fa0d1c45481c50af20f7c0bc821b01860c7a0bcc35906ca230429283c102260ee43e4416583c214dc12180e502ba0d941ac8007034a05942a281b104ba086446083c10a4a049c1a3889307721304265822d086a03bc0bc87c482cb06941ac8007040a04b413688c1045e049c0f4840502c907861268211127905760f0815d0a0d078614e809903c213a42bc80a1094e14da151c0170ac10a7604c829b84fa0c6a0aec1e109d2026413e815d013a0c7c1f8853684d724e41db84c908fa0b42105c21b01c5078604c827d04160c7c00b856104fe09f40f0840d020d082e2bc809903c207ac10a820b043614dc2a2855904b2091444c832883c3005c2b0805701c507661de8524837f0bdc468415d8af2027c27440b189c213ec2b080ff018900ee03f803b0ab20ce4058827d018a) (q (ReplayFast.packedGroup 6 0xdd2184c8d10d2d057611f815c857f2204482830882d3085c0b4413f838e0622019c0e300660afa09ec13d027e1cfc0a087e28583070c21b84a8857b187c4998636851f0af416083a5051d0cbe14782be827f04fc09e42a183ea07e4358429b85420a6a0eac23903a9045608a8318864f07d409541b5808606d2102c4a904720812189c39d0801070633889330cb1030e24f84a90382030a076c24301d90c4619c834d093624aa184c4410ff1052601a82e4827f052409f42df84b60964374404180820d42110c22112110b5611f8116859f127c25481c1118906d60da889101a90ac61248364855f091408b41b3836624020dcc89d0312003c0dc81848513224c445823a84f723bc0c1427987720f3c17e888484ef0ee4124827e84e70684052c21110f50106020827306760394052427380820d1c0728273075e119a139c58104ee139c02082730aae03f4144427780820d1c2c0804101ca15f4067827684e7160402080e504f609e41a382730726130426b89331126150c29182ab8352093c47d4277871e150a139c04101ca0eba0afc28506060b7a06cc3b906b90106020815f04e603642b482f706fe234428f40d9867209dc2728931001a154c12a810301b214ca13bc8890a660aac4ab857484eb06f43ce4273808215f20afc0410a01029613d8279092212744934041814a0104284815f019e13d20afc27b04ee0efa052c041014a03ce1578948814b010405280f3065e0ce4444815e81e703cc04c827504f609cc1898483091209dc0554273819e15042bd83fb04e503ce13d82770562159415780f304ae1474193848f12550ac613d8277055e24ec0798257071209d413d839111020c441f2852f1256144a157c07100d6072a0afc57702be14d2052c04100fb24fc03e80a5019a0db40e542ab867e0dca0afc27504f609e419f83e50555010602084e70672057c27542ad81a6034400b836d016d057e273827704f20f3c17e815f05e509ce13d8277064a0b3c21882291281036611c81f904f609e40ae8229094902b611980608083010413b827b064e10c42508339124d010602085050aee02b42c040b7816e03d2056c95b0a6a03641988543127e02f405680d306da0b4a06cc56d0686256c29a824506fe148c1de80d90aae096c0fc88991255036613a827b04ee09e423a806305aa0f0423b40418082141406c856d067e09d413d827906fe148c1de83150a6a095425380f90132018c189827305a903660068255014214d2020c27507161c7c1c5830904ee0ab439080410e36036438e42ad87860e2c11482ad04ee0ac41e382af06fa1c9206cc33504ea09ec13b80d9070202aa1bec33504ea09ec1e9887d084e03641be84d2878f09dc39042b18e420ac438d438b866a0e2a020c04107ba113a156c335071609d438f872304ee0f1c1568720878f09dc0788720878716041e3827b04ee040c19a85090ab624c42b882f707860d221e3c58104f609dc16e83c3893a0f062448326877f09741fd8325086225021d7c27b04f21242167c27b04ee0b3a1c5c27b04ee0e2a054c0a900260a1c18d40c3885a030a1b9c27504f60ca41f288d4859f0dcc167438f84f609e447c84d087170dcc1c4c48b064d0e06245837d87220c4a1bcc3b100d10dde0f580e286eb0edc1bd42ab91ee124a09ec82b0ea204f43f642a185562124150885685570aac153883686e709e413d814486e30ca4265849505b90db600b84bb00c1067e0cf8382847708ec131436b810a0a2e0b98060829f12b443f8426804f053c013410b82160a2a151c10b0545005e08580168077042c01d40078216001a16cc10b05b10b4e08582d28397042c0e5431782160c5a054c10b015102de08580b680db042c03640138216004a0a3c0e90eb504ee11c80f682731cac09d87eb02721d3a09dc14702761cc21b4c25500190d961dc82fd067222121b0c3b912250436080887882170d84085810d033904de09b87e30f9604e439f40218042260c3de81410fb1058619c816086bf11e425783d680630534018401f8896007a00ac3bd0e6500162088015082d000e002800301a9009e01387d286bb0924441841e86b7127c1ab4359898622e41abc0ff092d0cc60f889c4862f0e7418b400784aa001a017c95b005d05760ae834a822b0a0408a40c584ae031205dc1ed01750cb6441889285d3253413442e185d21d64170875682f71dd43aa817b0ef90c7e1248116843b07b44e24187843a061a18ec2fb12590ba63cc82e182f61e2a15dc1990572065a145c28b05c20e3415d403f829e00fa099c21902650b9e17382e9028a134c211400f82e2065c44e800f03110c3e18e88d906310c3612d80fd04720d1c4d4430b86620c9a11ac4411102263444a841c830f01540714185830a061c11a42f185f22322177c24d12790a8e1ad820303660d741a982a285c30eb41cb828a85bb0cd41a540ab860e0c9a003c00701550b66003897685a7001c4c741cb800e072a087c007021d0b4600389748573001c16c42a3800e0ff2054c007015102de00380b68193001c064406d800e01b2145c00706d5004e003801284ff0ce41514247860e0cfc3fa4205885a07560f68260839f0ee41db8678838b0b0c15c417f846608c40ea40b3822605fa01dc00700de26f200bc00700e21262007c00706fa0b62005c2391231) (ReplayFast.packedGroup 6 0x504134846911020ca4235843308aa116c22b8239058a0ee4196841b0bf6140c32383df07c20f8c0898115016605f404c801b02de05b44a580670c7610ec1d18041070a052a0a0c99d0d5103d648f86a881270ab438c40378352024c36286bb006e1b32049c0f50282068c0d3896d0ca219843358673012609040f34141835204d407a809302821b1435d86cd047e0d0c1db8740828304d407a80930282068c4b6869d0d521a5412281e6828306a40bb896d078a04d407a842b01ae024c417821f02821f6c08986c50d761b3447581e786861d020a0c135052a131443787530282079c3f7409385f2024c330404d80a6013400942f983f607f435d42d780aa2652159c4c50565024e0fc86528123034c0488092805b00b4262808c85ab019407741cd86060732048c0d10075016602c830301210a7e43c87188243042409082e480af015c181808e84c3033c2e081f70b4205d60d3812d036a12140cd8175115d07ce01d808e81eb031407a826d0df208fc1e2896d019e1c5c21587150dc2207414f81a703e619aa07ac0c504c203d416a8939098221fc067870309a21b5a16ac2450496092435d863512b21a5207ac03704c102be05780f4853f096c1c342618e0e0314130826d82e2068c06780cb019a25bc036824e84c303141e2896d085608fc1a1881d034e19cc06786eb134e07cc48b404b8096004a127c055034e0232053c0a7016a004a0d7c90b0d9906964c3892a831326742ca41858992224a07dc0e511e20c1c19940c581f6098412785e7034a06ac0b888c1018a07ac2c98345076e092c1ba84c70992117423e817900c603a4034813f0312170408881af030909862f985e70b660eec17c83cf06860924442423582f211f4264837a845f16241fd85908453092c11a41c3834622720dac1a7070506ce0f68588834b03ec2f383b7034a0f140d48798834b069406280fa834b03ec12785e70b260dd426081ab10fe17cc47d89330b9903ee2f985d7006e179a070c94d04c102c607081a501621bec081823f01f6127c2548881085a0a5c4c088f30d3e1b8c0cf866c816303840d281b305fa03fc321837f01621a7a0d9c0e1034a0ce41a5849f11020a5c34f837f06720d2c24f8881052e1a7c220864305da0dec031837880e709741fd8073065625520d2c0e1034a040c07f81b30dee18bc0da86d109a20cc41fd84d50d6a10c44ad88970de906d615686f5014204cc35a41b3834a03840d981b504520ce41bf81c309a21a14115c2fd053d08a636f837f04ba0d8434d41b581fe0ce431f862304fa13420d9c0e1034a06d40d9420d849209e20e1c33904f906ce07f833905fa0d2424f8881052e0aac30341a586720384114834b093a21fc26881b303860834070834b093e220414b81a500ee1a3a0e1c1b301c208a41a5849d10fe134424f888103860a5c1bf8684838706d40d9c0e104520d2c24e887f09a2127c0d981c3041b069436841c39102110414b81a50386224434741b381c208a41a5849d10fe134424f8881088206cc31182ed11260dec03183790d0906ce070834b093e220414b8207041a09340d988910c0d083644080e1052e1104460820c845308a431f827706fe1a6a114c229034a1bda114c87504ee127c34d824f03561d9a039c07309a107a60b9801283870eb431741b3840606ca0e0c2910d9d063e17f88fc8267034c068836d000d0386070810305a9045611c8113133608ac0e1407387f601ca070c18f01c2045417f837f0611045619b8251036a0bfc1a4849f08f223d449e8003095611d403182110816045447140e1831e0cdc070813305fe07a436a893306fe134c3498881125504ce070818f066e0bf40f483cf00ee0ac434940e1866e0bfc0f4818f04520dfc17f8251066e06a449e84ab01be038402181330422239c1a489bf093a21fc0e04229831e06d60d483c2818b0e3c09980c4831f06d40c7863706a20d5a0c7c22f01fe08a40c7422f845e0f340c7c14d031d08be1e682298556063a0dac1b5066e088617f81e98692127424f887f08be051616183cf114a24241798323045205120dac337036a1c1432680ff12c208bc24f86a70882093c0d588b104da084436541b5866e07a431982ff01fe08bc1a68693093e068c22081711162065c0da86b883d3088407f83cf03d2189c12e84ce83d303fc17f83370556182c1dd8349079e24820c5c9330c4d05360d4824f02e2230416b81e912de0d8c45682b9029a062a110c961093a127c43f888104410f4e06f808c878f0bdc1fd81dc8787034c15680d1002e221c046802501e90f060268090877f096c12c86e2877b0bf449643af939e130a1d6c8b10d690e96089817c841b0834303439d92661a0a0d0c441034108161028960807f00fc04641b982261f120d7c1af038501de12b817100ee068c0dc807e841308240d3812d00b2268a062c1a901890e4e0ba83d0818b05c4062439184a211d44708016871f01dc09f438b812602540118080830711fc0c14389925609ee1de806504f5063e0df860e818b094403b80c5031e22fa106c8b10cf106b60d6820c834318ac476868a833f05c40cf413f918205c40d0824f027d042e1d6810a82bb0ce40ae435d83ea0d721c0c5cf01fe18b21bec2f70ba10dce495868286cb0cdc19a85e2857f094c15f435d847a09821a8c49f1102)))) (q (q (ReplayFast.packedGroup 6 0x6a40338095011a0bd4031834d117203b2029c33b000a014c03380930dca1c4435086fd05be02ea049c33b01261c040ad86f481270cec002809304b603041a682f5011e018c06483770255030624e849f10fe110426889c30d0e019436e40938d461b9c38982590175019e35686c90d8e1b0c12e809280a70cec01d808f05ea0d3424e84a910fe10b4033823d01ee014c36440678e0224cc369405383aa04ec373402b8c2e1924312864503620fec46f81e503da07bc09486310bf206a4033400b8282002c06580cd019e013c19a8045005603ec06082dd00a6127c12d8259034103061df8053847a0cd4466402b866a001401d8057011e093c17a834d00a6127c090844104b609641a086b08017001408e80cb019a033c0278335008a001400580c1005618cc31382050c7d002e002803b011e093c17a800b06990116002811b027a0404022811d0df9011609e8101023601144af8145044204120adc2f706921274067887f1381041637a804f019e06a436e809509a20bd408241458e2606fc351413d823601144af863d0c92191417b8349093a033c43f813c823701144af811b020203ec0a0c0050239028e051824681f703ec00286b90dee050434940fb828a00140ad80cf01661b4407d868282b7033c0b186aa828b001437d86970d7a05064788441093e246a08dc0050236047602781a9019a032c04680c90415046e00280450182033c01581158c9a18cc31f860b021f0bdc4a2402b92be0bf41a4849d093e12a443f845f085a00ac08781450229043e315863703da096411d40c18c2a18740678619078e1842022c339008902ae14b8602808b0114041c04f03520334065803b0119017e1238704808b001402780cf00de033406581cb0076007c047824f05ea011408080530d6e197c38086fd0da606c40f788de80a7014c0c0887f091224cc05586d480a7001435e86630db21a5c0d880a30482044c0f782c111950116002834900171274005887f0579002e24e84a910fe10b44ce85fd0c56187412c800a800b0ce4002402f81620bf424e849f10fe117c00381e70ba205142ec400782020622002c19d000a02c40f081b505fa001c09982610b1617442ec85a900ca0f3c1dd835f02f1001e0ce800501620bf40f0800703ce17442ec85a90b8a050416183bb07f6134c0ee84790ba60b3414082ea800f06d40ce80050012000c05882fd03c2098412a895b000e03e401e8045085600bc0298089051d014e0228043007a264c11288ad065d00e6058849f110205fc139402f878a00bc182811d02b6218a002c1b5033a0784037828905a6007c03a811b01a60da41518261040610ac14c800507e2030200fc0750606014c0474005870200143b78763105221541f583ef021e017c01c82d107561f54041819310ce10fc00f8784851306d40ce81e106d2098417e8349093a127c43f8881052e088a130c101020616141de8594815707040554223873a1a5a0cec21501960334067804f03c210ac07180b5014e05cc0c98411097a0c5c0ce8222805700ac305419d92a206720bfc49d093e21fc440829702fd074e24e849f10fe22042688260809b01bc026413d89a2189202ac24911c9013e06680cb019e013c02a81cb06d604f20c9c1d3032509ce2f2892b0b6109a62f2831f0b6109862e4892b0b4d094e18183c080df05cc0378060809b0c0c0268094836f09dc300415382e20aa40cb8399131222441298171036e25f413983f102a503d612d80f484030cec19b858e8183080414380c10641080606880d30402004a0e8c0b10b6a02c418885e8821f0fac0e8810e8237069c08d41b5836a1eca112c19b032e0e341c9420180760a2a0f4c19b032e0e3416841c9862610520dac1b505de10aa0dac211085505fe2d384d10b6905060a085d8821f0724087413d83d215aa09bc13d0ed204da08dc12d036a034c10080d102e6046c0094047808e08940cd411b823626640bf4225832e0d8c456839705a1003e0d1817104a60aa403d81b7001d012e027804a842f01ec0c641e7816217520c7c339052e0c0447e4185831e0dd20b1c4d107f61354218816282df0a344b9416d87460f62008c01105b905a618582f282c70cec072830703ba0b9c192414b86e61b420a3c2cb0c1d050626885c4826b0ac42c2412182021cea086c23d0219045631f86230c7a0fec17e81dc81eb0cec43e40b387f61344246889681270bfc1fd833c8057183c2688600804b0f2401580250119022e2e685f307f617ba019c0550fae093c065803b060a0ea4019841280cf085c0b48163074e26ca020c0cf120e08c44b740378f26051c3bb401b8352068c00d8707079e00dc0d38660806f006c35d8695006e10ac1dc81350226019c02081210116024a033c3b900c601e403380b281271f743ed8195136e0082033c63508b20612020c2b3011d006e0d1801b047e00dc33f81a70ca60104449861b00fa170417c891f0d990106260887f133a1b3200dc1a3006e006c0d3804103f209844d04041847203d41dc8141008224fc04c811504c6089412d89a700ce26ac049411588ce11a443f845708b604544ce8672828303f4144806784b6269c06785f28083247c327401b803607dc0fc81a7134a268200dc239006e09a423488810652069c00d807d08561e7c10f82ad053d006e134846710fe) (q (ReplayFast.packedGroup 6 0xae40a48216802f002402a82fd0bea0d3c00b83cf09460c0c219816d0c59020e041833b075e028c04183590069028e00585f08107091419c800b00aa1654004834b093e12a4440842d083e0a5c1d8860f00f601a431b88f302ea17f2040c1f90365016e12d82391199015602081b500b6028c475833900aa064404140558082016c04081b506720d2c24f888100aa0a5c33b408380b602040da8033088a09dc340405b8102016c02080828147015404040938d9e063c34140838102091419c8033069609fc24e849f076221fc44080a300f2057c17e8083015e024c06e8222815f01dc14b8692810710ac041808106620ab40e080f10f51028e1d8808106e200cc1dc80790d22024e12b81c28107010417e808100660374222869680bf1c0402f86bc81030ce404181230101020e01a804100161752040c00b006a17c2036c2770bfd016e0fc833905d10156222803280a7127c16585fe808b001413b867c808324c400440398f1a09d43b840358012002c003800f006a24c422285b90b4a0ef42e140358016001c00780350b72170c1e780b10562169201ac00b000e003c2c381010676048c2e1400f8012003c00240078012002c0038931127e02641238039006a174a01cc007001224fc04c8247088a002c01a85ed077a16ba01ac00b000e0024498893f00de0034215844500f206ec15680b702be02f405d80df025e010c0c7821f026e166a003c00b000e00e41b88041008a0dc412283390376002400585d90ba60f3c17e827710ea22ec14e85a9093e0ec42e2807b034611044408175031a263420e803512c501062c580b104ee161201cc0070082028c01c80458162011419c800b02fe249a022c0b10012002c0178047060616bc0c785dc8073002400585d908560bf42e98039008a22b41b184b9109a0a441c08285021625aa023c0b1035201bc06988fb01a20b4c118803b050e066445a82e4808b002c2ec842b00722192020c00b0b2a162c1e780b10269001e19c800b000e010419c82cf10e901060918594800f002c00340398016162c19d800905ea0c0c2e783cf05220d2424e845f091205a2017c1a90121001e13e8006802b01ec09f4009802a06a4004803900a90056017800b002a06d4019837f010200bc1bf800b002a00cc029804104d207441a681d3055a011a017c00b002a06d4019802f0b72161c2dd823d022d00be0058033005e002c022803300b6014c167834c80b70abc2c7402f855e174200ac015035200540d18005005e002c019805b0102011e019805300da00cc023405b834e068c156821f0006047c02d80818b72170c2d289430b75016e05d805b11d2044c21587ca80b7167c2d18599043a165a023c05300b500be0058033008a00ba00ac0150102020c01cc00b0066014c128804711f60dfc01c40838102005402ac00b0066014c0238055016200e601c834881030054005808107860dfc00280af006616f42df85c3016616da040c00b0066011c017c093005e0d22036c03302c2178a02dc16111a216ba00ac06d0013002c019805300120dfc4ad84750722016c083806300e2264c021803d115a0894093840b06320a0400a80810b4900560b38729002a1672040c0ed0b59002600580330012078405880c08013002c0dd802501620154001800901020e2c0468305056e0c6a02ac00b006602c402988fb046206641e5804500aa00cc2d680830b0902c6155814c80db00cc005805300da0dfc4ad82ad015e16942e1892d0b7102be1e2842b00660ffc05d406d801600cc03680af02a60012036c00b0066014c06481bb004a0c3c18d83ed07d20a040368261076e07142c5406d8376002c0b8807f032e0aec1e58129008602c4068819f00da2232076c24504d5035e2ea81010b2103262c781010ba103062c385bb0712169205dc5b50b6216a410e85a6816300cc05d81010bb2079c2e283fb016102ee2ca8589045e02c60d88366815f161c08085b8815300f404a4093812604041be409385ee163a041c33b0309002e136800a80cf03f41ae405385fa0312023c36501890116019820080830ce4062403381ae02c2015c18f0c71005e3018613119e17d2009c33b02020ba2005c00b019e004c00b8033005604340a5868304f61b42015c6d90d161b8c080831e8017033c0098017001603cc3158601008e00cc30f40138026077c19c8017001603cc019842b022a011401580410d2501161e28339000a0112009c01300a6077c19c8017001600ae07980330c6e1a5c14b88ef0055014e005825f0672005c079800500260f142158053008b040411487b508d201140e7405384b208fc30e860f0c860eec0f68916808f03cc067810f0c4501060ef801700661bdc49980650776060a009c0410362134426a846109a611041fd825d03be002c00b8013009e033423881e303ca07ac0f781290066038c16c809902e601840cb8063034e19742fa8337048603ba020c4d109b210b426b849509a611e412e81df002e00140098033008217fc33b867902022582020c041008e1ad4032892e808f040413340418c2a043c3094033819a06a410d89070082011c1188033097a09ba022c10103a900ae37d8065077605e200bc00b00de033406580a88017002c009c0cd0196005c1b680af0025002e0058045000a013c06780cd019600ac19d80530106) (ReplayFast.packedGroup 6 0xac01a80fd03fa036200ec1e10039008e18e8068803b0074215886a80431cf440282a7103100761b188ad003a068c0b8888f11220aec08c896e803b12e4456842b0012003c459801d007a0084231805d0052008c172830505f60992010c363115a10ac0d38021008e065c1c181550391011e168839504261052010c15903d1007625c842b001e00840d38095011a0c1416d801c804312e4215800f08c60a6c259814305ea0c1416d8369011a065401080450962024a00bc3cf00d1005614880ea8013003c00480f1002e086c02381ad049a227c0d580cb009e0214024804b015a0052027c0cd113e06ac0d6824d0436038c053804f011e0184182823300be075c3e187e080bf10241498736809f022408b40478012033c00d89070462011c0c38097019a093c3eb803b0609011e00d896e802f083c00d88fe8013005c004403982260f1418282fb10c5005e215800f042a005c02780e30172025c05a80cd01e2072c01d801d00c20a4c0b740178856003c18282fb10bd005616b80e280271ce43fe82a7101d003e00a800f04da02cc05880d706fe017c00b8171034600e4081806701fa0c3423484290026071c15f4039912201dc009830d00bd005612483b901be040c06780b301da00e406b800500be07fc1a388930026132c18a809d086a03ec0778065008e005201cc01704b6037c08180cf016626c40fe81750071037e1dc80f901ae037c059804f002e03b406580cd1246069417a81f30029037e07c80d704b209240fa826301be119a07cc00500be24dc00b40df90fe24cc00b40d58772092412c81f5122d026e07e897880e30f1421581130f6901ae002804480870d4c4c8400581f211d4035807106fe24c40e584ab012e037c06a8043022e02240ec82710432103c108802d02260f1409c809b000a024a08bc1a9012903e612880f900e201ac169408b82260f1440340018002022a08ac001035d006e000801a818b00040624113800225b2087c001134d043600085b282170004314410780021aba082c0010dc1040e00086da8203000436b40ff80021baa07dc0010e1503de00086fe81eb000438c40f380021a92076c0010e1903ae000864a81cf000438140e18002175a06ec0010df1035e00086f08193000433f40c780021b12061c0010b81030600086ba817f000436640bd8002173205dc0010be502de0008592816700042ef40af80021a22055c0010d39028e0008694814300042d0409b800219ba049c0010ca1020e000865a81030004330407380021832036c0010c6901a6000864e80bf000431d405b8002190202ac0010c35014e0008672808b00042fd4041800219aa01cc0010ccd00d600087068067000438b402b80021aa200bc0010e1d005600087088027000435f400f80021a62005c0010d120fec35240098856000400d800104da013c06580cd011a00ec4b683c51039001e1e281b8800b000432d8673034a19aa000c001000a0404081800b000e16440008009088a003c003800b000a040c1de85b0801f001c0058001000a040c2f84007800200140818034800b001c0058001000a03fc01a85f1067602c410685b0800f002c000800501fe039c01a80d6800b0ce40058007001e004c00280b100a6249a002c009002a0012009c009002602c400b864d0c160bf414b81610982191443f80470315005e05883390142005c198802b04561802015c0b1001200bc02383030056182200bc3390456183a009c0350b21004611888fa801f001c00583390b1618dc004800f0c2618cc19889270c3e127c0ba8881014602aa003c041000e00cc2228339001a08dc008870504f21a4a008c007006611140028339002208ac33b4011800e00cc2228079127e0264008809701420cc400982ad02be024a009c00500161a44063818f003e1bba008c00500be1a5c0c7815f0de5001e00580350ba900060da80010162001c02280170026092c003800100720044004807304fe0ec41dc805b0cf6011c33a4039801600d42df40018026000400b833b000e01b2000c0170026092c01c801106760024162800706ae09fc24e849f07720ed41d9887f0882220403480eb05da0e6c03f809b079603d4211852907f20fdc00040398026005c19d800b000e00e2009c0170016001c2e1801300aa0d6a009c0070016170c00986bc80db048c35c4069802e0cec00381230ced004e00b833b000e21d4254842d002623cc15081750ca9015600b800708822204176829706f6018c1bc86808073048c2dc401780aa001c00b8613016201b200bc055000e0ce4091861c800f005c034808101ca0cec121834b093a127c22084c3007206a4041800b000e172a01cc33b00720d2a041c25d036221f411683cb02d60662040c069002e0204041825d067202fa041c055029a06da040c00b002e01a4041825d010207c4039805502ba18ca040c0550102162a041c0550c3e096c040c08102b901a6034801700aa0ce404186370696127c0a681468107015412283390016165400b862b03e20382034c33b075e002c00385f0802f00240058083002e0cec1a5849f0882130c1a08039000e011c2f54039893e1104261800b000e030c2ea40178016015400b81a9040e05d4058802d004a00e202dc07b00d1005e004808302ea028c00b833900b5028e0d1807b02e201fc0cb8363115a))) (q (ReplayFast.packedGroup 5 0x1e40af801f11c5001e1dc8005058e224c1aa80dd0996018c21a800701ee257407080570011001e0af8000800b002c00a8011002a002c1dc8177000200140d480a500aa0344104804d00d600b400340158016000400281a903c20054034805501d6042c0d2833100b602dc065804c802b07840d4800b0002224c00a84c1017e24d40834015877209240bb88930982132443f84590026005449980330606073404a89b902ca014a00ac0ff020a24240e68227074a020a009c34700ca000a005c0050352029400980b1005602bc03980f301920f3c00581b101ca092c23281e502d604a40cb4013835202940008005055601cc06480cf004a034408682070412013404e809302260f140fd8780802307fc00d8893099610d42648459098221fc00083b9068e092c0088909079e089c06780d10026013417880c680270e9410480a1009a027416a80408023006c47d823100020ee40bb80bf0412065c0cc802d00a604c445e81b8801f03844d780ba801b07f407e823f123e01a2001c3b7046900060078009002e003417d801b01620054182806f0002034c06882d30076023401482e5056a010c1e880110331000600680f1002e006c004800f000600041e581990336264c118893d0432055c02e80128003003c00682fb0162001400083a107b212b4257887f1102006403484b100550066213842304ba002c449810a802b001400d8025016202a43cb808b005e02543bd800300ba26d410c87d10fe2036c0de80c2800300340078017003603c400e803d0012001401280b1003200543cb8809011600bc3bd84bd0006202c02e80010432036c3f84015803603c400e8005004a02c4182808700de005417282b500860f444084015810e001400a803d00360a0c014810912a60b4c01084bd10210086013802102f6008c3bf40278f620b84011c00b00550086074875f0002086406d8036803b0254152808d05b60c1200cc01b10061e543bc87fb115a0c144598019010e0b6c15240198eba0b940748109003201ca006c42b002e006c00688ad06c600740b8819705760e7c004800f0042085c18282fb1019008601381510041007600b801b0856011c0068009001e00e4011806f115a22cc215801b003a034c04882d300ea0234172805112a500761a3804907fe0072023c009001e0dfc1e18039127e01e41e9400d8856005c00d8009001e01fc0cc80390462003400d819b00fe10ac025881e804701b40118072803b0324051830d0219005e004800f003a0f2c03f81e1085600e41b480170096011c0d3819a8097005c1a38047025a0f3c024c0bb005600d406a80fe808f0d1c1e780bb00a6) (q (ReplayFast.packedGroup 4 0x3c06181f7014100361a3809b024a02fa005c23f00d202dc022800d10f1002611f800900d202dc08581f5123d00260b881a3068e002407f80bd061a267407e810709a625a415f4009821e0024031807b018a03f41934009834600fc0c64003800e001401a80a303460dfc0b8806d00060404000893309a622041ba80dd00f6094c02c856a8007001400380a3033e020403f81a302e2065c1cc837f00da0d1c13680e10856000445688bd112203040fd809d001203741db8003105e1e2403180310319002603d830305c5001e0028001000e00d4073800901c2002c080801100da004c06e806f003e0b4a005c005034a24cc19880dd09a603044408369112601b2004c0cf019a032c08081a500120372003c001077209240bb8007001601a400a841f099a10b400b80cf1112043c08a8262802f00140088048802b0cfc1a180f5006601e40af40118266006c1e1400b800a10ac12d83b9133a0f3c4d884d3029e0f540f58881074226b41b74007800e03f444984c110fe267400080bb002603340658033001300ec02b4007877209240038009068e224c164832d122a132404c81eb044e096c087845902fa033c08881bd017602fc04f81db07e203d2004c00702ee002425f8068800f05dc0048005000e01b2004c00500e2000403e893f06d2) (ReplayFast.packedGroup 2 0x608fc0038001000a00ac12d899d09a61364440842d12ce02ac00480af001604340fa8262801701bc00f81ca801300ac0678011021a026c0394005800600140d1807f04da0dfc0b888ad06c6065c15c83990012067c448800b001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14505 : (runProg 6 (evenMask 217) (s14505,get4 s14505 0) p14505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h72 h79 h80 h87 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u87 (R u79 Z1593 79) 87) 93)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80) u95 95)
  have u111 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u95 95)
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u125 := (R u111 (R u109 Z2320 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u111 (R u109 (R u79 Z2412 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2421 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2424 79) 109) 111)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s14505 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7655 u24 24),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1441,(R (R Z3051 u107 107) u127 127),Z5090⟩,⟨Z298,Z1712,Z3680,(R Z5442 u127 127)⟩,⟨Z793,(R u56 Z2047 56),(R Z4167 u107 107),(R Z5737 u127 127)⟩,⟨(R Z1119 u24 24),(R u113 Z2557 113),(R (R Z4707 u112 112) u127 127),Z7243⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7686 u24 24) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1468 29),(R u62 (R Z3183 u61 61) 62),Z5128⟩,⟨Z475,Z1822,Z3760,(R Z5488 u107 107)⟩,⟨Z931,(R (R Z2187 u105 105) u110 110),(R Z4350 u112 112),(R (R Z6573 u44 44) u108 108)⟩,⟨(R u87 Z1229 87),Z2628,(R Z4947 u112 112),(R Z7445 u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7750 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1505 29),Z3452,(R Z5160 u112 112)⟩,⟨Z505,(R Z1869 u108 108),Z3873,(R Z5616 u127 127)⟩,⟨Z999,(R u45 Z2336 45),Z4487,(R (R Z6841 u44 44) u108 108)⟩,⟨Z1323,(R (R Z2782 u120 120) u126 126),(R Z4986 u112 112),(R (R (R Z7505 u24 24) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u77 77) u101 101),(R Z7807 u64 64),(R (R (R Z244 u71 71) u77 77) u101 101),(R (R (R Z244 u71 71) u77 77) u101 101)⟩,(R Z1627 u24 24),Z3575,(R Z5368 u112 112)⟩,⟨(R u75 Z594 75),(R Z1973 u101 101),Z4084,(R Z5675 u112 112)⟩,⟨Z1035,(R u113 Z2514 113),(R Z4572 u112 112),(R (R Z6981 u24 24) u64 64)⟩,⟨Z1369,(R u62 Z2953 62),(R Z5020 u127 127),(R Z7572 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7663 u24 24),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u124 Z1448 124),(R u124 Z3089 124),Z5095⟩,⟨(R u72 Z395 72),Z1760,Z3716,(R Z5449 u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2136,(R Z4187 u127 127),(R Z5756 u112 112)⟩,⟨Z1142,(R u49 Z2589 49),Z4909,(R Z7286 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 Z1475 29),(R (R Z3237 u47 47) u61 61),(R Z5133 u112 112)⟩,⟨Z489,Z1830,Z3764,(R (R Z5502 u112 112) u127 127)⟩,⟨Z936,(R (R (R Z2212 u11 11) u44 44) u47 47),Z4425,(R Z6794 u24 24)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R u124 Z2674 124),Z4955,(R (R Z7460 u64 64) u80 80)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7758 u64 64),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u62 (R u29 Z1509 29) 62),Z3488,(R Z5177 u127 127)⟩,⟨Z510,Z1937,Z3877,(R Z5637 u127 127)⟩,⟨Z1009,(R (R (R Z2456 u44 44) u47 47) u64 64),Z4513,(R (R Z6863 u44 44) u108 108)⟩,⟨Z1342,(R (R Z2786 u120 120) u126 126),Z4993,Z7517⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R Z1631 u24 24) u64 64),Z3615,(R Z5381 u127 127)⟩,⟨Z682,(R u39 Z1983 39),(R Z4104 u112 112),(R (R Z5697 u107 107) u127 127)⟩,⟨Z1040,(R u113 Z2518 113),(R Z4599 u107 107),(R Z7089 u71 71)⟩,⟨(R Z1408 u95 95),(R u124 Z2975 124),(R Z5028 u127 127),(R (R (R Z7617 u44 44) u64 64) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u124 Z1452 124),(R u124 (R Z3101 u108 108) 124),Z5115⟩,⟨(R u72 (R Z402 u71 71) 72),(R u39 Z1770 39),Z3733,Z5457⟩,⟨Z883,(R Z2157 u44 44),(R Z4296 u112 112),(R Z5796 u107 107)⟩,⟨Z1146,(R u113 Z2604 113),(R Z4915 u107 107),(R (R (R Z7416 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7729 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1486 93),Z3333,Z5141⟩,⟨Z497,Z1848,Z3829,(R Z5597 u127 127)⟩,⟨(R u87 Z980 87),(R u45 Z2306 45),Z4436,Z6813⟩,⟨(R u29 Z1255 29),Z2734,(R Z4960 u107 107),(R (R (R Z7472 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z7779 u44 44) u108 108),(R u72 Z179 72),(R u72 Z179 72)⟩,(R u93 Z1529 93),Z3498,(R Z5322 u112 112)⟩,⟨(R u79 (R u75 Z550 75) 79),Z1947,Z3881,Z5654⟩,⟨Z1019,(R u49 Z2505 49),Z4528,(R Z6873 u64 64)⟩,⟨Z1351,(R (R (R Z2834 u103 103) u120 120) u127 127),Z5003,(R (R Z7539 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z7850 u64 64),(R u72 Z284 72),(R u72 Z284 72)⟩,(R (R Z1656 u80 80) u95 95),Z3620,(R (R Z5407 u107 107) u127 127)⟩,⟨Z714,(R u39 Z1996 39),Z4132,(R Z5712 u112 112)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R u49 Z2531 49),(R Z4619 u127 127),(R (R (R Z7195 u44 44) u80 80) u108 108)⟩,⟨Z1416,(R u124 Z2988 124),(R (R Z5046 u107 107) u127 127),(R Z7635 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7677 u24 24) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u124 Z1457 124),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z5121 u107 107)⟩,⟨Z459,(R (R Z1817 u103 103) u107 107),Z3741,(R Z5468 u112 112)⟩,⟨Z920,(R (R (R Z2183 u105 105) u108 108) u110 110),Z4332,(R (R Z5846 u112 112) u127 127)⟩,⟨(R (R u87 (R Z1198 u71 71) 87) u95 95),(R u113 Z2614 113),Z4941,(R (R Z7429 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7741 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1501 29),Z3352,Z5150⟩,⟨Z501,Z1860,Z3854,(R Z5602 u107 107)⟩,⟨Z992,(R u62 (R u45 Z2332 45) 62),(R Z4468 u127 127),(R (R (R Z6822 u24 24) u44 44) u108 108)⟩,⟨(R u93 Z1293 93),(R u62 (R u56 Z2749 56) 62),Z4980,(R Z7489 u24 24)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z7797 u44 44) u108 108),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u29 Z1554 29),Z3531,(R Z5357 u107 107)⟩,⟨Z576,Z1962,Z3886,(R Z5662 u127 127)⟩,⟨Z1025,(R u113 Z2509 113),(R Z4536 u112 112),(R Z6941 u80 80)⟩,⟨Z1356,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z5011 u127 127),(R Z7556 u64 64)⟩⟩,⟨⟨(R u72 Z288 72),(R u49 (R u1 Z1678 1) 49),Z3672,Z5434⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R u56 (R u39 Z2033 39) 56),Z4148,(R Z5720 u112 112)⟩,⟨Z1101,(R u113 Z2552 113),(R Z4656 u112 112),(R Z7229 u24 24)⟩,⟨Z1425,Z3016,Z5081,(R Z7646 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7656 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u124 Z1443 124),(R u124 Z3080 124),Z5091⟩,⟨(R (R (R Z321 u8 8) u15 15) u23 23),Z1735,Z3707,Z5443⟩,⟨Z796,(R u72 Z2069 72),(R Z4169 u112 112),(R (R Z5738 u107 107) u112 112)⟩,⟨(R Z1121 u24 24),(R u113 Z2558 113),(R (R Z4708 u112 112) u127 127),(R (R Z7265 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7690 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1470 29),(R (R (R Z3232 u47 47) u61 61) u64 64),Z5129⟩,⟨Z478,Z1824,Z3761,(R Z5493 u127 127)⟩,⟨Z932,Z2203,(R Z4351 u112 112),(R (R Z6601 u44 44) u108 108)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R u56 Z2647 56),(R Z4951 u127 127),(R (R (R Z7446 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z7751 u44 44) u108 108),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u29 Z1506 29),Z3455,(R Z5164 u127 127)⟩,⟨Z506,(R u45 (R u39 Z1873 39) 45),Z3874,Z5618⟩,⟨Z1003,(R u62 (R u45 Z2337 45) 62),(R Z4495 u112 112),(R Z6847 u64 64)⟩,⟨Z1328,(R Z2783 u120 120),(R Z4990 u127 127),(R Z7506 u24 24)⟩⟩,⟨⟨⟨Z247,(R Z7811 u64 64),Z247,Z247⟩,(R (R Z1628 u24 24) u64 64),Z3589,(R Z5372 u127 127)⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z1974 u101 101) u110 110),Z4088,(R Z5679 u127 127)⟩,⟨Z1036,(R u113 Z2515 113),(R Z4588 u127 127),(R (R (R Z7021 u44 44) u64 64) u108 108)⟩,⟨(R Z1383 u11 11),(R u62 Z2964 62),Z5022,(R Z7587 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7665 u24 24),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u124 Z1449 124),(R u124 Z3091 124),(R Z5096 u107 107)⟩,⟨(R u72 Z398 72),Z1761,Z3718,(R Z5453 u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2145,(R Z4188 u127 127),(R Z5769 u112 112)⟩,⟨Z1143,(R u49 Z2590 49),Z4910,(R (R Z7399 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7722 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1477 29),(R (R (R (R Z3314 u112 112) u120 120) u126 126) u127 127),(R Z5137 u127 127)⟩,⟨Z491,Z1834,Z3765,Z5587⟩,⟨Z960,(R u45 Z2298 45),Z4428,Z6801⟩,⟨(R u72 Z1241 72),(R Z2677 u120 120),Z4956,(R Z7464 u80 80)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z7769 u44 44) u108 108),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u62 (R u29 Z1510 29) 62),Z3489,(R (R Z5178 u107 107) u112 112)⟩,⟨(R u79 (R u75 Z539 75) 79),Z1943,Z3878,(R (R Z5642 u107 107) u127 127)⟩,⟨(R Z1011 u24 24),(R (R (R Z2458 u44 44) u47 47) u64 64),Z4515,(R (R Z6865 u44 44) u108 108)⟩,⟨Z1343,Z2787,(R Z4996 u107 107),(R Z7521 u64 64)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u72 Z275 72),(R u72 Z275 72)⟩,(R (R Z1632 u24 24) u64 64),Z3617,(R Z5385 u112 112)⟩,⟨Z694,(R u39 Z1984 39),(R Z4119 u127 127),(R (R Z5701 u112 112) u127 127)⟩,⟨Z1042,(R u113 Z2521 113),(R Z4602 u112 112),(R Z7091 u71 71)⟩,⟨Z1413,(R u124 Z2976 124),(R Z5036 u107 107),Z7618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u124 Z1454 124),(R u124 (R Z3102 u108 108) 124),Z5116⟩,⟨(R (R u72 (R Z403 u71 71) 72) u80 80),(R (R Z1812 u103 103) u107 107),Z3735,(R Z5458 u107 107)⟩,⟨Z894,(R Z2158 u44 44),Z4319,(R Z5801 u127 127)⟩,⟨Z1147,(R u113 Z2605 113),(R Z4916 u112 112),(R (R Z7423 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7731 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1493 93),Z3335,(R Z5142 u107 107)⟩,⟨Z498,Z1854,Z3830,Z5598⟩,⟨Z986,(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z4447 u107 107),(R Z6817 u64 64)⟩,⟨(R u93 Z1281 93),(R u62 (R u56 Z2736 56) 62),(R Z4961 u112 112),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z7780 u44 44) u108 108),(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 Z1531 93),Z3500,(R Z5347 u112 112)⟩,⟨(R u79 (R u75 Z555 75) 79),Z1948,Z3882,Z5656⟩,⟨Z1022,(R u113 Z2506 113),(R Z4531 u107 107),(R Z6877 u64 64)⟩,⟨Z1352,(R u56 Z2846 56),Z5005,(R (R Z7548 u44 44) u108 108)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z1657 u80 80) u95 95),Z3632,(R (R Z5411 u112 112) u127 127)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R u39 Z1998 39) u47 47),Z4140,(R Z5716 u127 127)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R u49 Z2532 49),(R Z4620 u127 127),(R Z7197 u80 80)⟩,⟨Z1418,(R Z2997 u126 126),(R (R Z5050 u112 112) u127 127),(R (R (R Z7636 u24 24) u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7678 u24 24),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u124 Z1458 124),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5122 u112 112)⟩,⟨Z470,Z1818,Z3756,(R Z5475 u107 107)⟩,⟨Z923,(R (R (R Z2184 u105 105) u108 108) u110 110),Z4336,(R (R Z6001 u44 44) u108 108)⟩,⟨(R (R u87 (R Z1199 u71 71) 87) u95 95),(R u113 Z2615 113),Z4942,(R (R Z7431 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7747 u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1502 29),Z3372,(R Z5152 u112 112)⟩,⟨Z502,(R Z1865 u108 108),Z3861,(R Z5603 u112 112)⟩,⟨Z993,(R u45 Z2333 45),Z4472,(R Z6823 u24 24)⟩,⟨Z1307,(R u56 Z2750 56),Z4982,Z7496⟩⟩,⟨⟨⟨Z187,(R (R Z7798 u44 44) u108 108),Z187,Z187⟩,(R u29 Z1557 29),Z3564,(R Z5358 u112 112)⟩,⟨Z577,Z1963,Z4052,(R Z5667 u112 112)⟩,⟨Z1028,(R u113 Z2511 113),(R Z4551 u127 127),(R Z6971 u24 24)⟩,⟨Z1357,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z5012,(R Z7560 u64 64)⟩⟩,⟨⟨(R u72 Z289 72),(R u49 (R u1 Z1679 1) 49),Z3674,Z5436⟩,⟨(R (R Z722 u77 77) u110 110),(R u56 (R u39 Z2036 39) 56),Z4152,(R Z5724 u127 127)⟩,⟨Z1114,(R u113 Z2554 113),(R Z4671 u127 127),(R Z7230 u24 24)⟩,⟨Z1427,Z3018,(R Z5083 u112 112),(R Z7652 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7659 u24 24) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1444,(R u124 Z3083 124),Z5092⟩,⟨(R u72 Z391 72),Z1749,Z3708,Z5445⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z4171 u112 112),(R (R Z5742 u107 107) u127 127)⟩,⟨Z1128,(R u49 Z2579 49),Z4906,(R (R (R Z7277 u44 44) u64 64) u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7696 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1473 29),(R (R (R Z3234 u47 47) u61 61) u64 64),Z5131⟩,⟨Z486,Z1825,Z3762,(R (R Z5494 u107 107) u112 112)⟩,⟨Z933,(R (R Z2210 u44 44) u47 47),(R Z4352 u112 112),(R (R Z6629 u44 44) u108 108)⟩,⟨(R u87 Z1232 87),(R u124 Z2668 124),Z4953,(R Z7453 u80 80)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z7752 u44 44) u108 108),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u62 (R u29 Z1507 29) 62),Z3456,(R Z5172 u107 107)⟩,⟨Z507,Z1924,Z3875,(R Z5620 u112 112)⟩,⟨Z1004,(R u45 Z2338 45),(R Z4496 u112 112),(R (R Z6849 u44 44) u108 108)⟩,⟨Z1330,(R (R Z2784 u120 120) u126 126),Z4991,(R Z7507 u24 24)⟩⟩,⟨⟨⟨Z267,(R Z7814 u64 64),Z267,Z267⟩,(R Z1629 u64 64),Z3596,Z5375⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z1975 u101 101) u110 110),(R Z4099 u107 107),(R Z5687 u107 107)⟩,⟨Z1037,(R u113 Z2516 113),Z4595,(R (R Z7074 u71 71) u80 80)⟩,⟨(R Z1386 u11 11),(R u62 Z2965 62),(R Z5023 u107 107),(R (R Z7590 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7666 u24 24) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1450,(R u124 Z3093 124),(R Z5097 u112 112)⟩,⟨(R (R u72 (R Z400 u71 71) 72) u80 80),Z1762,Z3719,Z5454⟩,⟨(R u113 (R u65 Z875 65) 113),Z2146,Z4276,(R (R Z5774 u107 107) u112 112)⟩,⟨Z1144,(R u113 Z2602 113),Z4911,(R (R (R Z7404 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7724,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u29 Z1483 29) u61 61),Z3318,Z5138⟩,⟨Z492,Z1845,Z3826,Z5591⟩,⟨(R u87 Z967 87),(R u45 Z2299 45),Z4432,(R Z6805 u64 64)⟩,⟨(R u72 Z1244 72),(R u113 Z2708 113),Z4957,(R (R (R Z7468 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z7775 u64 64),(R u72 Z174 72),(R u72 Z174 72)⟩,(R u93 Z1527 93),Z3491,(R (R Z5182 u107 107) u127 127)⟩,⟨(R u79 (R u75 Z543 75) 79),Z1945,Z3879,(R (R Z5646 u112 112) u127 127)⟩,⟨Z1017,(R (R Z2459 u47 47) u64 64),Z4516,(R (R (R Z6868 u44 44) u64 64) u108 108)⟩,⟨Z1344,(R u56 Z2792 56),(R Z4997 u112 112),(R (R Z7524 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u72 Z276 72),(R u72 Z276 72)⟩,(R (R Z1653 u80 80) u95 95),Z3618,(R Z5389 u127 127)⟩,⟨Z695,(R u39 Z1987 39),(R Z4120 u127 127),Z5708⟩,⟨(R u29 Z1050 29),Z2522,(R Z4603 u112 112),(R (R (R Z7117 u24 24) u64 64) u71 71)⟩,⟨Z1414,(R u124 Z2986 124),(R Z5041 u127 127),(R Z7622 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u124 Z1455 124),(R u124 (R Z3103 u108 108) 124),Z5118⟩,⟨(R (R u72 (R Z404 u71 71) 72) u80 80),(R (R Z1813 u103 103) u107 107),Z3737,(R Z5459 u112 112)⟩,⟨Z907,(R Z2159 u44 44),Z4320,(R (R Z5802 u107 107) u112 112)⟩,⟨(R u87 Z1181 87),(R u113 Z2612 113),(R Z4920 u127 127),(R (R Z7425 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7734 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3337,(R Z5143 u112 112)⟩,⟨Z499,Z1856,Z3842,Z5599⟩,⟨Z989,(R u45 Z2330 45),(R Z4451 u112 112),(R Z6819 u24 24)⟩,⟨(R u93 Z1286 93),(R u62 (R u56 Z2745 56) 62),(R Z4965 u127 127),(R (R Z7482 u64 64) u80 80)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u93 Z1532 93),Z3512,(R Z5351 u127 127)⟩,⟨(R (R u75 Z562 75) u107 107),Z1949,Z3883,(R Z5657 u107 107)⟩,⟨Z1023,(R u113 Z2507 113),(R Z4532 u107 107),(R Z6905 u24 24)⟩,⟨Z1354,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z5006 u107 107),(R (R (R Z7551 u44 44) u64 64) u108 108)⟩⟩,⟨⟨(R u72 Z286 72),(R u49 (R u1 Z1669 1) 49),Z3639,Z5431⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z2030,Z4143,Z5718⟩,⟨(R u93 (R u87 Z1083 87) 93),(R u113 Z2549 113),(R Z4651 u107 107),(R Z7203 u24 24)⟩,⟨Z1419,Z2999,Z5077,(R Z7643 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7681 u24 24) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u124 Z1459 124),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z5126 u127 127)⟩,⟨Z471,Z1819,Z3758,(R Z5476 u112 112)⟩,⟨Z927,(R (R (R Z2185 u105 105) u108 108) u110 110),Z4343,(R (R (R Z6321 u44 44) u80 80) u108 108)⟩,⟨(R (R u87 (R Z1200 u71 71) 87) u95 95),(R u113 Z2616 113),Z4943,(R (R (R Z7437 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z7748 u44 44) u108 108),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u29 Z1503 29),Z3375,Z5158⟩,⟨Z503,(R Z1866 u108 108),Z3866,(R Z5607 u127 127)⟩,⟨Z997,(R u45 Z2334 45),Z4476,(R (R Z6828 u24 24) u64 64)⟩,⟨Z1321,(R u62 Z2754 62),Z4984,(R Z7500 u64 64)⟩⟩,⟨⟨⟨Z191,(R (R Z7799 u44 44) u108 108),Z191,Z191⟩,(R u29 Z1566 29),Z3566,Z5364⟩,⟨Z582,(R (R Z1971 u101 101) u110 110),Z4064,Z5673⟩,⟨Z1031,(R u113 Z2512 113),(R Z4552 u127 127),(R Z6973 u24 24)⟩,⟨Z1359,(R u113 Z2928 113),Z5014,(R Z7563 u64 64)⟩⟩,⟨⟨Z291,(R u113 (R u65 Z1695 65) 113),Z3675,(R Z5437 u107 107)⟩,⟨Z789,(R u56 (R u39 Z2038 39) 56),Z4156,(R Z5732 u107 107)⟩,⟨(R Z1117 u24 24),(R u113 Z2555 113),(R (R Z4675 u107 107) u112 112),(R Z7233 u24 24)⟩,⟨Z1430,(R u124 Z3029 124),(R Z5087 u127 127),(R (R (R Z7653 u24 24) u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7662 u24 24),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u124 Z1446 124),(R u124 Z3087 124),Z5093⟩,⟨(R u72 Z392 72),Z1756,Z3710,Z5447⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2084 45),(R Z4172 u112 112),(R (R Z5746 u112 112) u127 127)⟩,⟨Z1139,(R u49 Z2588 49),Z4908,Z7284⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7698 u44 44) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1474 29),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5132 u107 107)⟩,⟨Z488,Z1828,Z3763,(R (R Z5498 u107 107) u127 127)⟩,⟨Z934,(R (R (R Z2211 u11 11) u44 44) u47 47),(R Z4368 u127 127),(R (R (R Z6786 u44 44) u80 80) u108 108)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R u124 Z2669 124),Z4954,(R (R (R Z7454 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1508 29),Z3458,(R Z5173 u112 112)⟩,⟨Z509,Z1936,Z3876,(R Z5632 u107 107)⟩,⟨Z1005,(R u62 (R u45 Z2339 45) 62),(R Z4512 u127 127),(R Z6855 u64 64)⟩,⟨Z1335,(R Z2785 u126 126),Z4992,(R (R Z7511 u24 24) u64 64)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z269 u8 8),(R Z269 u8 8)⟩,(R (R Z1630 u24 24) u64 64),Z3614,(R Z5377 u112 112)⟩,⟨Z671,(R u39 Z1978 39),(R Z4103 u112 112),(R Z5692 u127 127)⟩,⟨Z1038,(R u113 Z2517 113),Z4596,(R (R (R Z7088 u44 44) u71 71) u108 108)⟩,⟨(R u75 Z1394 75),(R Z2970 u60 60),(R Z5024 u112 112),(R (R Z7598 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1451,(R u124 Z3096 124),(R Z5101 u127 127)⟩,⟨(R (R u72 (R Z401 u71 71) 72) u80 80),Z1763,Z3722,Z5455⟩,⟨(R u113 (R u65 Z876 65) 113),Z2156,Z4288,(R (R Z5782 u112 112) u127 127)⟩,⟨Z1145,(R u113 Z2603 113),Z4912,(R Z7408 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7726 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1485 93),Z3331,Z5139⟩,⟨Z496,Z1847,Z3827,(R Z5593 u112 112)⟩,⟨(R u87 Z968 87),(R u45 Z2301 45),Z4435,(R Z6806 u24 24)⟩,⟨Z1254,(R u113 Z2714 113),Z4959,(R (R (R Z7471 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z7776 u44 44) u108 108),(R u72 Z178 72),(R u72 Z178 72)⟩,(R u93 Z1528 93),Z3495,(R (R Z5186 u112 112) u127 127)⟩,⟨(R u79 (R u75 Z544 75) 79),Z1946,Z3880,Z5653⟩,⟨Z1018,(R (R (R Z2460 u44 44) u47 47) u64 64),Z4520,Z6869⟩,⟨Z1347,(R u56 (R u39 Z2795 39) 56),Z5002,(R (R Z7532 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z7836 u64 64),(R u72 Z277 72),(R u72 Z277 72)⟩,(R (R Z1655 u80 80) u95 95),Z3619,(R (R Z5403 u107 107) u112 112)⟩,⟨Z696,(R u39 Z1989 39),Z4128,Z5710⟩,⟨(R u29 Z1051 29),(R u49 Z2526 49),(R Z4604 u112 112),(R (R (R (R Z7157 u44 44) u64 64) u71 71) u108 108)⟩,⟨Z1415,(R u124 Z2987 124),(R (R Z5042 u107 107) u112 112),(R Z7626 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1456,(R u124 (R Z3104 u108 108) 124),Z5120⟩,⟨(R u75 (R u65 Z434 65) 75),(R Z1814 u103 103),Z3739,(R Z5463 u127 127)⟩,⟨Z908,Z2182,Z4328,(R (R Z5810 u112 112) u127 127)⟩,⟨(R (R u87 (R Z1195 u71 71) 87) u95 95),(R u113 Z2613 113),Z4940,(R (R Z7426 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7740 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1500,Z3339,(R Z5147 u127 127)⟩,⟨Z500,Z1857,Z3845,Z5601⟩,⟨Z991,(R u45 Z2331 45),(R Z4452 u112 112),(R Z6820 u24 24)⟩,⟨(R u93 Z1287 93),(R u62 (R u56 Z2748 56) 62),Z4979,(R (R Z7485 u64 64) u80 80)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z7786 u64 64),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u93 Z1534 93),Z3528,Z5353⟩,⟨Z565,Z1950,Z3885,(R Z5658 u112 112)⟩,⟨Z1024,(R u113 Z2508 113),(R Z4535 u112 112),(R (R Z6934 u24 24) u80 80)⟩,⟨Z1355,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z5007 u112 112),Z7552⟩⟩,⟨⟨(R u72 Z287 72),(R u49 (R u1 Z1675 1) 49),Z3671,Z5432⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R u39 Z2032 39),Z4144,(R Z5719 u107 107)⟩,⟨Z1095,(R u113 Z2551 113),(R Z4655 u112 112),(R Z7227 u24 24)⟩,⟨Z1424,Z3011,Z5078,(R (R (R Z7645 u24 24) u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7684 u24 24) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1460,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z5127⟩,⟨Z472,Z1821,Z3759,(R Z5480 u127 127)⟩,⟨Z930,(R (R Z2186 u105 105) u108 108),(R Z4347 u107 107),(R (R Z6541 u44 44) u108 108)⟩,⟨(R u87 Z1228 87),(R u113 Z2617 113),(R Z4946 u107 107),(R (R Z7443 u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7749 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u62 (R u29 Z1504 29) 62),Z3384,(R Z5159 u107 107)⟩,⟨Z504,(R Z1868 u108 108),Z3868,(R Z5612 u112 112)⟩,⟨Z998,(R u62 (R u45 Z2335 45) 62),Z4480,(R Z6838 u64 64)⟩,⟨Z1322,(R (R Z2781 u120 120) u126 126),(R Z4985 u107 107),(R Z7503 u24 24)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1606,Z3570,Z5366⟩,⟨(R u75 Z593 75),(R (R Z1972 u101 101) u110 110),Z4080,(R Z5674 u107 107)⟩,⟨Z1034,(R u113 Z2513 113),Z4564,(R Z6980 u24 24)⟩,⟨Z1360,Z2946,(R Z5016 u112 112),(R (R (R Z7571 u24 24) u44 44) u108 108)⟩⟩,⟨⟨Z293,(R u113 (R u65 Z1701 65) 113),Z3677,(R Z5438 u112 112)⟩,⟨Z790,(R u56 Z2044 56),Z4164,(R Z5733 u112 112)⟩,⟨(R Z1118 u24 24),(R u113 Z2556 113),(R (R Z4692 u107 107) u127 127),(R Z7236 u24 24)⟩,⟨Z1440,(R u124 Z3034 124),Z5089,(R Z7654 u24 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14505 ok14505)
