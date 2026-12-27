import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s17913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9002839845076273135624) (lf 57349) (lf 57349)) (node (lf 93696104730989123407855638) (lf 9003074065242245660740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274535) (lf 3539327)) (node (node (lf 2885804043) (lf 1153011674090078222) (lf 2885804043) (lf 2885804043)) (lf 97926681079912863791333380) (lf 16175177961) (lf 100065759117336)) (node (node (lf 119307280507029) (lf 972878684648570902) (lf 119307280507029) (lf 119307280507029)) (lf 1958031) (lf 141304224686273) (lf 112163071557696)) (node (node (lf 15637880969) (lf 1062968270456193062) (lf 15637880969) (lf 15637880969)) (lf 16980386013) (lf 3522881) (lf 9298059838636526469184))) (node (node (node (lf 872488965) (lf 1062968268442927112) (lf 872488965) (lf 872488965)) (node (lf 101717107974297) (lf 1153052359779008582) (lf 101717107974297) (lf 101717107974297)) (lf 1908841) (lf 1335380)) (node (node (lf 1215997189164187654) (lf 1153030365788028942) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 57729259986953) (lf 1135041812513980596) (lf 112160655638556)) (node (node (lf 10537312397) (lf 1153052356557783062) (lf 10537312397) (lf 10537312397)) (lf 12544200348022960848916) (lf 3547567) (lf 131955086458956)) (node (node (lf 1433647) (lf 972885283463266352) (lf 1433647) (lf 1433647)) (lf 193520556818524) (lf 3490125) (lf 972854494452875272))) (node (node (node (lf 13221666949) (lf 8707538819708075819020) (lf 13221666949) (lf 13221666949)) (node (lf 1417373) (lf 140753998905462) (lf 1417373) (lf 1417373)) (lf 8855504637150434525356) (lf 783720904101576748)) (node (node (lf 99516071190675) (lf 972859992816402452) (lf 99516071190675) (lf 99516071190675)) (lf 119310502109321) (lf 1144050110474928310) (lf 131952938975276)) (node (node (lf 10773348927599370608674) (lf 1153029267752779812) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 135804116164759) (lf 3178789) (lf 139654083887216)) (node (node (lf 62125695688749) (lf 1153056756349190192) (lf 62125695688749) (lf 62125695688749)) (lf 1876131) (lf 3309929) (lf 7231790284410349322248))) (node (node (node (lf 10134610055) (lf 8781713105571002810380) (lf 10134610055) (lf 10134610055)) (lf 12953526449) (lf 1974385) (lf 1135006073083625524)) (node (node (lf 118209782161559) (lf 1153030366190682132) (lf 118209782161559) (lf 118209782161559)) (lf 13758980293) (lf 1711436586065690716) (lf 112162266251316)) (node (node (lf 11208532105) (lf 1153055656032239652) (lf 11208532105) (lf 11208532105)) (lf 12765696389844770111562) (lf 3244337) (lf 9372080991117006307372)) (node (node (lf 1482805) (lf 1153051259327840312) (lf 1482805) (lf 1482805)) (lf 7315693637) (lf 3473785) (lf 972867688592605192)))) (node (node (node (node (lf 1204357) (lf 8707745983091911983112) (lf 1204357) (lf 1204357)) (node (lf 135252279746710) (lf 1153055658179723332) (lf 135252279746710) (lf 135252279746710)) (lf 7986798663) (lf 10469531676)) (node (node (lf 42334217805837) (lf 8707610878401625505806) (lf 42334217805837) (lf 42334217805837)) (lf 918844288368394372) (lf 17248952497) (lf 10201235480)) (node (node (lf 101715094446217) (lf 8707745990788493377558) (lf 101715094446217) (lf 101715094446217)) (lf 1843405) (lf 1157564759124345024) (lf 131954281152576)) (node (node (lf 1044936280432230536) (lf 140751985229862) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8523620447) (lf 3342661) (lf 1135012667535818816))) (node (node (node (lf 2483134469) (lf 140751984984072) (lf 2483134469) (lf 2483134469)) (node (lf 106115288703129) (lf 1071984269159415912) (lf 106115288703129) (lf 106115288703129)) (lf 16175145189) (lf 15033172035)) (node (node (lf 1543675923) (lf 1098997065864609806) (lf 1543675923) (lf 1543675923)) (lf 1477237857281671176) (lf 138554908639412) (lf 131951865233436)) (node (node (lf 237593) (lf 972868789983297572) (lf 237593) (lf 237593)) (lf 65426780905495) (lf 3293449) (lf 15033172052)) (node (node (lf 25841409253391) (lf 1044953872617766960) (lf 25841409253391) (lf 25841409253391)) (lf 17248821469) (lf 3539285) (lf 6051171642093026263048))) (node (node (node (lf 1543577607) (lf 972874285930905612) (lf 1543577607) (lf 1543577607)) (node (lf 4362592303) (lf 1153056760107286632) (lf 4362592303) (lf 4362592303)) (lf 1957999) (lf 918828892922937388)) (node (node (lf 810733705035423890) (lf 9002749779680795328532) (lf 810733705035423890) (lf 810733705035423890)) (lf 15638012041) (lf 7852597305) (lf 100067235512366)) (node (node (lf 8412526040113556504708) (lf 9002902910864219226148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8191327264458147414166) (lf 3309861) (lf 7527055302971760164908)) (node (node (lf 11216124835161333678124) (lf 972886383511781432) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1892515) (lf 3211631) (lf 8781316786604770230280))) (node (node (node (lf 13356032135) (lf 1153055654421626892) (lf 13356032135) (lf 13356032135)) (lf 140750441873584) (lf 62129722695729) (lf 1080971125838446656)) (node (node (lf 1253401) (lf 1153049057888632852) (lf 1253401) (lf 1253401)) (lf 15906611405) (lf 2089087) (lf 131953475846196)) (node (node (lf 15637815463) (lf 1153022670817132582) (lf 15637815463) (lf 15637815463)) (lf 1728715) (lf 3408183) (lf 8264961099116549947444)) (node (node (lf 64325255864341) (lf 1153056756886061112) (lf 64325255864341) (lf 64325255864341)) (lf 6778560549) (lf 3375485) (lf 1153011673687425032)))) (node (node (node (node (lf 1597575) (lf 1153029265873731592) (lf 1597575) (lf 1597575)) (node (lf 3825655861) (lf 1071975471858434118) (lf 3825655861) (lf 3825655861)) (lf 16577798375) (lf 11678277678)) (node (node (lf 112710479093899) (lf 972878684111699982) (lf 112710479093899) (lf 112710479093899)) (lf 1630279) (lf 2007157) (lf 138548666662936)) (node (node (lf 972861642219094152) (lf 1153030366324899862) (lf 972861642219094152) (lf 972861642219094152)) (lf 15101173961) (lf 3162371) (lf 13422461000)) (node (node (lf 26941055131685) (lf 1153051258119880742) (lf 26941055131685) (lf 26941055131685)) (lf 1040479) (lf 3342663) (lf 9372026958916594040896))) (node (node (node (lf 4630814725) (lf 1153051256106614792) (lf 4630814725) (lf 4630814725)) (node (lf 1414197357364789290) (lf 1071986468182671468) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 16040960235) (lf 16107724912)) (node (node (lf 115458788458643) (lf 1153049057485979662) (lf 115458788458643) (lf 115458788458643)) (lf 15638012103) (lf 7986667575) (lf 98967589650476)) (node (node (lf 794649) (lf 1153018272636338212) (lf 794649) (lf 794649)) (lf 119311441748119) (lf 3162383) (lf 123159664394326)) (node (node (lf 131403519221927) (lf 1108004267401068592) (lf 131403519221927) (lf 131403519221927)) (lf 876645) (lf 3440987) (lf 972855593964519432))) (node (node (node (lf 4764852231) (lf 8707691942095406694412) (lf 4764852231) (lf 4764852231)) (node (lf 516151) (lf 9076897092324469669996) (lf 516151) (lf 516151)) (lf 13503584177088541573166) (lf 1080971124496269356)) (node (node (lf 1237015) (lf 1153018271562596372) (lf 1237015) (lf 1237015)) (lf 13758980235) (lf 206716105719864) (lf 11677630510)) (node (node (lf 10847144907794593103878) (lf 1071975469576732708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123709622509721) (lf 3227943) (lf 8855247897879028072492)) (node (node (lf 106114751783085) (lf 1062968271664152632) (lf 106114751783085) (lf 106114751783085)) (lf 1990851) (lf 3375473) (lf 7231799291609604079624))) (node (node (node (lf 9740205143286557491204) (lf 8707538820807587446798) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 680003) (lf 1657386792527921200) (lf 123151745450051)) (node (node (lf 1677910025) (lf 1153055654958497812) (lf 1677910025) (lf 1677910025)) (lf 1663175) (lf 1153061708850118878) (lf 112162400469046)) (node (node (lf 11879620745) (lf 8781532975879558823974) (lf 11879620745) (lf 11879620745)) (lf 8389402717) (lf 3359035) (lf 8855355988668131672116)) (node (node (lf 16443154581) (lf 1044953873959944260) (lf 16443154581) (lf 16443154581)) (lf 15638241445) (lf 3473789) (lf 9002758780282980319240)))) (node (node (node (node (lf 1335443) (lf 9002902895471056437256) (lf 1335443) (lf 1335443)) (node (lf 3825639449) (lf 1153049061244076102) (lf 3825639449) (lf 3825639449)) (lf 16040911047) (lf 12886237248)) (node (node (lf 918828891447050372) (lf 8781532962685419290638) (lf 918828891447050372) (lf 918828891447050372)) (lf 8486466154191170060422) (lf 7852564533) (lf 98966515908636)) (node (node (lf 972878684850651272) (lf 140751985098774) (lf 972878684850651272) (lf 972878684850651272)) (lf 14430134419) (lf 3350935) (lf 138551887888456)) (node (node (lf 59926403915789) (lf 972878686393401392) (lf 59926403915789) (lf 59926403915789)) (lf 1827031) (lf 3457353) (lf 1135030259721961556))) (node (node (node (lf 13221568645) (lf 1153055654153191432) (lf 13221568645) (lf 13221568645)) (node (lf 2072769) (lf 1108016364713328750) (lf 2072769) (lf 2072769)) (lf 68726792233005) (lf 774708756306296856)) (node (node (lf 46731190542357) (lf 1153051256509267982) (lf 46731190542357) (lf 46731190542357)) (lf 128106595147913) (lf 1144050111280365782) (lf 112161729380396)) (node (node (lf 1351843) (lf 1153022670682914852) (lf 1351843) (lf 1351843)) (lf 119311441649815) (lf 3391773) (lf 131956428636256)) (node (node (lf 1071953480082833550) (lf 1153051258790969392) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1892581) (lf 3514795) (lf 9076437670186895654920))) (node (node (node (lf 9597689991) (lf 1044953870201847820) (lf 9597689991) (lf 9597689991)) (node (lf 1581121) (lf 1153055660998295662) (lf 1581121) (lf 1581121)) (lf 16175194287) (lf 819750800632234030)) (node (node (lf 100615582834835) (lf 972885281584218132) (lf 100615582834835) (lf 100615582834835)) (lf 59928551710733) (lf 2072701) (lf 138550143057966)) (node (node (lf 15503581351) (lf 9003074047650059616292) (lf 15503581351) (lf 15503581351)) (lf 119311374549144) (lf 3375405) (lf 9298023798844391161900)) (node (node (lf 16174686381) (lf 9003056044246666379320) (lf 16174686381) (lf 16174686381)) (lf 7315726437) (lf 3482023) (lf 1153003977105915912))) (node (node (node (lf 10268778629) (lf 7231862345302922264590) (lf 10268778629) (lf 10268778629)) (lf 1728707) (lf 17248952559) (lf 85772107743256)) (node (node (lf 3825410069) (lf 972868789043773462) (lf 3825410069) (lf 3825410069)) (lf 1958087) (lf 141304359002337) (lf 131953610063926)) (node (node (lf 15637717129) (lf 8707755006783841157158) (lf 15637717129) (lf 15637717129)) (lf 8389369933) (lf 3350935) (lf 9298239976024551850036)) (node (node (lf 31339772698647) (lf 1108004268743245892) (lf 31339772698647) (lf 31339772698647)) (lf 16443547813) (lf 3383707) (lf 1153018270757289992))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1153022668803866632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107859607) (lf 9076861041537218084932) (lf 101717107859607) (lf 101717107859607)) (lf 7986864231) (lf 10939990040)) (node (node (lf 9597722763) (lf 7231871352502177021966) (lf 9597722763) (lf 9597722763)) (lf 97926681115941660810297348) (lf 17248952557) (lf 105563317338136)) (node (node (lf 101715094462601) (lf 8781478923887937257494) (lf 101715094462601) (lf 101715094462601)) (lf 16040681671) (lf 141304224555201) (lf 12885590080)) (node (node (lf 828759099600830600) (lf 1071975469710950438) (lf 828759099600830600) (lf 828759099600830600)) (lf 15101304989) (lf 3547567) (lf 918839882737614912))) (node (node (node (lf 1409359877) (lf 1071975467697684488) (lf 1409359877) (lf 1409359877)) (node (lf 12953526455) (lf 1153055658313941062) (lf 12953526455) (lf 12953526455)) (lf 7584161865) (lf 1597524)) (node (node (lf 11745222795) (lf 1044953870336065550) (lf 11745222795) (lf 11745222795)) (lf 57729259970569) (lf 138554908754100) (lf 10469670940)) (node (node (lf 120956816359564) (lf 1153056754604359702) (lf 120956816359564) (lf 120956816359564)) (lf 12544308438262509879316) (lf 3178761) (lf 138552156323916)) (node (node (lf 26941189316623) (lf 1153029268558086192) (lf 26941189316623) (lf 26941189316623)) (lf 15101321433) (lf 3391829) (lf 8707493781512778776584))) (node (node (node (lf 13221798021) (lf 972867688861040652) (lf 13221798021) (lf 13221798021)) (node (lf 2072749) (lf 9076861061328427384936) (lf 2072749) (lf 2072749)) (lf 9298240007368015970476) (lf 878297596391964716)) (node (node (lf 99516071190661) (lf 8707538824106122330132) (lf 99516071190661) (lf 99516071190661)) (lf 128106595131529) (lf 7986913385) (lf 138550008840236)) (node (node (lf 10773348923200854310916) (lf 972886382169604132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 135804653068487) (lf 3195173) (lf 139654889193596)) (node (node (lf 62126769446959) (lf 972885284000137272) (lf 62126769446959) (lf 62126769446959)) (lf 1925351) (lf 3195245) (lf 7305577260705321746440))) (node (node (node (lf 13355835527) (lf 9076861010750892507148) (lf 13355835527) (lf 13355835527)) (lf 17248559289) (lf 62129856946281) (lf 864791194952532022)) (node (node (lf 963870386017198226) (lf 1044953870738718740) (lf 963870386017198226) (lf 963870386017198226)) (lf 14832738501) (lf 141304224719069) (lf 12080283700)) (node (node (lf 15637733541) (lf 972874287675736102) (lf 15637733541) (lf 15637733541)) (lf 1827037) (lf 3424565) (lf 7084369475098456277038)) (node (node (lf 31339638579237) (lf 9003083065844430651448) (lf 31339638579237) (lf 31339638579237)) (lf 7315693605) (lf 3539321) (lf 8707601867903835865096)))) (node (node (node (node (lf 1335429) (lf 8781532959386884407304) (lf 1335429) (lf 1335429)) (node (lf 1107986675685179542) (lf 1153056757691367492) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 7986798631) (lf 13087506460)) (node (node (lf 9887652997285959254020) (lf 1153012773601722382) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 8412634141899923931268) (lf 9445818464107210014896) (lf 117657945423896)) (node (node (lf 119307280490633) (lf 9076680872263355498518) (lf 119307280490633) (lf 119307280490633)) (lf 1974477) (lf 1157564759124213952) (lf 138551351017536)) (node (node (lf 1044936280432214152) (lf 8781713119864653971494) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 794719) (lf 3162439) (lf 1144019866924777536))) (node (node (node (lf 4630618117) (lf 1153049057083326472) (lf 4630618117) (lf 4630618117)) (node (lf 12416622745) (lf 1099005866923688040) (lf 12416622745) (lf 12416622745)) (lf 15638241481) (lf 15033983072)) (node (node (lf 10134659219) (lf 1108004265119367182) (lf 10134659219) (lf 10134659219)) (lf 13490512069) (lf 2023543) (lf 138548935098396)) (node (node (lf 532509) (lf 1153012775078117412) (lf 532509) (lf 532509)) (lf 12618104422856248672278) (lf 3326217) (lf 16107044948)) (node (node (lf 34637770711055) (lf 1062968271127281712) (lf 34637770711055) (lf 34637770711055)) (lf 17248821465) (lf 3359063) (lf 6124958618387998687240))) (node (node (node (lf 2617319431) (lf 9002803818478277361676) (lf 2617319431) (lf 2617319431)) (node (lf 532543) (lf 9003083094431732973676) (lf 532543) (lf 532543)) (lf 69826572574823) (lf 918841537910636588)) (node (node (lf 810731505810817156) (lf 1153011674492731412) (lf 810731505810817156) (lf 810731505810817156)) (lf 128107668906121) (lf 206716105818216) (lf 105564793733166)) (node (node (lf 1368103) (lf 1153030367264423972) (lf 1368103) (lf 1368103)) (lf 9076798002144061571222) (lf 3326245) (lf 8855220876281263800364)) (node (node (lf 1369155862660497452) (lf 9002902921859335503928) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1990891) (lf 3244399) (lf 1153002877594271752))) (node (node (node (lf 1122313) (lf 6124994650483552600078) (lf 1122313) (lf 1122313)) (lf 565315) (lf 1657386792662171752) (lf 1144019869408149568)) (node (node (lf 1677910037) (lf 9003074038853966594068) (lf 1677910037) (lf 1677910037)) (lf 14832738445) (lf 14093884496544902398014) (lf 138550545711156)) (node (node (lf 12416508041) (lf 7305793449980110340134) (lf 12416508041) (lf 12416508041)) (lf 122060556353738) (lf 3424567) (lf 864790090139303988)) (node (node (lf 64324987297813) (lf 972886384317087812) (lf 64324987297813) (lf 64324987297813)) (lf 15906709733) (lf 3391869) (lf 7231871349203642138632)))) (node (node (node (node (lf 1204363) (lf 972886380290555912) (lf 1204363) (lf 1204363)) (node (lf 4362543159) (lf 1098997069622706246) (lf 4362543159) (lf 4362543159)) (lf 15638257863) (lf 12080930868)) (node (node (lf 112710479093893) (lf 1153022669206519822) (lf 112710479093893) (lf 112710479093893)) (lf 12027736542807803314182) (lf 7852679221) (lf 139648178307096)) (node (node (lf 972878684850667668) (lf 1044953870872936470) (lf 972878684850667668) (lf 972878684850667668)) (lf 16175079629) (lf 3187075) (lf 117661166649416)) (node (node (lf 26941055082509) (lf 1153052357631524902) (lf 26941055082509) (lf 26941055082509)) (lf 15101321431) (lf 3375433) (lf 9372081002112122585152))) (node (node (node (lf 9463472261) (lf 9003083039456151584776) (lf 9463472261) (lf 9463472261)) (node (lf 1581237) (lf 1099008065946943596) (lf 1581237) (lf 1581237)) (lf 68727060930637) (lf 16912769148)) (node (node (lf 1220629) (lf 8781713106670514438158) (lf 1220629) (lf 1220629)) (lf 13490512009) (lf 69826975031351) (lf 100067101294636)) (node (node (lf 794689) (lf 972878685588095012) (lf 794689) (lf 794689)) (lf 122610110881991) (lf 3244303) (lf 131955757547606)) (node (node (lf 96768768655502) (lf 140751985311792) (lf 96768768655502) (lf 96768768655502)) (lf 827459) (lf 3318163) (lf 8707502788712033533960))) (node (node (node (lf 2617434119) (lf 972885281047347212) (lf 2617434119) (lf 2617434119)) (node (lf 8523341879) (lf 1153055660864077932) (lf 8523341879) (lf 8523341879)) (lf 13503584177088541540398) (lf 1135001675037114412)) (node (node (lf 5838675991) (lf 972878684514353172) (lf 5838675991) (lf 5838675991)) (lf 1663115) (lf 206715971502136) (lf 117659421818926)) (node (node (lf 10847144912192639614982) (lf 1098997067341004836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 119311441666201) (lf 3260711) (lf 9297969755648862617644)) (node (node (lf 12953460911) (lf 1071975470918910008) (lf 12953460911) (lf 12953460911)) (lf 1990819) (lf 3408241) (lf 972859992011096072))) (node (node (node (lf 1188989885655097350) (lf 8781325797102559870990) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 1614019) (lf 132507192107185) (lf 138549404860500)) (node (node (lf 3825410071) (lf 7231862349700968775702) (lf 3825410071) (lf 3825410071)) (lf 1958091) (lf 140754603131102) (lf 12214501430)) (node (node (lf 15637815461) (lf 9076680881059448520742) (lf 15637815461) (lf 15637815461)) (lf 6241820749) (lf 3391803) (lf 9298077846437966217268)) (node (node (lf 1098979476296204436) (lf 1062968272469459012) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16443613413) (lf 3506557) (lf 1153012773199069192)))) (node (node (node (node (lf 1597587) (lf 9076689871766028861448) (lf 1597587) (lf 1597587)) (node (lf 4362543129) (lf 9003074066341757288518) (lf 4362543129) (lf 4362543129)) (lf 16040911015) (lf 12885450816)) (node (node (lf 918828892453707914) (lf 1153029266276384782) (lf 918828892453707914) (lf 918828892453707914)) (lf 1646665) (lf 7852433461) (lf 100066027552796)) (node (node (lf 1286173) (lf 8707908120375079010326) (lf 1286173) (lf 1286173)) (lf 1089988771729391762) (lf 3449251) (lf 139651399532616)) (node (node (lf 11068532859376786292748) (lf 8707691961886615994416) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 17114587351) (lf 3391821) (lf 9372081019704308629600))) (node (node (node (lf 10000375941) (lf 1153056753664835592) (lf 10000375941) (lf 10000375941)) (node (lf 1482925) (lf 140753462034542) (lf 1482925) (lf 1482925)) (lf 110016382146554406048989228) (lf 810737553325326360)) (node (node (lf 46732801155093) (lf 1153052356020912142) (lf 46732801155093) (lf 46732801155093)) (lf 14564270277) (lf 1144050111280365750) (lf 11543412780)) (node (node (lf 1368227) (lf 7305793448880598712356) (lf 1368227) (lf 1368227)) (lf 135804250415255) (lf 3490077) (lf 138553498501216)) (node (node (lf 130853629116558) (lf 1153052358302613552) (lf 130853629116558) (lf 130853629116558)) (lf 1925349) (lf 3342691) (lf 1152999579059339272))) (node (node (node (lf 10134560903) (lf 1062968268711362572) (lf 10134560903) (lf 10134560903)) (node (lf 4362592313) (lf 1153056760509939822) (lf 4362592313) (lf 4362592313)) (lf 140203773452463) (lf 864786796906020910)) (node (node (lf 118207768879251) (lf 1153029266679037972) (lf 118207768879251) (lf 118207768879251)) (lf 59928551661581) (lf 14020088513050675347548) (lf 139649654702126)) (node (node (lf 100617059360903) (lf 9076861023945032040484) (lf 100617059360903) (lf 100617059360903)) (lf 1008925627905540248) (lf 3457325) (lf 9371810775139363586092)) (node (node (lf 16174817457) (lf 1153049060304551992) (lf 16174817457) (lf 16174817457)) (lf 7852597349) (lf 3252619) (lf 6125057697579801018376))) (node (node (node (lf 13490135177) (lf 7305649321597894688782) (lf 13490135177) (lf 13490135177)) (lf 1613893) (lf 141303419363505) (lf 94568200896536)) (node (node (lf 31337759285257) (lf 1153012774138593302) (lf 31337759285257) (lf 31337759285257)) (lf 1630351) (lf 141304358904033) (lf 138550679928886)) (node (node (lf 12416589961) (lf 8781541983078813581350) (lf 12416589961) (lf 12416589961)) (lf 6241755165) (lf 3375425) (lf 864791189650931766)) (node (node (lf 65424767508519) (lf 140751985475652) (lf 65424767508519) (lf 65424767508519)) (lf 15369543845) (lf 3408255) (lf 972878683709046792))))) (node (node (node (node (node (lf 1106053) (lf 7305793433487435923464) (lf 1106053) (lf 1106053)) (node (lf 101167352037526) (lf 1153051260133146692) (lf 101167352037526) (lf 101167352037526)) (lf 7449927751) (lf 13087473688)) (node (node (lf 111060205011083) (lf 7305658328797149446158) (lf 111060205011083) (lf 111060205011083)) (lf 97926681115943859833552900) (lf 17248952553) (lf 109961363914776)) (node (node (lf 119307280507017) (lf 1153022669743390742) (lf 119307280507017) (lf 119307280507017)) (lf 16040845511) (lf 141303419248833) (lf 117660629778496)) (node (node (lf 1044936280432230564) (lf 1098997067475222566) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 16980353229) (lf 3178821) (lf 9298077853035035983936))) (node (node (node (lf 2483101701) (lf 1098997065461956616) (lf 2483101701) (lf 2483101701)) (node (lf 106115288719513) (lf 1153056757825585222) (lf 106115288719513) (lf 106115288719513)) (lf 13282160193960349040712) (lf 14362894422)) (node (node (lf 11745222791) (lf 1062968268845580302) (lf 11745222791) (lf 11745222791)) (lf 1477237857281687620) (lf 134706416615604) (lf 117658213859356)) (node (node (lf 188431) (lf 7231871364596804927524) (lf 188431) (lf 188431)) (lf 102762974726246480931749908) (lf 3211529) (lf 139651667968076)) (node (node (lf 61026184060967) (lf 972886382974910512) (lf 61026184060967) (lf 61026184060967)) (lf 17248821471) (lf 3424597) (lf 5460875831733246869512))) (node (node (node (lf 1105927) (lf 9002749775282748817420) (lf 1105927) (lf 1105927)) (node (lf 2072733) (lf 1153051262549065832) (lf 2072733) (lf 2072733)) (lf 9298226494919463764140) (lf 810742501865848876)) (node (node (lf 6641530511650192507012) (lf 1153003977911222292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15638143177) (lf 7986913337) (lf 139649520484396)) (node (node (lf 10773348927598900822020) (lf 8707755005684329529380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 135804116066455) (lf 3227941) (lf 9297933715856727310360)) (node (node (lf 62126769446957) (lf 9002893914660080746552) (lf 62126769446957) (lf 62126769446957)) (lf 1990887) (lf 3244397) (lf 972858892499451912))) (node (node (node (lf 11208417415) (lf 1153051256375050252) (lf 11208417415) (lf 11208417415)) (lf 17248559281) (lf 62129856946225) (lf 1080971125167358006)) (node (node (lf 963870386017198214) (lf 1062968269248233492) (lf 963870386017198214) (lf 963870386017198214)) (lf 15906480325) (lf 17249050869) (lf 117659824472116)) (node (node (lf 12416589991) (lf 1153018272770555942) (lf 12416589991) (lf 12416589991)) (lf 1810643) (lf 3522869) (lf 9371765740242601426990)) (node (node (lf 31339638464533) (lf 1153052358839484472) (lf 31339638464533) (lf 31339638464533)) (lf 7852564549) (lf 3187075) (lf 8781388844198808289288)))) (node (node (node (node (lf 1597573) (lf 9002893888271801679880) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 1044953874094161990) (lf 1515577) (lf 1515577)) (lf 6912794663) (lf 11544059948)) (node (node (lf 9887797112474035109892) (lf 972874286065123342) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1026930679425286276) (lf 16577896691) (lf 123155503644696)) (node (node (lf 119309428007061) (lf 1153029266813255702) (lf 119309428007061) (lf 119309428007061)) (lf 1843401) (lf 1157564758318907584) (lf 139650862661696)) (node (node (lf 3154485291) (lf 9003074048749571244070) (lf 3154485291) (lf 3154485291)) (lf 8523604055) (lf 3211591) (lf 9298167925027583557696))) (node (node (node (lf 2483200005) (lf 9003074032256896827400) (lf 2483200005) (lf 2483200005)) (node (lf 12953526425) (lf 1108013066178445416) (lf 12953526425) (lf 12953526425)) (lf 1080992019110461640) (lf 16107462768)) (node (node (lf 14161191059) (lf 140751985033230) (lf 14161191059) (lf 14161191059)) (lf 128106595147973) (lf 8523800663) (lf 139648446742556)) (node (node (lf 794653) (lf 972874287541518372) (lf 794653) (lf 794653)) (lf 119311441748167) (lf 3178765) (lf 16912449620)) (node (node (lf 61026049777679) (lf 1071975470382039088) (lf 61026049777679) (lf 61026049777679)) (lf 1153045214564942040) (lf 3490135) (lf 7231763262812585050120))) (node (node (node (lf 4764803079) (lf 1153018271025725452) (lf 4764803079) (lf 4764803079)) (node (lf 8523358271) (lf 9076870070726705397868) (lf 8523358271) (lf 8523358271)) (lf 69826572574767) (lf 1008900885470511148)) (node (node (lf 810733704834072708) (lf 972874286467776532) (lf 810733704834072708) (lf 810733704834072708)) (lf 8560262138234951729288) (lf 1693418338862825528) (lf 109962840309806)) (node (node (lf 10846928735012479320070) (lf 1044953871812460580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9076770979996205891734) (lf 3162407) (lf 7527082324569524437036)) (node (node (lf 1369155863667154990) (lf 1153030368606601272) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1925315) (lf 3285391) (lf 6051207670890045292552))) (node (node (node (lf 1188963496369373188) (lf 7231799294908138962958) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 581699) (lf 1657386792662171696) (lf 1080976071694614604)) (node (node (lf 13745439023113) (lf 9076861015148939018260) (lf 13745439023113) (lf 13745439023113)) (lf 15906480269) (lf 14093884496544365527102) (lf 105565330604086)) (node (node (lf 15637880999) (lf 972885282792177702) (lf 15637880999) (lf 15637880999)) (lf 1810525) (lf 3522871) (lf 8265006135112823734324)) (node (node (lf 11363716797751741530148) (lf 8707755023276515573828) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 16443580645) (lf 3416479) (lf 7305658325498614562824)))) (node (node (node (node (lf 1335435) (lf 8707754990291166740488) (lf 1335435) (lf 1335435)) (node (lf 3825655833) (lf 1108004268877463622) (lf 3825655833) (lf 3825655833)) (lf 15638257831) (lf 13087703092)) (node (node (lf 774704907278172292) (lf 972885281181564942) (lf 774704907278172292) (lf 774704907278172292)) (lf 98531217821732469624815622) (lf 8389566549) (lf 94568469331996)) (node (node (lf 7969822186296669536392) (lf 1098997066401480726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 131956429390024) (lf 3195139) (lf 123158724870216)) (node (node (lf 59926672416805) (lf 9076897053841562697766) (lf 59926672416805) (lf 59926672416805)) (lf 1843423) (lf 3408201) (lf 9372026965513663807564))) (node (node (node (lf 10000343173) (lf 9076870015751124008968) (lf 10000343173) (lf 10000343173)) (node (lf 1581229) (lf 1108015265201700972) (lf 1581229) (lf 1581229)) (lf 68727060930605) (lf 16912449603)) (node (node (lf 29139004465171) (lf 9003074035555431710734) (lf 29139004465171) (lf 29139004465171)) (lf 128107668906183) (lf 140204310421687) (lf 105564659515436)) (node (node (lf 303139) (lf 8707691955289546227748) (lf 303139) (lf 303139)) (lf 122610110881943) (lf 3277077) (lf 138552827412566)) (node (node (lf 130853696299174) (lf 9003074054247129382960) (lf 130853696299174) (lf 130853696299174)) (lf 876647) (lf 3408225) (lf 8781289765007005958152))) (node (node (node (lf 4764917767) (lf 972886380558991372) (lf 4764917767) (lf 4764917767)) (node (lf 8523341871) (lf 1153056760375722092) (lf 8523341871) (lf 8523341871)) (lf 17114734831) (lf 1135001672419401772)) (node (node (lf 5838921751) (lf 8707691946493453205524) (lf 5838921751) (lf 5838921751)) (lf 1679437) (lf 1024123) (lf 123156980039726)) (node (node (lf 88859811120685952352403462) (lf 1108004266595762212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 123709622395033) (lf 3309863) (lf 864785692092792876)) (node (node (lf 16174686383) (lf 1098997068683182136) (lf 16174686383) (lf 16174686383)) (lf 8929278100447367282850) (lf 3441009) (lf 8707538817509052563464))) (node (node (node (lf 1188989885655097348) (lf 1153003977508569102) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1630403) (lf 141303419363561) (lf 138546787287107)) (node (node (lf 31337759301641) (lf 972867689532129302) (lf 31337759301641) (lf 31337759301641)) (lf 1663119) (lf 140754603065566) (lf 117659958689846)) (node (node (lf 12416491657) (lf 1153029267886997542) (lf 12416491657) (lf 12416491657)) (lf 8389369941) (lf 3473723) (lf 1008905279020630068)) (node (node (lf 1499191) (lf 1071975471724216388) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 3539325) (lf 972874285662470152)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153030365385375752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11511056563710617616408) (lf 9076861042636729712710) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 16577781959) (lf 13087801408)) (node (node (lf 918828892453707908) (lf 972886380693209102) (lf 918828892453707908) (lf 918828892453707908)) (lf 57729259987013) (lf 68727329169461) (lf 105563585773596)) (node (node (lf 1946329101) (lf 1153049058022850582) (lf 1946329101) (lf 1946329101)) (lf 64327135043605) (lf 3482023) (lf 13690896460)) (node (node (lf 97318390243469) (lf 9002839867066505691184) (lf 97318390243469) (lf 97318390243469)) (lf 2089183) (lf 3440973) (lf 9372081028500401651824))) (node (node (node (lf 11074117765) (lf 8707502790911056789516) (lf 11074117765) (lf 11074117765)) (node (lf 1482909) (lf 1108019663248212084) (lf 1482909) (lf 1482909)) (lf 9298240007368016167116) (lf 1134996726496591896)) (node (node (lf 46732801187861) (lf 1153055654555844622) (lf 46732801187861) (lf 46732801187861)) (lf 15638012101) (lf 1144050111280234678) (lf 117659287601196)) (node (node (lf 1351717) (lf 972885282657959972) (lf 1351717) (lf 1351717)) (lf 135804116164807) (lf 3522845) (lf 139653010145376)) (node (node (lf 1450033) (lf 9076897059339120836656) (lf 1450033) (lf 1450033)) (lf 1990885) (lf 3178857) (lf 6051198663690790535176))) (node (node (node (lf 11208302727) (lf 1098997065730392076) (lf 11208302727) (lf 11208302727)) (node (lf 4362543153) (lf 1153056760912593012) (lf 4362543153) (lf 4362543153)) (lf 17114718383) (lf 98966985932852)) (node (node (lf 100615582834823) (lf 972886381095862292) (lf 100615582834823) (lf 100615582834823)) (lf 12249124504285601153092) (lf 1711436586065756268) (lf 105565196386356)) (node (node (lf 8486322024707295297670) (lf 1153051257985663012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123159866572952) (lf 3178801) (lf 9371864818334892130348)) (node (node (lf 1080969475564880044) (lf 9003074058645175894072) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 7047258181) (lf 3424633) (lf 7231862342004387381256))) (node (node (node (lf 900803497552822404) (lf 972867688995258382) (lf 900803497552822404) (lf 900803497552822404)) (lf 46734412161093) (lf 16175194289) (lf 95667712540696)) (node (node (lf 3825410057) (lf 972874286601994262) (lf 3825410057) (lf 3825410057)) (lf 1958111) (lf 141304358904001) (lf 139650191573046)) (node (node (lf 15637881009) (lf 1153030367398641702) (lf 15637881009) (lf 15637881009)) (lf 8389369885) (lf 3408193) (lf 8265006136212335362102)) (node (node (lf 65424633159703) (lf 8707908145663846449220) (lf 65424633159703) (lf 65424633159703)) (lf 7449944167) (lf 3441023) (lf 8707691939896383438856))))) (node (node (node (node (node (lf 1138821) (lf 972885280778911752) (lf 1138821) (lf 1138821)) (node (lf 135252279746726) (lf 1153052359644790852) (lf 135252279746726) (lf 135252279746726)) (lf 7449927719) (lf 10940022812)) (node (node (lf 1155085) (lf 972868788506902542) (lf 1155085) (lf 1155085)) (lf 1026932878649893058) (lf 16175145137) (lf 112160387203096)) (node (node (lf 119309428007063) (lf 972885281718435862) (lf 119309428007063) (lf 119309428007063)) (lf 1071978770662473870) (lf 1157564759124345056) (lf 123158187999296)) (node (node (lf 1044931881714614408) (lf 1108004266729979942) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14832738461) (lf 3195205) (lf 1080969471202066496))) (node (node (node (lf 4630585349) (lf 1108004264716713992) (lf 4630585349) (lf 4630585349)) (node (lf 12416639129) (lf 1062977069904658536) (lf 12416639129) (lf 12416639129)) (lf 15638257865) (lf 15033720928)) (node (node (lf 95667109314694) (lf 1071975468100337678) (lf 95667109314694) (lf 95667109314694)) (lf 1477237857281687560) (lf 1135041812513980596) (lf 123155772080156)) (node (node (lf 1288081174635397134) (lf 7305658340891777351716) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 1761367) (lf 3227913) (lf 14362001492)) (node (node (lf 61026184060943) (lf 1153030368069730352) (lf 61026184060943) (lf 61026184060943)) (lf 15101305049) (lf 3473749) (lf 5534662808028219293704))) (node (node (node (lf 1006706695) (lf 972868788372684812) (lf 1006706695) (lf 1006706695)) (node (lf 4362592311) (lf 1153055660595642472) (lf 4362592311) (lf 4362592311)) (lf 9298240007367613317292) (lf 819749701120606252)) (node (node (lf 702645114753925252) (lf 8707601874500905631764) (lf 702645114753925252) (lf 702645114753925252)) (lf 14564270217) (lf 7986815033) (lf 98967723868206)) (node (node (lf 12148121765) (lf 8781541981979301953572) (lf 12148121765) (lf 12148121765)) (lf 9076798002144061571270) (lf 3260709) (lf 7379517368183718068248)) (node (node (lf 1369129474381430828) (lf 1153029269094957112) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1892547) (lf 3162479) (lf 8707529810309797806088))) (node (node (node (lf 13355901063) (lf 1153052355886694412) (lf 13355901063) (lf 13355901063)) (lf 141300197695665) (lf 62129856913457) (lf 105564055699520)) (node (node (lf 963870385950048390) (lf 9003056024455457079316) (lf 963870385950048390) (lf 963870385950048390)) (lf 13758931085) (lf 1153060609204256988) (lf 123157382692916)) (node (node (lf 11879637129) (lf 972878685722312742) (lf 11879637129) (lf 11879637129)) (lf 1827027) (lf 3359031) (lf 9371810776238875213870)) (node (node (lf 64325255864357) (lf 1153055657374416952) (lf 64325255864357) (lf 64325255864357)) (lf 7852564517) (lf 3219847) (lf 9002749773083725561864)))) (node (node (node (node (lf 1204359) (lf 9076680864566774104072) (lf 1204359) (lf 1204359)) (node (lf 35737953558581) (lf 1062968272603676742) (lf 35737953558581) (lf 35737953558581)) (lf 16040927463) (lf 13087637548)) (node (node (lf 9887797121270128132100) (lf 1153018271159943182) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1026932878448541828) (lf 16443662547) (lf 131951596797976)) (node (node (lf 119309428007049) (lf 972886381230080022) (lf 119309428007049) (lf 119309428007049)) (lf 1974497) (lf 1157563658807279808) (lf 112163608428616)) (node (node (lf 1417261) (lf 9076861025044543668262) (lf 1417261) (lf 1417261)) (lf 778327) (lf 3293511) (lf 9298239982621621616704))) (node (node (node (lf 4630683653) (lf 9076861008551869251592) (lf 4630683653) (lf 4630683653)) (node (lf 417835) (lf 140753059381352) (lf 417835) (lf 417835)) (lf 7449976939) (lf 16107044931)) (node (node (lf 14161207443) (lf 8707908115977032499214) (lf 14161207443) (lf 14161207443)) (lf 14564270279) (lf 8523800631) (lf 95669054717996)) (node (node (lf 532505) (lf 9002803831672416895012) (lf 532505) (lf 532505)) (lf 135804250415315) (lf 3195149) (lf 17046683732)) (node (node (lf 97318524477583) (lf 1098997068146311216) (lf 97318524477583) (lf 97318524477583)) (lf 843877) (lf 3391835) (lf 7305550239107557474312))) (node (node (node (lf 2617368583) (lf 972878683977482252) (lf 2617368583) (lf 2617368583)) (node (lf 4228309039) (lf 1153052362329145452) (lf 4228309039) (lf 4228309039)) (lf 13503521126143666995246) (lf 1080958479508570156)) (node (node (lf 810733705035423876) (lf 9002803822876323872788) (lf 810733705035423876) (lf 810733705035423876)) (lf 1679563) (lf 206716105818168) (lf 112161863598126)) (node (node (lf 10847144912193109418018) (lf 1062968270321975332) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9076798002144061472918) (lf 3211559) (lf 810742496564248620)) (node (node (lf 11879702701) (lf 1044953873154637880) (lf 11879702701) (lf 11879702701)) (lf 1925283) (lf 3342703) (lf 6124994647185017716744))) (node (node (node (lf 1188989884648439812) (lf 7305586271203111387150) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 614467) (lf 1657386792662138928) (lf 1135019267223158860)) (node (node (lf 31337759301653) (lf 1153052356423565332) (lf 31337759301653) (lf 31337759301653)) (lf 8707854107422429315212) (lf 141304358953199) (lf 109963377180726)) (node (node (lf 15637733513) (lf 8707745999584586399782) (lf 15637733513) (lf 15637733513)) (lf 6510321741) (lf 3277113) (lf 9298023803242437673012)) (node (node (lf 11363716797751741530132) (lf 1153030369411907652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 15638241477) (lf 3441021) (lf 972868788104249352)))) (node (node (node (node (lf 1597579) (lf 8781541966586139164680) (lf 1597579) (lf 1597579)) (node (lf 4362543157) (lf 140751985492038) (lf 4362543157) (lf 4362543157)) (lf 16577847527) (lf 12215148598)) (node (node (lf 918820095354028164) (lf 8707745986390446866446) (lf 918820095354028164) (lf 918820095354028164)) (lf 12027736550504384708614) (lf 8389566517) (lf 95667980976156)) (node (node (lf 972878684850667656) (lf 1108004265656238102) (lf 972878684850667656) (lf 972878684850667656)) (lf 5839167571) (lf 3219847) (lf 131954818023496)) (node (node (lf 59926672416781) (lf 1153055656166457382) (lf 59926672416781) (lf 59926672416781)) (lf 17114603743) (lf 3424585) (lf 9372081008709192351820))) (node (node (node (lf 11074084997) (lf 1153052355618258952) (lf 11074084997) (lf 11074084997)) (node (lf 1581213) (lf 140753327816812) (lf 1581213) (lf 1581213)) (lf 62129722466349) (lf 17047249022)) (node (node (lf 29139004497941) (lf 9076861011850404134926) (lf 29139004497941) (lf 29139004497941)) (lf 119310502125705) (lf 140204310192311) (lf 109962706092076)) (node (node (lf 319523) (lf 9002839860469435924516) (lf 319523) (lf 319523)) (lf 135804250415303) (lf 3277079) (lf 139652339056726)) (node (node (lf 130853696299150) (lf 9076861030542101807152) (lf 130853696299150) (lf 130853696299150)) (lf 106994141370981130044981282) (lf 3490145) (lf 9002650693891923230728))) (node (node (node (lf 4765048839) (lf 1153030365653811212) (lf 4765048839) (lf 4765048839)) (node (lf 1040447) (lf 9076897093423981297774) (lf 1040447) (lf 1040447)) (lf 140203907735727) (lf 1144008874291871788)) (node (node (lf 84023517546404981246148614) (lf 1153022669609173012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 42336231399437) (lf 1040507) (lf 131953073193006)) (node (node (lf 12282355879) (lf 140751985213476) (lf 12282355879) (lf 12282355879)) (lf 123159866687688) (lf 3326247) (lf 8855301941074556616748)) (node (node (lf 12953460909) (lf 1108004267937939512) (lf 12953460909) (lf 12953460909)) (lf 1876069) (lf 3457393) (lf 8781325793804024987656))) (node (node (node (lf 10268778631) (lf 6125057700878335901710) (lf 10268778631) (lf 10268778631)) (lf 1663171) (lf 16175194345) (lf 1135039058432458864)) (node (node (lf 1677893641) (lf 7231871356900223533078) (lf 1677893641) (lf 1677893641)) (lf 1827015) (lf 140204243271902) (lf 123157516910646)) (node (node (lf 15637880997) (lf 972886382303821862) (lf 15637880997) (lf 15637880997)) (lf 6241820701) (lf 3522875) (lf 9298167918430513791028)) (node (node (lf 31339772796967) (lf 1098997069488488516) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 3359103) (lf 8707655911099364409352)))) (node (node (node (node (lf 1089541) (lf 1044953869933412360) (lf 1089541) (lf 1089541)) (node (lf 106115288719541) (lf 1153051260267364422) (lf 106115288719541) (lf 106115288719541)) (lf 15503777959) (lf 13690830915)) (node (node (lf 1171471) (lf 8707754993589701623822) (lf 1171471) (lf 1171471)) (lf 40136939708425) (lf 138554908754148) (lf 109961632350236)) (node (node (lf 1279072873654419468) (lf 9076861016248450646038) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 12544308438262509879364) (lf 3514795) (lf 117661435084876)) (node (node (lf 1062946280693858444) (lf 1153022671488221232) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1843297) (lf 3457357) (lf 1108015258960576620))) (node (node (node (lf 13221601413) (lf 9002677717688710758412) (lf 13221601413) (lf 13221601413)) (node (lf 2072757) (lf 140753864687732) (lf 2072757) (lf 2072757)) (lf 9298240007368016167084) (lf 774708756574732316)) (node (node (lf 83418980840614172431630340) (lf 1153056754067488782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 128107668906181) (lf 1112522164304265398) (lf 123156845821996)) (node (node (lf 10773132750418740527108) (lf 8707745998485074772004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 118211661586583) (lf 3359007) (lf 138554572243056)) (node (node (lf 35737416622125) (lf 1153055656837546032) (lf 35737416622125) (lf 35737416622125)) (lf 1876163) (lf 3211625) (lf 6124985639985762959368))) (node (node (node (lf 13355786375) (lf 1108004264985149452) (lf 13355786375) (lf 13355786375)) (lf 1441187619047669808) (lf 9372026984762366017710) (lf 1080971125033140276)) (node (node (lf 118207768879239) (lf 8707754996888236507156) (lf 118207768879239) (lf 118207768879239)) (lf 12249052438445024641036) (lf 1711436586065756252) (lf 109963242962996)) (node (node (lf 11879637157) (lf 1153052357497307172) (lf 11879637157) (lf 11879637157)) (lf 680011) (lf 3211569) (lf 9372026947921477763116)) (node (node (lf 3691421747) (lf 9076861034940148318264) (lf 3691421747) (lf 3691421747)) (lf 7047258149) (lf 3449251) (lf 7305649318299359805448))) (node (node (node (lf 1006739467) (lf 8781388847497343172622) (lf 1006739467) (lf 1006739467)) (lf 42336097181701) (lf 141303419347177) (lf 98966247473176)) (node (node (lf 84122774184073) (lf 1153018271696814102) (lf 84122774184073) (lf 84122774184073)) (lf 1826959) (lf 141304358772929) (lf 109964048269376)) (node (node (lf 15637815433) (lf 1044953871946678310) (lf 15637815433) (lf 15637815433)) (lf 15101305037) (lf 3440961) (lf 9371810780636921724982)) (node (node (lf 93694038668630720082395158) (lf 1153049061109858372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7047274567) (lf 3506559) (lf 8781478916191355863048))))))
set_option maxRecDepth 524288 in
private def p17913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48a58ac1f90ddd2c2e02f8a7c85a30b440424b03809e2c2a57ec40102a12b161ee8424950f2a1c5654abd8a0a09a2557c38302452a8e03f81ad095302842548150953f2b2c20681a3150f16442ab8150950b107c14c4a7d88260a622fcca83162917b61398aae81cb012c07245d789aa175a2f3c401157917961398b1a8bbf011c58545d988ca2c0a2ddc04b15c116e602b8afc8b6f130c56245b3826a2a7a2d8c4d51545050609a8140827f04d409f4145826a0512142c26b050913ae1078a8482ab04dc0aa414d826e053214ac26d0529054609b8150829f04dc0a744d789ae13aa2d7c4d514f9160e26a8a8689bf135426f429784da0a5a270c4d509c113b626b84ec8adb160c2b6453d8b0614f22d0c5b90b6d167e2dc85a08b1f16cc2c7459b8bb2167a2ccc5d90b31165e2ef85968ac7177c2b145738bda15ca288c5ed0a2115d62f6859a8acf17e42b3452f8bce14ba001c5e500050ede2dd83b686c316c41b045738b5e0d82118c575046114462b98230800714440014acd80a22b32251c06709452b9602b8ae48a6709d42994adb82722b6a0a1c3e302852b0613c8ac09597015c565451784e6145a550c2731541152e033854a829304e40a4428984e60a22147c273051d0a6613a8298863709e418d428b84e60a2a584c39d16112c1620e8b048b5b01a42d64a9b84e62a6a58dc2e705152c6635684af0d352c5e169836a96230adc13a83370a6510c6218843c8af3078406545578af2155a20bc41716212af609b81a508ce2af21b3c3670849168e2f685a2962b02741b580af063513962728446962704dc0d6815085070c74135828282a704dc0a94af3826e10045794b1189de12e2587c3ff05252c36051801c869f04dc1a74b0b88022b82584c45d09ed2bae561806c86870d0c57540ef80ce03ba583c0f100d92c1613a8067068a0a6206bc05301ad170e2f385c28bb70284298c5e50a61172e2ed85ca9607065c1f082db15dd2c0607b806c8a9b15340e54abb826e2aea57fc44f0b9f155c2bc85ce95c70fbc571428d84e600fc14641cd84ba07322b8c5f90ae208c2570c13715c12bf60fc8ae495f7042c01a807c95f312a4050474781e61d1a57bc27305192bd61cc80ad06912aee0a881cd0a9b2aec2a64af383f2054a578c369068d14ae295807080e704dc0394aef885e10ea077c41304ea0ad40774aed84ea0fbc01f82ad05192bae19e836a95d310142274acd880a0a4a03ac137009601ce2058acc800301cc000807495c709cc571412182420332573c137081607f40a94ae380822b8a572c137081a054a571c2bf05192b860d18150956707d42dec327097d14ae29585790b222b2a19ac5870b190cc619a833106d50d9e55485bc869f06940a8434d869a0d9c1a74a6d87ee2aca2e6c27314d914de07880708a5316cc2944533883a017c14c44c18066130204dc135013512a62a885db0a65128e1e883c501df0ce414c40e5826e0544561807081af04dc05480ef03f2054c06b85530b9a14da071c2bd07de10b2007c0e5001e038a223c4a9077a128a221c4470776110a56fc5f10ab717642ad4add892e126c3c44adb87f6052256cc0830129123624684a0828704d4014819902852b5e05580ca95ab020c05344c18106026225ec4bd078a13022bbc2310b0615da100c2010bfa15ae2ef856a95a7105c27784ba95a3020c04b4acf809a2ae2062c233045a0312566c1fb02a5162e02680251571144e29185130b160a4a565c40d052709b4149428784e60a1a564ca3d0992275a563c04b00ae2062562c4c5139d2b0e5348522958302bc198831a957f2afc37584950dc52afe24b849b0e59150e2a185e70a4915862ed8560957b10940a88a690b792aee2f2855c957309b4149806f0b1617942914ab7863e2ad62f785a58bbe1692559c273058200e41464ab18e1204ac3544aaf80820a32556c24904bd2aae2f785dd899e146e28d85dc850309ac1404aa98bca162a553c13502851376095868289b7135426d448f89aa137204ec48f06d5026e0f283df005a0512003c09b000e0272552c39b096e13ca551c43909c1033e1cb80ce83a307440db40cf89fe13d2064c0c90012033a28bc0410511145600185170a292a861f78286953f0f7c0a1454b84ea152a54ec18f03b915be2e6856e8b8f17942e342f785e20bdc19f836a95370fec021828a9533179c2a1454b86720abc14c45198a32152a54bc2fb05f206da0aec13b02b917161e584a08b5b04ec20f815c8a6b173429a45658bb61712290c5210ac9161e2f385868b5717e42d543858b7216b2177c38505dd2a56218843e9527104421645f7877212ea2e8c5f70bf217422ebca7d086a17c4236851d8a3a175a548ca610bd12a3e2fd85eb15112a3604f81ba94f729ec38b4a8b85a20daa537c4d514dd2a2626a837d150f125c26f4a85848e29ca29cc5ed0a7129de53b825e950709dc13c836a95030c5c191432b862e0caa53fc435033529f61be843509c129ee0e286b694f3135410b849704be137453bc5eb0af929d6091823d019529ce0ef820094e3089c08b4a6f86fa137a536c3f7051929ae2a08a698bca1532533c57b04bd2996300825f0b0314842c04a63844e01dc06e81168ba7174c2f5c5ed0bd514fe2fc853e94c317e42fb453b8bee17e42bd451f8a3e14ea52fc07b0231) (ReplayFast.packedGroup 6 0x218c0108b008897293402e8a1d056e26dc2258a87131d112e526805d143a1014007882f02c6162c4ad43b5808217321abc027159d017617d805c869f058c4ad433182da277a040c407069d017615b89b7149a003c41788b70102277c02e8a6906ae05b44c7405d8102277c198800f105e0adc4db8047149a148c296806f00da0ed4431807f00ba23b41418a1d080a05b4254898e80bb0ed4431829b001e20bc2258a03053e017450e444b86620fbc02081770516256c16a8193011d0ed60148a1d001e20bc02eca3501de0172198c00f105e00940bb895a8103003c4178081004e008c50188ed043b2b8c51a4081843a218c007882f056e26dc52681a7008e0b2c2928523153229a455485c706ae263c20a83b5143a0ac4040833108c2058c4ad81cd03c629421dac02915990d5e20385ba83c7079c29541cd87da10b2040c2b7136e29343cf81a7001e20bc10e80470596149429185270ac214c40508081039a29a454c88630722095c22584d715c217ec4c7816312b62bb450183e9028a078c288433188a20ed4229421d801e20bc15b89b7149a069c023802100fe0874165c00f105e01bc03680f501f628d448f88ed01de2b8c50e829f14050ade52682cb056e218c0b9817d02d2256c4ef898f080e14d41988aa3116d0cc6596829b001e20bc01082cb053e28d45018ae311da079407d806d0a4a148c54c8a69028a2d241f3891f14a22a8417182e106620d5c1ca85f88a6b29340b4898f001e20bc15b886300420b2c14a88b705f628745268407001e2ae44174295880e008414a452b87ce051219acb3d14390b2e007882f009605a44c740bf8a6a02fa15bc17d13be0adc5268169131e101c007882f009605cc4ad8025059605440d688b705f62874014852a8597003c417802515d500a6007882f00520a7c01f8a02858f2a7409f42b7801e03f44174295835a01bc56181508507003c41780ed123e03bc51a421d8bb6148a06bc28314a10176078891e8053003c417829b053e1792007ca35001e00a450e805f0066035c4ef810f056e01f2014c0d713be00a41ff8b408053035c4ef8b41001e00cc51a82c700520a745994029946a151c4db802900ba263c02c88b716060b1c2aa858f008a035c4ef810f052a0c9c59b835a8053003c0198a3501ae277c0878b2a801f035c4ef816b131e151c4db800f123e014c0c08a43080205d44ad88630052064c2d9854114d22b8445b8151034a2cd2007c86301ae277c2a389b702ea06040b5895b1486263c1ef8401169e15045348b03116e28d4163800f1659035e06b805b00b20d9a06bca35166e28d406b82cb043a2a7c45b421d8a8e26dc19a898f146a035c165859105f60c0457d8a1d149a23b402b81a502a2154c2aa856f0b1e0a5c193835b01d2041448f825d03f208740f2817912b50cd60b780d7946a290c2648a5114aa29b450182c70756035c50e829d066a01542f340d781ae263c51a841f05f6152c1b3c747116d0cd606b898f00ba290c52a8a3507560b1c2648a5114da280c5a38547136e164459d8afb11da0bec0178a1d066a0d9c1494b3b94aa28d41d58b45116d0cd62308b3b062a287416a8293066a0a025a2ca35058e2a7e09285e7923e04141ae40d7948628d42648a5114da280c2a389b701ae011402f8059143a22dc14e8a9e81af290c51a84c914a229b45018b470a8e26dc06b8863168a287414e80570bce29341808a9f116d2d162a389b70b220bec45b8b1d809e2d1206bca35058e2bec4768a5507561644019807d020a247c06b832706ad164658e8a4307fa0ffc2c84b5185f2287258ecb1d081a101c2c8c59114392d3e0148193154d2c6e58d8a54969b00bc0f28144801f015c02d8a35020a151c4db807d003e00dc019895b10c6064c553854114d22aa457281f5001e2d2e19382969693014c0fc8152968f28d41ee83db140629b45284b4580fe12a21b0c3230b4a0d825a1c363069516fe54c85bf08492d060c08a42967f015c206834e967b0bec45b4b3b88ce164259cc125116d179650183ef0bc92cd61808a4c965f12142164b1b881e2c6a58ec16f131d1d1e092891e8a8f151c58e458d80720a2223dc47b14a9151e51a82c702f6277c2a388b7009e1634476817f02e2290c4ad809b0a8229a4579891f020a29542dcc3ab06b9164617c8a4c8b1b28d42c68a1d00be0adc57d458d946a042c01a8167131e163457d817b00b605fc0b889df0416247c521895b0b720f7c2a78a990b220a7450185cd14a20a240f382e7028a00a4431459183f21d1a2c6ca350582280c1658a430a8e22dc02883ff05360a4c2c685910aae2a641ee817b02e2277c572895b042200c40a24b2382d2290a58aca990289151e0bf8a430a8e280c597817112b605fc521817b13be059c4c78b15006a23b404d854116462cb22a3c17b13be05fc5218b35146914d629a8546962b2ce451a810f020a277c48f8167131e082c1638b1496730164595cb2b00f92cde1d58a54966b29b42648a509667280c598c2e705112cbe14e8b2d85f62872595c2c714692c760b3898e8af300c42bc81448407080c59585ac950f103402b81a5150d23d658e88f49657055c0074b29834e113a593c3c308792c961c084e696472aa45654b2183ea12fa58fc03907de0a2a254c1a309512c761948954963711d42164387870e)) (q (ReplayFast.packedGroup 6 0x256a031c8ed00c6290c022898f0802003c4178303040606c2090c045131e003c4178023116e011c0148b030aaa14a4036806f01da0a8448f8a35143a10642a54063801e20bc0118045131e22dc0238029081e018c1418a1d081a05f44db8ae10aaa14a4037829f140611dc0714063801e20bc01188b7008e01b4022898f001e20bc0bb895b004622dc023852314d205f44db8ae100c610345288a1d07da28d401482b5163501965658a1c808b0a5452180450661018e1f381eb00da150c0a24045916e1d1c007882f01fa019414a8a43001e20bc02289b702ba256c01288b7008e0b2c2928a9903c629441f6812100c600a420d813b052607840f288ed015610b40b18863169e0fa415e8a0282c70a3c01d8a0307d215e20aec29502c6290a090c36701d20a545218063001e20bc45b8045136e00a420d804700ca05b44ef812102ba058c0d0895b004a01b42938561052607840f288ed015609740e3819306690a3e01d8273003a0a3c04880cc8527003c4178025008e01b42928a9903c629441f68523155205141d783e9140610b4007882f008e0a4a090c295148603a403188b70052106c090834f001e20bc023802500da14942918a99155205141d783d707d2280c2168293855a0a6c149412183c2036414a8a4302da277c032800f105e22dc02289b70276011c1ab8a0304e60fbc0b1895b03ca23b40208121003a0b44147435783c20364007882f02da277c074802700da149454c816312b607941f488ed169e0cd643181218076048206bc0d7169a256a06bc3d707f60fe406b8a028607003c41782a1036306c450e429580520a545a8403f807e0a2214ac00f105e0a545018303004a00844ad830590c60b9c0af430387fe003c41782a1159d0a561ff800f105e0a841ab420380462b3a0d8c2f9005105961ef8b4e82bf0fec021828e80c700a423c8a54808b2c8c01488b7001e20bc0228063013b0a845a84063801e20bc023815f12b600940374045808a057c4ad4045805211ec01481b1001e20bc45b804708360f7c0128525153205140f0816513be078c528809b11da011450e83050606018c22f84f3146a111c271836b035e0274056831a808b148c554800f008a20ba031c3cb07761292022c2a1161d00a65268029148601144318063052a256c22889b70406112c4c78335083e22da19ac3350762144219ac00f105e011c02683348407080c48f800f105e14ac007882f008a218c03185c10a5212a2228c3df07fa119c2df8b4e8897003c4178a4d0096018c02288630052290c14a895b07be00841fe842508c2295428885250a462a6453485b3028a063c229441f8406247c031804510c62934007882f0896148c5548acd083d112e010804700dd0a5652680291486114423389b70896293429a8063008a218c007882f00960a541d888b68a6f0aec57b4451946a14d429485c108a114d6101891f001e20bc288852b809601344c7841f943a107c289c54b14691446031800f105e011443184a9804201ba228c063149a00a452183fd084a2b141eb8a0305760a02225c15f131d0ec62918aa900c629340148a4307fa0bec149c2931439080e007882f0092018c526802914860ff41018a1d0a26018c007882f008a218c02480210a6d080e17d8b3880c700a45218203123e0ec44ad83df00c50ec6007882f053600a452182a314060cce1fd828180862bda101c04510c600a4521800f105e0a8450e8a35149a152c20f82fb131e22dc02581ad00fe2be42884063808a218c007882f00420124583800f105e00a452182a3140628d41508a1d0536011443180210a4a148c54c8a69028a018c140820305c70bc40d7420385c60a1c28b83f711da07ac52840638052290c526806900c6080a140c00f105e00a452182a1143a0a6c5268a8505f6080e4c78511116d06be199832d06d501160148a43001e20bc022829b0546280c0c5c03f166102fe05f8144808b29340148a4307fa003c41783b112b60f7c10182810096263c0228165136e119c21285c10a520002022c00f00520ec40c5800f105e0a0402388b70106012c4c78045035e029a140c2030052290c1d8895b07be12a42258a1d149a0ff4007882f00e2149429185290b0e2a6453485c10b660514212818f08c2119c4db8a5508a6263c0b289df03ca078c4768a51146a00ec22882af0756280c18a82d50501114e526802914860ff457e8153034208440ee826713bd080e0148a430762256c1ef84a9149a0ff4101852b0a4a148c2948a9914d217042d98145084a063c2308467043226dc52a845313bd080e074844b143a003c41780490096247c4c780fd146a277c19c82028a5712a4007806f105d0ec6254800f105e14d445b804700de14d445b8a4d0052290c1fe85230a5214ac2e385c1136e119c21283b1165114d62258b2c8a57003c41780470052290c526852314d2057c4c78511835a2bf2254c44b143a003c4178025004e256c50183fb05560a32225ca4d0052290c1fe800f105e2b3c00f844a88a7099c0ee816503422bf44c7445185761732225c00f105e0094013895b056f280c1fd82e7051d01761f782bd051900a615b89b7149a003c417805d143a01342258029053e218c51a8a0300422b8c47684510a4a148c54c8a690102263c0b1895b032604fc0f2833088a32b8c476800f105e) (ReplayFast.packedGroup 6 0x4822dfc39709e516c60e18aac8b5304a409886a683d707ac0a241bb85f206ea2d0c22d0305043e03e810f0309167e01883e9154d16461f48b4c817702ec33f80b90d3102ee05e80bb0cf1162e20685ba87eb0fd4143458781c2044a26ec4dd0cf102fe1f381eb017d15e634c86b101121b82295c3f70a5515c6151819c8adf0a7c0ce456b808203322afc37d09c11566078852e8397138c0e5455385b61d222a3c465034a1534040453d806a033229dc63f025218e229ac29d033914be0258aeb010114ae15d82868a4f149c29586b503821c22295c1bf03861b02293c6af0dae0714365444187d611041e1842c8a4315840e342e587ea0b9228ac0890d5d0f2e1e5844485cb0b94143451387861112288cae50a0315542c7829689db150c036408f80fe023a271ca990abd137e025808082a32bfc0a844cd8ad615fa197c3c50772129215ec12d0d3908c6197836a833b08c40ce82bd0dfd12a60df84a887e70fcc2e2843e86df0dbc0d585b0895306340cd419d8462067437f447b89f6115c27a43678956081a0cec231033a0d9a228c4b707b90676125823d033a1b7c35b8309061e29ec2288a79048a1c62236c1570369116626b8137043b085c10e4453895a0caa228c717086e1c3a225c25f0a76135a20cc43514f10d9e34f812b0dfd08c61b384190461107e1b88582846308c420f85050e2d107e116826903b61c5a20cc419046308dc118441986ce067435b841909fe033c11b844904721c6434f822d04d2106e0de85d688331c6c11b8367033a1adc20d8419044a0e4412b869f0b5e17a453083db09ae113425584ad0d9a1c4c07081570415106e377839104ae067435b84af09ae17ec2f5841b046e1a7a20dc5af083308e438c43fb923604944574303860617ba1fcc44d07b50f76070820887b7095c1c884ec85a70b4c042432381c6127429e85f50645003e1f9800f08810d9e11b836687670de427043b1895a0ebe5558a6e870b133c09b84d686cf1a14094869e86af076c55e434f82ae06d4277820683db077c10881ec866b1404198c1db04d10c8e21c837909b50c161bc85b0845f089c4ce4191845e06440f643038b4a0c8a0adc15b04090a0e1c6828281f70e2407d42d1889a13b2165ca7709bd0b1e29085a8857b04cc38a42b983be0a0624e8280856f0e4407d42ad86ea02d626780b509bd0676156812b0339026e04d82dc856b0e5c27c83ac855b08d437f42ab83be0a0214ac4af09ae04dc266429388b206d2147c53d0b510a0e25684d6850307bc2b185ef09bd08c638a812d0d3d087624d84ce83ef08b40fb420387260d441d641f783ae09a20d8c395075906ae2f985a1074106a61ba8582833b090434f41638bf617ac2c1415d86ea125426f4153892a29ba09fca9109bd04de28d85fc824312cc26b40fb84a612bc26b40e583be15c2071c3730112035e05e811e816b146c2f7409d870a17fa04dc59f0be5023645181251225022e12b812709ae0344038c4ab041101be0ab81b280cb10e4432406385722c2a022c3ed07de280201ec04700d900a620681508007000c1808028801f0f2c2524003801e20bc0018a03004e00f445b804700de148c5548045131e00a417c8064807b00a4007882f0006280c14f8b508007000c022898f001e20bc45b80470f3e00f44318a3515c6290c031895b004a01c4037829b05ce145a038c3df004a100402385250a462a6453485b3028a177c57e815303be06a40d585710ab2066a031c305007b28d401e8a430006010403185cd14a20f6c007882f116e01fc010804700522bdc14483fb05aa256c0388525013a01ba038c00f105e00842978a99011a078c0a2811b13be078408680c880c701144c7800f105e00f452184010536008415580d6807b0874001402387de17b2001c1b1136e23b4090808b00e2003c417806313be03ec022898f004604dc45b804700da148c01e886300fe026c4ad80b5140609ac00180a9123e038c0b98a4281c7003c417802308020a8c14180d7959e287205ac3fb008614dc51a409b8a4a2a64007882f004600a40f2809b028a290c1f4840f01c6280a01ec5251532003c4178023007a256c0f2809b028a290c1f4805d140500f601e82b70a4a2a642c3800f105e008c05a83d707e2035c1518a42816b00f41198148811701c40d881d7136d01c60ae83b3075e23b4007882f00c6277c07d8045131e008c09b88b7008e04840d889b702c601c407285250a4606842978a9914d207740a9818f027e256c0ce814710c601fc0458515016a084c36e413f83ca04fa0b1c1b1136e23b4090815d001e20bc03189df004622dc0fb8a43040614942918173153229a44ad816303ca068416341f785360f5c1ee83df14060a044ad415d91da003c417806313be03ec01188b7008e01b4022898f02ba290c20081b1001e20bc03189df116e011c01484490f3e148c2948a690b822bf45798153035206ac48f81f7046214741418a1d054211b4212428380521064289415d836226dc4768121001e20bc03189df004622dc10185250a462a64534815d0342058a101c00f105e011c1654163808a263c007882f116e011c014816302a106c6476800f105e018c4ef80fb008a263c01188b7008e00a4036852314d22b840b1c40d16a10486014847d08ee26dc0908a4282bb07740b9818f154e))) (q (q (ReplayFast.packedGroup 6 0x25b2174c01705d2124c26042e984e627cc4d0893d032a067c3074123811a10f413982e902460f340b889fb02ca0a7442c894d144e066432543cd811a122a091c08d02450ba621e84c102470764245408d8536023417683cc811b10ec0468481090628ba046c27707d20ba413c843b06d60bfc567808d10b2003414d8011087a01f407f88e302460474305443b87d20ba40b2843d04ea09cc14e8853150610ec4d0816712da015c17e89f505fe225403f81ad15f200a221dc2e902ca0a7454182730876138c17e89f489c7119c318443b82ca0a74139848313f50fa614d83cd87d20f342418401945e059414e827313f50fa624083cc82cb0a6c13a843d080225dc0b389a502de28340b2855c879b0c5457083cc82cb09d413989eb087a10044bb816f141a05844a183e90062059c4d2800d002e10ec0b285b3153621540c78a1c887709d450b8275087a09cc4f5840112ee059c4d28161128605bc506800d09c621542a2856507d2005c23c84831422283c0ca843b05aa0264249c2410925138e2a2856504ea09cc4f58a1708f2120c50885d9141d100613a843d0536004400684011286178c27189c900fa09d40bd89a504e627ac081890f00a6285c23c84831422207c50744e38bc609d420084e3134a122450b44e3841a09d44a1814b04e627ac0de818504ba11841f4803108ee12045088a0f034a06542718a9a943b02641768a0e8bc718c413a8423159e2832200c40104ea10f40bc8a0d02e2269414d855d8c6209d423384691422285c5078ae1062a0bf41748a82880310f40bc817102ea09d450684010aba09d44d2846104e627ac0068017142e11e42418a11141e0694217830b089e02642e488550b8617622aec27508c227244d28a0d04ba10040c78a1708f2120c5088a0f034a10bc0e485e30ab9280e4a68195144d28060c9885a8c970b6c325481f832a2a7404040558812015221ec27304ea10f4500829b078e0efc216827304ea10f4500848514d910f621e8a03090a207a501c27304ea29b240fc27504e6280a21ec3bf078e0a6c1398275143a10b440f43cd879a0efc0d8838108792bb6180882295c70e541b54ae184ee09e41d28adf87520daa56dca6b03c52b6602b81a515fe0202567c29b078e0efc2164acd86fa026c2af4acb872e2a0a564c31d050923f64d8832911f910960fd81a5029d0f7e1ef8424958710d41b884e087c70f8c54d4abb84d208e42834ab98096151a3bac5a90ee92aae3cf868d025e1c1a21dc42f08c610ea551c2bd0e0e04ac353415f86660c440af4a9f881a177c54eca6b0b3d138e27181c895370654553485390aa0a744294a87832a210a0d7c3a7035d2a16542873f08721c82542c437086a1c8a02ac05506520a5a536ca6d142d29ee1808a3a94db20a414f89fa80b3016403e4a658062078a52ac5fb0bd6157a2edc1c5086a176a528c1c504bd1dde10b8776949b095c14143038352127418145c584ae049a169c2270b8907ae01681ea8147028c169408b8722022a22cc24d08b11d8e12987628ecb093412482470ec922be4318887114e06944464863915e218c4b14a4387320d2214cc067053128d65008a03900e280c40f430787720a62009caf1060d002600980090131031e05680c68b530e7c2d449b7834a26da500ca0113e20a7c5064a1d9402201c501c29d1025280615082a313d5277e54d82870a2e0fdc0f949b7880e2aea4c7c90113ae07f44b346db8d8a1b6c0df870c8b5316a4096867892b7146c26843cb877a0f2a48dc1391235247e30881bf0c19144e1dc8512923704ec0c144b5896a081a476c703092a1c2a45bc299078a0c6a15ec1330579051e1158146915f069c0d1898290c706b44d6449f878a0ee424f482f90920664496479f826204cc341479984261a023bec2150dd91dde1268a65050512961e883bf09491dd635381290d190b461688a9107651db654884e08e33108c0ce47178e2e1c643bb4717892e1c5a27ac39d05f213d23b4c185030601ec21640d786ee035a2e2c0d90b89048606a8120891f10d42474749835a25923a3c0d109d502c618c80b0866b08b419a448f892e123a38dc4b1099d039612780e48e33126c3cc4717892a1dd2259c71709661db238bc21704221df22eec1cf08d90ace159807c812f004c004809689170c042454499827204ec0c244938066025a1dbc49309320eda0f7c0bd093607ba259c2130ed10fce4ce83f3133508062f782190bb9048612984b304020482389ca9105051c3e1f8819e85030df405e82808dff0df40b182b68ddf0fb425046b7802e003404a45e38b8e113a0cdc435033515b62b685e28d3f0e6c27b4685878610fa0cdc19b15be136a33fc37509b50c7e18f835f05b917e656a800515b111c6211847082b713f42fc40dd81ba056a2ffc4b709ed17e622a85f880c301640308110828f051c0c245f9873a13d2052c0a516190ab624a82ac8bcf0ef41dc84be8bcb29ac0a244a9873a13c21f3c55b09510ece21983b2852b094c14a42d184aa0b420f5c3e703d5177e0278ae082b3073c0ac45cd87221732090c253024100a602b8028808b0fac02242b587020ad22edca77091d175e2328405034e10bc227445b9592130c26389d485870b0c58f406980d22a12021c04315b5056622d81590369173612b84d68b8b055c1024121871a) (ReplayFast.packedGroup 6 0xffa0f2c2631235050e119823702860f04005801907a604e400a80950c0e184c306822d018a180c25083e1016e20fc4648193119d050e005801504d2025430386330abe17cc28f837d0c1a184c1e783c107a604e424c82790dde07941f0814283cb24d44cd819310a1050e4da895903ca050a245c8d511d6079c463447f827604e42d0447d88fa1fec07c87c488fb03f407b88d288d311a407880f7118111a63e280eb0fa5118e07e80f11201004e17b801288b304ec103443d848e092432c443b91ea250a212c619080b04ac30343e9878208f4122848c87c30fa41f0866087d3125c1f444038c8a125c32944018c76125c31e43ff8c8a18e405b863e87d3126c33943e1892a19721ecc45709ed0f564e884c514650d7e54286b90d8210cc36140d581aa0844258825114e50b7e16f835f06410f460df8aac879b0e5c27f84f2878f11740db40b5892e085c05a43bf808e03f40364021808e008403640a588061092006c00d01490e8600683d4803b003400e407d809201f2181c31706ea0c0a1bbc37707421d342198750874310e421a877086ef1dcc3a984370ef10d260f1804d05ff03f4276427988fe10fa0a8c4ed03c5052602581950a8d04c620680570a2103d6150819c80fb03d4036405b806a016c07f807c811b0ee425c400d8c4602340a88131001a0d4413c8624811b05440a4808d0c6d09e61c88279029208f425684590c290bae256845884f309e430e421f843e081a174c88f0e9226ea13fca57132a06944de4277843e0822098c2770261052613b8148835706ac561427984ee08dc0a44277801a0e9c1ca8a8284eb2a4418241659022059440e42738eda0f6a0e4c1c904e6292426289da84e7130c26489e88393279c52e84c7148d059614e882a826304c43154149829218aa0a8c62b0266052411b861c829304b43054131826218120a3c37709362a020a1c193023d048e2568a8f0b99029e53b81a881430ca448a409986aa0672047c5b5074102361c18aca801b0c34006407f861a0672006c00d033900ae47e89a480370e4c1a4400d803610f4006817912ae059403f80570056006c046827313f628dc00b80110a8222b4534808114f501fe00d843d001a05bc4c4402b887a00340c0816f02fe05944cc896300ae00ac2a08a6915522b9403981f51362258c2068057078e0f445a584be805709cc21e800d02fe26840bc892d006202344d583e1030226641df83d10b3e050c0f18145031e21244d781e10d6e0914253401b801a0a6c1e383bf165d005e0ca859e8023065454f400d811a059421e8273014e0044230800d13e2228c51383e1080211e42448a291352101421781a70bae0f3417485c912fe09fc54c816115362532006c011014e02340b2843d04e60ffc14e889513e6003400b896d02ce268400d827302ca0a7421e801107fe029c44a808d13e60f64015893d001a005c4b6816b138615140a081e103ce12944fb401788c209cc00b89a1034615342ef401784e611f40ec81d513ea06b4321400d82ca0a74139843d0022029c44a808d13e600ac49e8275001a005c0c7819910a60c2c04c402b87fe05c40b089a112da177c2a8801b8b96175c4fa847913f500460538165087a0efc13a800d04e6006c1ff829d112a00440c7802b127a05c40b08149134225b458e8853047a1ada015c011031e0234139816500360a744f980a7112a09d421e800d04ee09e400b8195033226844298167013225b4175836b05fa27d4231842f035a2ba42e780288023059413980a700360a7444a8051011a27cc1ff800d0536004421e807d00fe24f404785b30a822aa414b8165011a09cc14e89f3087a0c9c01589f90652241c08184c71385023e1398895005a236407f8125120d01fe0b2829d07fe003414d8011087a01f4139817502e205844e189a112da11a40d185df0ca215440a385610392197a015c3d104e615042e3802b12da059c4d085d713ea105c4fd402b8a8229a41e383d116422b9200dc0a704e602340b2843d003600444f888a3144e01441f0802b135205ec0b88167139e25344bf8031081a01fc553854114d22aa45a48ae5052e244c0fa832701cd01fe13989f100620f84006827704f2005c0c7819910b20264175836b05fa28a40d680290a9e2a640a281e303c21294515402b811a289c05388a300fe21640cb802a80ff0234513829b0c6211945148a2f05fa2b8454182eb062900ae0de816500a2289c13989f1087a216401582db00fe023c307852d033e14c40b080a1034625fa053c0a702460c045144123814e02345138123087a059414d83c707a210140a88465135228bc0bd817102ce2b844e7894d12fe0c5402b82ff15060bac42c81430a8229a45548ae500e60a5c0fa85bd145905460918630814f004400b80a702ca0a741398151041f0c044fa4151834202341398165053a27cc1ff8123087a118c217820f12da015c0a8420f84e627cc0b5816702c2055c4e189a1127a19940ca8651046a08ec334820f0cbd048e18581228393085c0e442e9944e10bc1e6844f12fe17240b085c314062bba091c461002210f40468165024611e424482e9053a26a45148a27080a10bc1e6897f02c22534501859f0a8215142e38565089e17640d08ad510b10f362028ad885d309cc21e816513e226844fa89f307fe10bc174816115b2)) (q (ReplayFast.packedGroup 6 0x10dc3a243e58a2a1a5a1ccc6ad01121b120f2c1e5098102fe1f2847480270e64009402d805a02fa1ffc43309c10fe604486b487ef1d7c219876087d312bc364434788260d1a174c45b1455006600c82e887c3103414b4189845a06221e9c3eb0e1d0f3e1cd85fe87930ef42fb439f873e26ba1e0c3b9164d0ede209834c874312dc105439f919a0c744d04389807201040884367822e14f408940bb81761a8c34480b70dc50d5e3cc868284ab086c3be424d95ba1dbc24a876a84930d945a14165849a09543b140df8492059206dc0df01b50ace02f82b2864b0e7c1208307846a2a8a07dc0fb0d35036e06d801c85bb089c4f342cb8936134a150c22d06ad09c610985b0811f023c1db41b786ea127426d403f807e145c557408b892e0b2a032c065054208e4032c06501161c1409582410d49022e03281d70115019639a86bd00ca1c14099812b04961cc4352823d061e09c437240658e6a08dc35e81b70e6e022c352812d0e62033c27f844905ba1ccc189847300c90b7620d808a84e3101439941b784e20b74382823d0dca095c04581bd042e06da16ec23704e31a94095870504e21ccc04582330dca2a242f48a6103a60fe436942718d4a04ac38281db0115019638f800700c9022e138808b05431c1409582450d4909c6150824104e21cd4150808b0e0a0c3c399824b047a1b9420286bc8543022c382812b0d4906de0538726811709c404584ff04d208b411b82a0811708dc13886a50116140c1348129045a1a2a045c6a50e6e1cd4150808b04661b92045c271151217a4530853f0dfe0f6c37a8449044a2af40458733013e0fe40db86d285431a94094868a84e31cc413881330e0909c6398812d046e1a92130c5eb091d073e25b809281370fdc1434093873a0982048c07905a601dc00e40838122024c00e4061956a0c92019c08302220184019801c811f0a840478635047209c2047c09b06e213541c581cf011d098627984f708aa143a04dc09b04c219c2150c09b0c5109c6099861a84df108c265426b85ca14ac273409b84d608dc04d861a84d70c24135809b0c3e182413882a10c6909b61c085030759026e04d83090c3d026e04d826b861e18ba002c289050e0014183409b80fe09bc04d83670cea108c135826d06e60b7415285970b3909be1228366813709ac137809a85bb09ac13782dd086e090432a42a188660a821b3c12b0c110bb617c8a06854309ac1378acc81370de4219809b076508861108450853f0d94521427f892a2ada138c2390c35098e219855e84c309ac138849506ea2adc0ae425b89fe0eb2124c24913fe0a7c50c424985460a844f741cf84de09c42b9416388de17441ed406f839e01ba07dc37102c603ea123c1d308d90796019824115a104ee0c7859e801b068c027814c8017002c006413980160e8200ec00b0039014e0298ae6818b1c0409586a0812b00b424640158a8607aa005c25b012a031400a84fb001609fa00ac00b07820f4c12083890a1e08f425083e103ca0f041e7843f048e00544da409584b60254062c3c1048a0f4c11e84a1048e0f3c09c83e112c226fc1ff818f018a064c529886905da111204ac261048e04ec09c8095090a061204ac25b04c209040058367048a089c115820d048e098c23c824907920f4c25d83c10942091c09d861307d219ac333865b012a198a1f4c91f092618ca1b3c00b0801098612d800b07121424130401586120052130c3c1079e091c12d8241071210fc005826113720054184827e84c3096c12081e50017091c120800a84b7109412382350015092621e8366827f04fc5264247848e092413086188493091c1068249071206f4125862d04b2097c2be85eb084a18cc120860d086a12642704247849218b41c48633094a18640de83cf0782129c21f860d086a109411e861304b6185c1238a7884b7184c30c863308b229e412d83e907c22772253c4a504821092252c2650466092431683890c660f3c1e081d7087e183421a83c107a612841f08a528493076c12481d50c21124e0538620849306f41c484250c320924319823d092612661ba8620892718cc30983e10597085c16541cb87c606540e5448d815202fa23fc2fb037111ee1f683eb09cd0d6e11284bc858b0eac162835a828f02f40a34475805e2b2220cc3910b8910160e284188807036410244018c3204bc30143ff8c1a090411a8424803306f400c88bb0346264a090c1df02410e2611c8619048a101204ac49b01290d9e331824f0cb509fe31381330c310196044806484f30e5c23d426382760a4a0f2c6190c1a07143164143926e26740ca89dc812b12bc13f401988920ba40d381a51115005604a86530c9e10cc324400b84720f041e98143002a08cc11b84a10015005600a8237045a14ea00ac01907920f0400a849904c608cc3228653046e18fc24c813b04d22af427e84750c9a2a2432b81b50bd20e243208a6104aa03ec26b83670c8d025604a8677086e19ba04ac439086a19b200ac143046608dc1e984990dde002e0058139002a02541f081e484c70b2421641e583ca06640cb892e83cb21140ca884a8033050c0f28269046e08cc00c40c5937e06544b040198782002c00c83d3027211fc06284a104c6100c200827911960654468427984f2065407b87e884f303dc3fc4263827226fc4b088f1032a) (ReplayFast.packedGroup 6 0x32c39d4093847a08dc0d4830903520c3c04980990482037412280b481bb024c36e40b586ee1bac37086e90d621b7c1d981c50ba611c204cc30d0351024e11b80b5042e024c0d4809904f2049c1c781c9024203720e4c09304f20e3c06e83db0e5d02d60d48099024e024c13c80b4824f026404981d502ae0a4a06ec6fd05d61bca05ac70d0dda08440904099848a026405a80dd024e092c24b82170e56176c12086ba824f092c10b83ff014e1be40e282410d65037604c8245016a107c3c3877b048203543aa82610ad102d639683db0df5026606e80b5013213642238509042e125c16e40dd835202d404c84d9088e1424126809301ba1e1c3c883750801037606e826f080206741ba837906221e0a06ec24109b21d6c3c584350606294c059844305a6089c06e8aae8133026405a838f024e1cac1758740824f026412080b5024e0c943bb872e824f0264120824b071e085c05a849b05d60f5412f857f0a36087426984ab084209142848447044e072204cc099048a1e3a04cc43d016a06a424d82450131037606e8082813314243c98447147e09bc04c40b584fa06a4122824104e2092c09385bf095602d410b8405055a1caa05ac6bb06ea02d2093c245048209c41c78093064e085c1258227069e049c0de853f14cd09f60d48245048209c439f86c3042e092c528857f0a3609f42df84ab087d09f6122824104e2092c39f86c3042e29442bd853f071e024c193812782ae089c25a8205040e034420b8a8d024d09c6049870b0e121ad4247838f0bd216ac0ab8227040e081425580d106561c0a0d4c13f046e09f40d4827d092e0b5c19a80fb0126085c1c7824b04e21cf4256838485af0cd413e80fb0e72092c20282410d7d09c622b81d508d9024e049823d0d8e06de11b81b7047a091404986dd04e20c243704271836e08f404986eb04821ac41bc83e7060a021c2f78aaf0b4a02cc55f8a810dc506a611781a9066908be07d8728836f024c11e813e835303ec1ff86f6827f03ec37340cb83521ca2049c0cb027e024c1258217071e06dc1758a4d0c02160412086d107a21aea0dbc21704b21cbc05382410db5024e049830f027e024c065830d0496125c10b81b70e561c4421184d30a361b442bf80c2836f085c12c80a70482149a049c0cb027e03ec26c82590e52085c04982ac82b712b4239413f827e0c3c117413f845e0cd407d81e10196136438b815b01f61ca439e8375027d01861ba849d05ae0b6403081b6833706340cd422f845e08dc365422f846e08bc065870306ea1c242c183030be202cc2ad8aaf010e090429386b5031a29fa117c0fb046e1c1a065c27d061e032c12286d88197032c122873f08aa09640f0821704e21bec12081dd157e111c117445381f61b5221cc0fb0e75032e11b80ca84fb03ec122873a8197032c1848334819710e406581e1066a09143c284e90f120c343c0803f04fa1424223824d1411083e1078894819708dc07d80cb048a0c243c6433581f61c1a065c0fb019610e419a815b061e1e6a21cc0fb048a0c3c3c640cb846e032a212c0fb0e79032e21c81dd0a4e078412284430f0a1d64065824d084910f61228788887308dc121870a883f0f6c37643d5838a1b12192c1c50d7503ee21e832501f50e2e0e98223069d0dbe20a820a86c312b4258877e8597135424e8360849f09f40ce416582ca1d9c127877e829b00940a642bb871a114a135c2bb04d504ce1ea8002825b28d40ce40fb826608dc07d812d0d290af6221835f146506ae28d82ca81f703ec11b813281f70af40d5812d0266121434c86ab083e17a40ad8a610d5a03ec12b82830b9a0894032830b89560f720d5c12d0d5206ac35542bd847204ca0cbc2bd105e065c54342bd929e28044d542b9817a0ae2099c1330d6a04cc15e870b06161c041c5836e87b7126c10883da819710e406544a5839e142a24cc0e114e10b7e2ba85a305bd024e2558092884f10d43cb430b861604cc35a430b861604cc15e87090e1606ae1c581aa857b091415e439987321c9207dc0fb0d550ae610882b883df077c10881ee87ef0fdc3ae414d809617940a64139884e10ac09c43af89560eba249c9f90652241a242c233047a0af21b8c4350909073624f81cc83570dc40d5448d82fe09a223cca6b00e911ce25886fc88b302e439743ff842612c415643db81aa15b438d40d981b20822168c7fd01ee2352145c04105150b1e38b89e6851f0a3c07e80f30fad0a3e3ff80f1120507be0a382c703dd09c613884cd01a9035e06b828f028d091e1158a5e8187085c2d840c18182030c00e407f8d1a01fc1878687046e1a24123868f04720ffa123c4590a061a441b9868f0866125426d85e914c20e441ed82b705a21124123868088b308dc3478693047213fc1ffc69108660ffa200c497027d0b46168867c87ff08d4221800708b22192071c147051e038a13ac25704ea0a0a03fc07f061e1a321f3c439060a0f9c2f8407f87fe01fa137ca4d095a17f428d826e87ff090426e407f8d1a11e434786870d060de41ff85f10a3a11cc26c840108e201fa242c44d04e511e6348824509b911d60c8857688e7071433d446f85e20d0a22cc679011219ea22ac1c30e7d111610c86dc887f2afc26740cb886e1e3a004c009019510f63cf82370b51109622389b4883710e43ce44018866)))) (q (q (q (ReplayFast.packedGroup 6 0x6041f783eb07da10ac1eb89af12c626ac3fa89a1004e15bc4d2832b911a023c17c89ac862310a421582d506220c52192c7b10fde1f8454f881286230be417d842b049e05b40be8325074e0c42192c16d02fa10ac12783250655047608e8848865710ac1278200864b0be417d80a706220c8e1718358862306e445786d0861704ac38542d785ae2082183c4f916490c164a4856f0fcd0c0e1a88498826f12b41418137099509be1bc824f062e09ba175ca27141e03d441042e99062287c2b78a0485bf208416ec9f30ae2289a16cc82113e60b5e2b78a0e85a702ac2b542d1842612bc225424d849a03dc07587d4849b093446140b7816e1a5207cc8e501f2274212fc20104be0312167c56f10050b2e38c84d0858f268c4d3856f0ff1049e0938000857f21bc436856f0f4d0af63fa856f13410aee2238042856f00ec1848ad08143079c05042ad893e010a154c09300c90a9e2f38a92826b2c44153408f826a101c0df842f0a9e155c0478b1485470a8c49642a780d2082a152c2230a190a8e00083ab12610a7618780008537096435080a701790a4e48089c90652275a050c0a1142509fe11b869484fb0e0c13f41b7870606dc13e427f812609f6101806481c7038c380827986120002071c27900ca091411f82430d3a1b7407186b484f309e4122869c84f3000427c8381040604a434142718936125436e823f0e150646127825103221652137c27f02b902860508a3c84c31c64030425f849e27ea12dc25b025623b212dc201092a1aaa12ac49313d50676153819c84a30aa40ce4121854a067208ac121022905562068154847b0afc55041bf809e06fa0dbc1a1036d05963b2816482ab015c2808154845f0fbc145421b8dd208ec3ab42018d4604ac38141db8dda04ac34d419b8d5a04ac386415f82be067a0c8c37305bd063610d844482a704bc094869c821f046423e807e815f02b405780b98222043a042c381000100761b48319010a007205bc0b701721d3a072c15b00c9026612a83568003000411e80988003039404c8001155504fe24784970401049e184807e824728fc51784c3148104764d088af032e154c4d5410f88d201fa085c12b0d55039611b80999546066c08e81270eea2a8c085809909aa08b40fb8269021e061c0ed818d00c216bc2f480e5046604fa04cc10b023a049c551809909fa10940a982b681331dd4551822d15460474093825100c2136426a823504660994087813f013210d40ef8211092e17bc2fa85770ac606441f9411d8eea2a8c0858225023a06840c3823304d204fc11c843902460e2c55d411d95461dd4112810b060e04740308239087208cc09f83310247089427e8a89084a17a40918a6100ca0c2c2e6411d88a6043c1128233027e04740cdc239087104760e0837d06e216bc24b819b084a17bc08e85a508a20194540822e82a717ec2f58153045d093607887c6811b0ef4046421d825201fa0e4c37f059e2b8a0dfc407162506ae07588d6824303dc07888c4822b1f2c07587d881af145c14480390229034e4bb8987065223e205ec12f00fd01c6034820480c308740e4807100c21cfa038c239043901861be807100ca0e3c09081ab0e5602f418b80d705960184184872080e306fc3478121043a06ac1c981cf06a21cfc06983ad09fe1d0437f8a890df217a411280e114c201c42e640d3824208740df868f039e1cfc1a881ab049a13fc54487410bd21bfc53086f90b9a0384069424d8356048410e81bf0d1e073c39f872b06fe1c8419181f70d8109261cb825a843b06fc34781ab03c2000455841bf825e06fc38441d589fe2a920e7c39306a209b20e4c2370d5106ae37481ab04661c220dfc23702521aa20d5c6e904b208f455840d38956092204ec0d3149a027415d418783a6114c0c381d304721b620c3c1d703a61abc0c381d3037a1b440ae85f10a3a10d4238830d0d9906a61dc8684830f076c0e986d682e30fdc0b88437084d05c620d879482c308e41af414385a203f407c87c681f7086c19a40df81be067203fc0fb00fd049e07d86f6824303ec39c410f81f61afa085c0fb0d4d037606c80cc81970e2414440b18162067a05ac2370a1101be03783010bb902c621883eb030d029e11e800081070c2428b400180020c3c049806500020d44122844704822afc18482bc80870ba424885b708b628b2000c001048a03ec21086e7016a026439481ab0bdd000607d8245000208341208717044e03ec37387070d7e1cec04c87290dee092c26a85ef0bea029c0ef856308e900060008245016a0372000c0fb048a024c032850b088e1c5c00081cf09662752000c24501260194000807b0482042c082804300720a241c380770105010e07d81050e2e111c285839b0a1e010c03c807708a212cc05889d9138a0a7424489cb021e0cdc1ec85ac808703ec38b8447073605c40b083a1096602c44ec89c5133a0a7406589cb066e0f62000c0fb0002024c03282450a1e09042238717094a12cc058880113b20a8c4e284830912010c0a186be800303ec0498065048a142c2878461048203a414d8353022e038425984470e2e200400089d8816303ec38a40838162020a06ec0fb088e0b1a000c0010a52170422d84ef13c60ff41ef8ac5126e010c4e240cb81f61c1c35f81bf0da902d607d86e7042e1c1a04cc0fb0dce) (ReplayFast.packedGroup 6 0x69c0d1898a803f002417d816d02fa0be40dc801f0856012412786d08093000418486ce805b007c1778049002e15142b08195005a0004017800905f605b40be82f9061206e443186cf038e09641884049805a0bbc00483f108520be41428950805b0bbc0178009085601240238053009e03a401680e9074e0c8a029c01f0092009c00482ef02da0fc400083ab125601b417c895e80930024077802f03020fc402481250f9901262108009052210ac0ce85990bc203bc177801f0302083400b854114d200041d580a90fb2014c268402f803e00bc013800905f60bbc0b683eb0092222445280ef10e203c429782f91165012600f802f004e002417d82ef02da0fc402a8877110e005c077854910d614a40248b0680ab007c01780270856002417d82ef07e20ee417c805505320ce443e8149114d0156025806d10fe0154439406d80961194297812f136d0156078804e805f007c00482fb05de05b40c083f107d61eac3d487b3002e15042e382f905ea1ed200fc02f00120bec177816d07e20fbc1f5801f10f2225c441819515720be444c401f805e0024177816d07e20fbc1f584290856007c49f896f004a0a44210812113e6165c07785d500c224242ac846a803f00bc023801f00120bbc0b683f107de10ac1dc8055004a013c1f180e901e21504534806d160a0a6419c89f912da102c2ef406d91ee241c2ef82c508160cdc4854055927a03bc09288f2809f009427683e2805f002417d82ef02da06041f883ef07d61f743f588090f5a0654027854705f2202a00fc18107de204400f800905de05b41f883ef12ea25040ca8ab905d9007e1f783eb14090026177818107e20fbc1f58429077a0024017801f127627b4402802500960f8c2a4852900da007c1f78009085601342dc89ea803f01341f78009030208c400f83ab100d007e17783eb07de0604004823110120fc43ee819507da01341de8429005e0f5c0308465101602fc40788070302203420683010f5a177c2a785551532163c0f58aa7028201543e0801f03c21f440868ad68463013400483ef07d608c40a289f2846301341de842907d60fbc1f882ef001200bc00083ab127a00940ca8ab907c61504534858b041d0136004818107de20444f783eb07de0024502800907e20fbc4a083bd08520fac1f783f105de0024017802507c6150453484df0b16226c1808a06805f05b40c0896f0fd6249401283e30a821524554852912ea05b44b581810fd625b402683ab00c211944b880bf060225cc4418409007a0a5c074832705890026177816d07e20fac214842b001215bc013802f0462249c4bc80170a9214a4142897b12fa0eac016830101d200f4442428588ca0182118c02f085600242b782ef07e20fac11882a50756288426f854f15320a12152c009009600bc01382a50a4a00b4036c0e900d90a962148061005e0024215856f05de0fc41f583ed15320a9450d8945005a07ac08688de854b005c2328946846300bc0048027085615bc17783f1060208c42a78555153214a415283ab05aa005c15f887a85ab00bc0048027085615bc1f5889f057f00b4074803c854b0024215856f05de0fc41f582859296005c50f4231805e10ac004856f05de0a140008301054a289417982fd074e22841dc83bd001a07d411884be854b102c2dd88a0850b00bc0a2c3ab000102fe56984ef054900be21580090ade0bbc0b6818107e20fac1de82d712ee250c00b854114d2137c5088a170602227400685df03ea102c5698a1480130bbc0b6818107e20fac1de80090fbe1fb440a8331002d00b6215835c801300b40b681810856002401787ef021a0d74054c18102da0eac3f94009805a06041f8842b0a8200243f0810d064a0d72004c2ef03020fac21583d70062167c00b8145169e063c41081e10f4604341ae803b06120022017c42b03020bbc1f78a6915ca07d420685df00ae020455482bf03960c9c1ac8aed0f6100b6177816d03020fc41f583ed085602a4017802d060a20643f8882d07c6004456385410f6e29a40408301106502a63e187bf0f7a1f1c02b803107c600442a087a514d2020418087c8805b0bbc0b6818107e20fbc215831d066a0a140748227017e0afc3f787db020e00b405487ce817f08ac0c083f1085210ac2a0858503d602fc3f082d5062a0e9c1d5847b157d0afe206805714d22aa457280810bbe072c19385e7057e0c044118835020e07f43eb42bf8f621ee408381fd057d0cd6177816d03020fc41f583bd0fbe1fb440a81eb0663150453485c705ea205c18087af001a177c0fa840b10362b4c40e42f588ca10bc0d28407089d0a1618e802f05de05b40c083f107ae0bd414285850b1229a428c81eb0fb6015c20685df01021ea418087e485eb10ac21482d5062a0bd40c083f10fc20c961d587e885eb0b54214842b062a0bbc0b6818107e20fac0f5854114d22aa417a82d70fde065402b808115da0c9217ac16d030210ac1d58359064e1fcc0e5c05707c103b623281ca812b0c74076809485df05f40b6818107de10a4215833105f60af419a82c705de08b41ae42ef86020bd41f783eb0a1e091418a824305de06d42fc433588560fbc0c0817d06620bec15e83ab058d0af615e89a4866300040be818107de10ac19883ab058e0cc4077817d0756223c09288fe86630fc40be82a302da)) (q (ReplayFast.packedGroup 6 0x442a08a2314d200340fc891100b600ea031cb251256265c02bc1e704ba0d7c11d86dc808f10a4030842b003e013c1dc842907da0fbc1f8804900320004184802500ae1194023854f1532005c440830112bd015e1f883ef0546223c16381e507a608c44264047804a10a400f804900020c241dc842b07da0fbc1f8804f00321194023830100e2257c0f283d30462219a023c01f07e210ac45088810ade005c3dd854102de2aa4445805700e6014c45f40258852007c00083ed07d60fbc5048b2506120d7c11d8abe80330bec17c801902de01a402388111346250444d8a07004a069c076404785e20be4030806308ca29644af88371176011c51d80ef00db06bc07d4063854602043fc80310a9214a44d9854b00fa23fa00cc1b9003201b4031892b12ca265c4c981e7032a11943a5823b0dd1018e0478099080e06fc031814f160a07ec45f40999376296445d84c5001a296c0fc8b051241023e2a785511532172c040801705ea257a040c2a314ca26fa036c9751346226c50382f50b9e06fa027c049003e00241f883ef07da10a4215817f02d2013c4088a0912ea250401281e30a8229a455480751416014c4f782fb05f22c140318a0680a70ee41de8ae51566072a027c3ed07e20fbc027806d00aa02fc3f4881d0062078c02b805280e328842b7883680a715045348aa900e62b940e5883b03ea0c9c2f3404f80020c241f683f107de0ee417d82f9009e009c0298a3b14b2257c4c9854b00960a3c077405385f60fac1f68001164a0fc41dc8071008e0204495899706be03bc074805280e322b4440854b00e102060df85550a520efa027c7bb009e1fca038c07100c6265c445804701f901c62a78555153214a40f183bf1179018e20381bf169221d2024c42b0852007c00483f107de0fac1f683d713ce24e44e389e1006201244cf817f02d2200c4b4856f139a0bec17c8893011e2792024c939002e15042e3804902de200c2b789cd05f20a144f2404992d20bd44f282f90602048200fc0010756007a01dc1f3157d00be05a8060803f0fb41f583ef07e20024017803b02de05fc1eb801f054626ac4d789a112c600c40f1854114d22aa402489a505f60caa024c3b9077a015c57281cb00e607d419384bf1361007e21483ed07d60fbc1f88009003e0004017803b02de0ea427f83d700c6026402489f7127a27cc4b681e7032a09742068141043615042328a690bbe083a024c42907da0fac1f88009003e000427f802f07de00ec1d4816f00c602640388081146226044a78a33034a012204cc099141d018e1ce82f905e2018c1a184f68133250c509825d032a079c10d8465142213bc2628a14810310a41f683eb07de0fc4004801f000200bc01d816f09fe01c404c808112a211940ce408180ae0ee41de80170a8229a4554808115ca01cc0e581f50b7a28e204cc9851252260c0f3819508ca097410d407189de0c0422e8527031e01c404c8a9f130a13144c3409991561314454407192a613144aa403b82de05fc4e88933138626644b380170a82171c17a89d305f20c044e48011112100be0008309075210ac00483ef077200ec3fd802f016e045c231807e807700041d4801f09fe10ac00483ef07d60ee401d82d905f202dc08b8099079e01c205bc2f7053100ee0008309003e13fc1f683eb060e10a401d8061048202d6062843306161aaa029c07f0476063201dc30706120d7a00fc2c500a608dc029823306120eac02983ed07d6007c00483f104ca08d405a80b700760f2409940b780120fac1f683b9077a12e409940b5800e01fc0cb80c9000e216c05b848b0af1014e00f800907d60fb4214850d0a1208fc12283ab061204cc04683c9007601fc06480f880770c0c070816f0409007e214801f07560afa00fc429052e0b14184803b047e09141218503000e007c2bc805302fe028405a40538612007c2bc83f107d6014c0b48150816b149c4244053800e00241f88429030607740d080b507ae13143d08843108e217c029814c82a30c2400381970d6102860bf816f014102d600383ed10b9007e1f783ed085210ac05a817f02d207740e3801f05f606ea05ac42907da0fc41f7842b02a202d42938a97003e071e24d820082a310a41f683f102de028429380b58546079c4d740a183d606d201dc2c50612002421485090076043c05a817f02a208d4003403b8852142416280a10076071c284830905a9071e184815187a60582050c4290a120b141848395052e0fc41f683b9077a05440e382a5015a02ac56f82f10036019425c80a108750a96066824105490b560eb8160858b10a415f429788520a5c15fc5070472143214bc429052e142411a8309054b10a40b04297861200241f883ef048a090c00389c31266213c118c2db03321ae20f5c3010365071e284823506ed0676214806082a308fc1198508824327344b489390022224a024c049005103f607e80ee808b0fac1f68a1b008a15bc41640ef804a054205fc0bf138e25044f78025069102fe03680270ade012c4e6894b05fe078a02ac055107102a6013856f114227344a581e30a860efa036c97d0ade1fca02aca090ade288a029c1f50791013e4018837107220443f481bf009300c456d402f8ff6270c2b789c8805b15bc50b401f93ee284c2b78824801300b4017800905de05b41f582f9003e) (ReplayFast.packedGroup 6 0x44c084c09505ed01d603a8365067a03b406e8099029e0374084804282a700ec100824f02a501d603d80ff01ba03b41a5807505e209e4084812f04d2097a0aec0a501ba01ec0ae804d00c21c64506415d814a01ec06e80a7040227ac5068719049e00ec04f8060814b0a74004807b01ba10b420989eb00f60024216841300a6103c06e814301fe05bc0c0817902fe26944bb89c9128623745088a150b2229ac0524153888e2afc4fb415188260a74036414f83e213920a6c98f03f207ec48b414981022a2a0a3c0ed00da014c1a3414380da014c1db40c58402093c0624141868a010a00dc41d0559000600d8000804f009c000413b86060002014c029000104be56f800080330064000412d84fa0002094c2b70001048612480008237057c000410d83920002083c1cf0001040610180008107020c000403f807e000207ec26d000103ee1e6800081f306bc00040f783620002077c2b50001033e067800081db0e4c00040e18746000206ec351000103661ca800081af0d5400040bf89f2000205bc505000102d62818000815313fc000409f8626000204cc3ad000102561d48000811f0e9c0004089874a0002040c37f000101f607b8820803f039400f407580020e0c237407385f211fa038c2cd025901b6004842c80370c6400d405b80020d4407082270606161c03c805b00c60ea411b8233041203342378af480c709a40b3820480b70004070830f00ae000405380e106a20c2411380d70402018c02d89f080c7000438c830f00c1016e127803a80af089c004805580a60dbc216405380122a4a025c07f00a608d4030803b04c617cc28f843300960dec08d8001009e001c221808910ca047c27f845880a70874026c2a10001012e009829d00c1004e01d837b086609cc226844900760ecc2f48a610a7e10cc23085cd002612b40324013825201fc2e684ab0002046c01d835100960fa402680d10832027c0e8804f000e110c04488650752004a026c001025201fc1a8811b00760d3417d81d1009e001c22180891082049441e404b844a0f7201dc03b0dc2012c1198700807700ec380804b82560a6a01dc03b00fe04a4025403b8e3a00ec025c2370d4100ee000803b0de208e4391822502ba17bc2d285e914c2078408d814700ca07541a880e10b0e1c9408b85cd006a12ac06e403b83be084401d8723046e0a04350403b8002140c0e7827d00ca07bc3504027903a00ec189802700a627ba013c0e90ae2009c0268a19139a0024549842d144a10544be804b15d601d2026c10d11c2041c4888571143205dc4a5804d04560254216832f144500ee40e803b139a014c4f78571143201540be8057134d00ee40e805b11c20004106805313de15c401d8a19134e00240b9805502d2252c549897d0b2211e4512405b8002083440e81010a2e24444f78571004e00ec50c807d134e002402a852302d22a4c534897d00ea289201dc1bd04d200ea02bc061001206040b68177103a25f44a5842d081e288423284df143e153c2208a990275015602989ef062612042438477143e269c5108055030220740b6817712fa05244a54055957a00ee01d8701049e1c0a029c05314320c24550405383160b94199894b10ae287c0cc804f033e1c640ec806080a31da40048184809f012402886b48093012402780650d76000402986b303aa1b1412b8391092a01542f48a6109ae12ac11b869500ae09dc09480e10cf5015e34a80010d76014c35981d50d8a095c1c8849500aa17a453084d7095604a433d835101c2089406c836680ab29bc13f405386ea08dc34a823305721ac2027c0530d6a013c11986b080a70964028c12b0d2a029c097867a809f013c33d80930d2a08e43618a890bde16940a386ba809f012410c804f000201443628237079a0ebc34a405184320ec413f404f892e012611c86c2808f1c8c35580890d8501160a9807e807b276c4e38535139900ee12e89cc8063273416789c68053140c0534025849e0c7a00fc1610886000a00cc3ab0019005e1868000802317f438c895a801b27cc5138535141d0026006823507d6004400c80170852007c1f88009001a000418483bb077209a4119817f030e074c22f802500fe050c11b80c8804b00040db8007004a0e644324025800e00943748579089a2182012c9e103ce2572008c429003e0024008800c8033007c004800d04d210a4006800106120b5400b8429003e0fb4004800d07d610ac1dd83b904d205fc0b4818703a601144c6845f05f6292c0d688b4802f007c00684f5085200241f783eb0856004424682e88023000418482d504d10036024842b003e0fc41f783eb07da00345028a5312ba00c40f185410a9229a4294801111720bec18082e9143e293c0bf816f13722cfc4c84011802226e400b82e9143e05bc4c8840d0bbd005e17c82f1149e06fc4c8816f00d220c401e806d146d00460bf816905d2264417c81bf149d0036024801f07e20fbc1f6842908560ee40278019004a011c0068081134e0b1c2a0805102de29a4554896500e6014c4e0400d808e027c0128429003e0124000830907d60fb459283b908560fbc1f88009009e006400680550152015c3f4400d808e0094214801f0092000418483eb07da2c941dc842b07de0fc4004804f003205bc03181a3001a252c014825d0aa22a14290400d802e))) (q (q (ReplayFast.packedGroup 6 0x1634005800100ca04b4006801b818a0952006c08100f61634005812d0036089c006401b8002002c032807b01020db4096806b053a044c059820100c2031418b83210b4e166438c8250801b000414e82a700e9002e06e800f02020a4414f400184720a7400080a90466111c55f823504f2110c1af8a52800308d4000800d047208b400580d7053a0514134820702ce09e4221835f0029000613c82350016000404680d7053a014c0068239045a027c1af8287002a041409a801900c5003611c8001053a039425e800d04f2006a006c00d0015006e221835f000500360a281f680170004032829d00160aa411c800d04f2075c01d80490886001c0b0885b008e09d41cc400d84720a740908233046a02042238abf08860584519400b80020aa4116829d04d202d400582350092018413c803b0886001c0b0801d135607041f2400b845a08d400082690086002c13c801e8017003411681b5036608d40008269015202d4154829d040e100c0468a9504f2002c01b801a808708b411a800104d209e40ab801f815212f400f40318e3228b200ec35f10b5006e003811a801b00740068225046608dc08c82d3022d003601880fb0036005c006800100d20174032403184f2007400085e7002e0a1a00dc00d0036062200ec00d000201c401880a90112025413c801705e201a400e836b022e02bc5828067040e039a018c017003609a4006807109ea007614e800d044a0984000835b01ca28b200dc01701b203f4000800d003a01a400d809904ce046408b80ab160a019c14c80e7078a0ee410f84a10085006e00080d901fa003417c8095019e00c408b801b053100c600680d901fa0004114835b088e048a00ec00104f20034038801d012a026c1438083023208942f38122803b09e4006807101b20004090809904ce046414583b5011a010a006c01d001a0a7400b803100d9003600e822d04f2005c14e816b01f2003200ec2b102a10036016806080030374000829d002e08b413c814900da041c24f8053046a05840994001846e0004116810701ba08cc15d4001816e08b4007829101ba00340898001006a08cc066400d816e08b40068269012a01e400e400d816e003c148827900e6003205bc22d021202dc04080e1020102de06e81170212005c4ef80b702d1042606e81170232041c13c8447002e145c0a0807081c309e406e8117002e02de4ef810900e1007e05a80b701f6007a063c31906b102b629a889a813f144c1e584b880fb0fe434e405d897a056c0a7404182ba0192010c14502d9005600a80c700420bac0a28a4501ea287a011c08f01c2145c02082e705c214dc1b583bd00fa02b406e831a8043008400a82d9028a0ba2010c3ef021e008c13c85ed004201fa011caa1021e005402e809f00da00c4011811902ee046e0cb819f009d043e13c823c818f005406382d9021e0bac02e87a302fa05dc3fb811b0fc6064c027410f802a031c17582d904f203e6117810e818f0514418407d808202b453a80c6802b00540a8827b05be01f40b987d505f604943d9407d82e615c417d83fa802b09e400a82f100fa001407c8aa1144d01f614e8015014a27f200ac01500fa2022086c279013502e613c8b050a2e02e203ec821030a0ce403e8517049a05e203ec185065a043200ac17500fa00540c2c2790009060e06c82f106d5005600a833904f2145c126407d82ea005413c8517004301f4472401583060ccc4a7818b10b60bec13c8083114a026c4728021002a28ca0c1c27902f301fc06e800482eb108416e8145140905ce04780e109460bc4560836a82e30b042c6416d941628942b7883a814b104c036402d857a00b40a982d908ca02920b5c40f00d905a64148a2f0ae227ea052ca11014a27d2013c02702d214d407a881082d320ac2b789fe805b27ec016882882bf29542e64153828a054a0aec2a9010d054e0a980b7016a08d4221415389060524241815302ba0904221415d848a054e1fa848300e9053e4138a2d01ea28520a4c06d0782090c220412f810e00ec100824f13f1047634b812b0d95036e05b8a92814b15bc4114087895a066a018c0db010e121c20a840f04f200c4052811d017e00a401d819b00c212b42578201049e25b44f589f5089a055208ec17f04f2121c1e080a501b60b64076c0a7005d00c60be83b904f2036404c808502fe0a1c043849f0062131451f40db81b6121c0bf81d701da041c0d482d904f20d7a076c1d702fe036c20880fb010e121c06c827901fa0f0403282d9095a05c206dc3b902fa05fc2f68118814b0b0c11780a4810f10440bf8087104d02960be810e810f28542b789f9077209e41434077930e26142628966801f003c039c07b00f2013613c8288803b03b406d8341162d003e052807b01ba003c0b3815d05f20074026818705f609844bf8a29035a228a00ec27902f601cc05980dd014e01ec03b807900d6007404a825e80eb0804030803b0e32093c4f8401d85f60bc414e80ed013204bc00e820100c200ec04387190321003603d80dd01da03f402681d708860d7c006407380f20374076811301b60cfc0a4815e801f02940ae827901ba01d40a780a700f60be40af822b02d605d414e82fb00e6054c12180070a4e05a4007811c82d30e7c100415f81ba029c03d8113067e03b4178812f04bd053e06e822d04d2) (ReplayFast.packedGroup 6 0x2e00182330079001606c829d00c2001404c8365028e1c645174005853a001c001827900c20014004c72d002608dc3514005853a09e40a983270006001c01d8061049e00140b08719001627c4018806d014a07340b5800913f20f141e1841513d612bc008813100ed002e0018279007e2a8411d803c800b09e401d824f002a16344f94003853a002c381800504f200ec03080030e1610cc24a8024800709e4001824500890016005827900760dcc3814003853a001c00582790076018400180930d3a0014007870b0e26098a007c29d000a09e401d800b0006024c34e837b000e018425680170e320a0c09b85fb0bfa14e428d823f0596090c36e81e9003e047a002c00709d2008a001c065053a001c0058061002e016c3768719095e17342fe851b0006006c10684d08007036414e800b000e003c042801700b61bb4257806104f2001404c803b000610dc12186b480070a7400b8153002a000c17b858d00a60062007c007001609e4014801700b61bb427484af001d001e0038027003a08e43a1401d853a001c0308279007610cc3978495003a19fa003c027046a0a7413c8027000201fc07d84ab046e08e4054806100920d7c2218007005604fc43282330af100ae14e8279000e110c1af804710c9009e005870d004e002c0718702804f0a7413c803b00161c2c1bc806108661c0c138802589b600762f785f10b4a166c00b829d04f200ec1bc806108660092008c29d030209e4030813902fa05dc016828d0235002e020829d003a00440958259014e0184013800b009e028c1c881c500721a6c1138091005e04ec015806501821ddc34c400b803a01bc12c800b014e04ac0138b19053a018413c803b0b9a17ec2f583b304861aaa013c259014e002c0cd401d82560a740058259014e018435686970386113400b871902c5002e095829d00c209e401d8259014e0014077810b076617d42c085ef0ac617a42b383790022092c0198699080a085c24b808b0186013c0de811d02b201bc0ed81df01aa0aac0f68065016604f400580d109d607fc255814b0d3e009c00e80b080670a7412c80a70496018413c803b000a03bc08583b30bde16941bc820104b600cc0ed822100ca09bc54080b3006900ce14e806104f200ec1d985f50b02084c528823b009d004612c80a704f2001c095801104761a62008c29d00c209e401d8259014e001400880ef02160ecc2fa85810bd2159c1bc824b012e001c04580c3037a047458483c700de12ac09480330e8e076a008c29d0256096405380610336005c0218699042e012c02d8065149a021c008404b853a0964053812b00861a6410b8061002e1c640cd839103b6071c14a404384f20964053823b000d010613c80bc807b000405d8001157e111c06488e68073094c16840378446081a019c005006500d600282468063002406d402f800a298a005c00b022100ae00281188037001400d40298002029a013c29d00a1008e12b824b0e19007e03e803a8037002c08b400d805200340138023003603a4015817b005e0a7400f82f901d623a446888ef08ce018200fc0eb003e2382017c03500b20acc0178125015a22c2017c125114100ae074800d004e008c00d802b006a0acc079803c805700ac00d400d8046006c0068029030200ae07981aa8053008c0058126801b008c0068127004600340c0803500b2006c07981251125009e01180390099008e01380050046009c002812700560a7400d8031005e0294029841502da03c440e80290fe500c6013808f000a1084018402b804e023c14e800500da00ac018c32301bd00be078882a8057009c002802380460454093402983fa0ca40984027804e05a45178029105203d405c8a1680530434091402780520a740158065004e014c520402b853a050a014c151142d006e13c80170036247448c8029122214d407a802a8053023c002818300520b8c063805f116d00ae486858d0fb1006e01582c9053a0604052806d02d6006c029817f120a09a448883b9082a248449188ff04ba015447d81a506c207ec0aa402b853a1f6400b8919000a029403f8911022a15bc117890c80531f6400b8571123224340148279022a05e2014c2af004615c4486402786522462010c69b00961bea00fc8db0a6a23a200ec1030015003607f800a800b035c002829d001a051400d400d81ae001414e80a504f22a84029800d0042000406e8040800b003406b8004801b0414006400581ba000414e80a704c2051413c80c513fe00140a28279011e0004053829d004e0fd4135802f0029002e03d800a801f00040cd829d005e1a740af870a80170074148800f0a66003413c800b00be29f4154806502a6000414e806104c200c45138087017e03b200ec29d003a014c00e800d030205bc000834d00ca0a4c105817f0056034c12e814d0dd90076005800d04f2054c000829d0b1a006400e802900e90076000829d01d900360a2800b802e09e4005800d02e204b4000829d04c203144ff400d819604b4000825e80170284006800b00f60004032812d00d60a74130827902e20314128859314c227fc02b801b02ca066c0ae838d09ad006e029816b0951003607b800b00f6006c299800c8037020403d858d06c6002c0008065025a006c17c84f1025d006e03d80810b1a002c0008065025a006a006c08100f6)) (q (ReplayFast.packedGroup 1 0x403f809d000d00160028145000a000c0068339067608dc14e80610e32001c0018279000201fc005806d1542105401b8021042a12bc4f4818102d9) (ReplayFast.packedGroup 0 0x2e000c11c829d04f2000c00380610012001403282790006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17913 : (runProg 6 (evenMask 217) (s17913,get4 s17913 0) p17913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h44 h60 h64 h72 h79 h80 h84 h94 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s17913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6836,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1383,Z7760,Z1383,Z1383⟩,(R u49 Z2579 49),Z3886⟩,⟨⟨(R u1 Z206 1),(R Z7094 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1735,(R u104 Z2878 104),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z595,(R Z7346 u44 44),Z595,Z595⟩,(R u104 (R u103 Z2013 103) 104),Z3305,(R (R Z4850 u8 8) u72 72)⟩,⟨⟨(R u84 Z1035 84),(R Z7613 u44 44),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u109 Z2358 109),Z3619,Z5715⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6864 u44 44),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1442,(R Z7793 u64 64),Z1442,Z1442⟩,Z2628,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z7144 u64 64),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1828,(R Z2994 u124 124),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u94 Z714 94),(R Z7394 u64 64),(R u94 Z714 94),(R u94 Z714 94)⟩,(R Z2158 u44 44),Z3339,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z1148,(R Z7645 u44 44),Z1148,Z1148⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3677,(R Z6724 u44 44)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6927,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R (R Z7832 u44 44) u64 64),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,Z2783,Z4314⟩,⟨⟨Z488,(R Z7181 u44 44),Z488,Z488⟩,Z1859,(R Z3050 u124 124),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z905 u20 20),(R Z7530 u64 64),(R Z905 u20 20),(R Z905 u20 20)⟩,Z2231,Z3488,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z1205,(R Z7687 u64 64),Z1205,Z1205⟩,(R u113 Z2510 113),Z3799,Z6754⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 Z1643 94),Z2840,Z4462⟩,⟨⟨Z548,(R Z7264 u64 64),Z548,Z548⟩,(R u104 Z1951 104),(R (R Z3182 u30 30) u64 64),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R u84 Z1018 84),(R Z7565 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u45 (R Z2312 u13 13) 45),Z3547,Z5508⟩,⟨⟨Z1307,(R Z7726 u64 64),Z1307,Z1307⟩,(R u49 Z2528 49),Z3862,(R Z6799 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z7767 u64 64),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u49 Z2589 49),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z267,Z7102,Z267,Z267⟩,(R Z1760 u106 106),(R u104 Z2886 104),(R (R (R Z4744 u8 8) u72 72) u106 106)⟩,⟨⟨Z605,Z7357,Z605,Z605⟩,(R u104 (R u103 Z2058 103) 104),(R Z3312 u124 124),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u84 Z1040 84),(R (R Z7617 u44 44) u64 64),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u45 Z2385 45),Z3641,(R Z5736 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6868 u44 44) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1451,(R Z7819 u44 44),Z1451,Z1451⟩,(R u84 Z2667 84),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R u1 Z408 1),(R Z7155 u44 44),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1844 u40 40) u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z7494 u44 44),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,Z2209,Z3357,(R (R (R Z4884 u8 8) u72 72) u106 106)⟩,⟨⟨Z1160,(R Z7667 u44 44),Z1160,Z1160⟩,(R u104 Z2475 104),Z3715,Z6734⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6975 u44 44),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1555 29),(R Z7842 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2787,Z4334⟩,⟨⟨(R Z508 u106 106),Z7212,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u104 Z1863 104),(R u60 Z3067 60),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z934,Z7536,Z934,Z934⟩,Z2237,Z3495,Z5422⟩,⟨⟨(R Z1223 u20 20),(R Z7698 u44 44),(R Z1223 u20 20),(R Z1223 u20 20)⟩,(R u113 Z2514 113),Z3820,Z6760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7035 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1657 u80 80) u95 95),Z2853,Z4540⟩,⟨⟨Z565,(R Z7282 u64 64),Z565,Z565⟩,(R u104 Z1964 104),Z3211,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u84 Z1022 84),(R Z7587 u64 64),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u109 Z2322 109),Z3574,Z5593⟩,⟨⟨Z1323,(R Z7732 u64 64),Z1323,Z1323⟩,(R u49 Z2532 49),Z3873,(R Z6805 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6847 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u60 Z1417 60),(R Z7778 u44 44),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2603 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z282,(R Z7121 u44 44),Z282,Z282⟩,Z1765,Z2946,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R Z613 u80 80),(R Z7369 u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u104 Z2067 104),Z3317,(R (R (R Z4861 u8 8) u72 72) u106 106)⟩,⟨⟨Z1096,(R Z7626 u64 64),Z1096,Z1096⟩,(R u45 (R u15 Z2398 15) 45),Z3651,Z5749⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6877 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),(R Z7823 u44 44),(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,(R u113 Z2708 113),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z7162 u64 64),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,(R u104 Z1850 104),(R u60 Z3009 60),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z7511 u64 64),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,Z2219,Z3382,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z1181,(R Z7671 u44 44),Z1181,Z1181⟩,(R u49 Z2491 49),Z3737,(R Z6741 u44 44)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6987,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z7846,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R Z2811 u39 39),Z4356⟩,⟨⟨Z512,(R Z7237 u64 64),Z512,Z512⟩,(R u109 Z1906 109),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z4819 u8 8) u72 72) u106 106)⟩,⟨⟨(R Z959 u20 20),(R Z7548 u44 44),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2275,Z3501,Z5439⟩,⟨⟨Z1229,(R Z7713 u44 44),Z1229,Z1229⟩,(R u113 Z2518 113),Z3826,Z6769⟩⟩,⟨⟨⟨(R Z165 u20 20),Z7063,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2866 u40 40) u64 64),(R Z4655 u106 106)⟩,⟨⟨(R u16 Z570 16),(R Z7291 u64 64),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u104 (R u103 Z2004 103) 104),(R Z3258 u125 125),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),Z7593,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u45 Z2332 45),Z3589,Z5621⟩,⟨⟨(R u94 Z1352 94),(R Z7748 u44 44),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u113 Z2552 113),Z3877,Z6815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6853,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u60 Z1429 60),(R Z7786 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2613 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R Z296 u72 72),Z7133,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1815,(R u60 Z2961 60),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z617 u80 80),(R (R Z7382 u44 44) u64 64),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u109 Z2122 109),Z3328,(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z1114,(R Z7636 u44 44),Z1114,Z1114⟩,(R u109 (R u103 Z2419 103) 109),Z3656,(R Z5845 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6882 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z7828 u44 44),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,Z2754,Z4062⟩,⟨⟨Z472,(R Z7166 u64 64),Z472,Z472⟩,Z1854,(R Z3046 u124 124),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7521 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2224,Z3452,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R Z1199 u95 95),(R Z7681 u64 64),(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u113 Z2506 113),Z3763,Z6746⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7016 u44 44),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1606,(R Z7850 u64 64),Z1606,Z1606⟩,(R u103 Z2823 103),Z4374⟩,⟨⟨Z541,(R Z7250 u44 44),Z541,Z541⟩,Z1934,Z3158,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u84 Z969 84),Z7558,(R u84 Z969 84),(R u84 Z969 84)⟩,(R (R Z2292 u106 106) u124 124),Z3527,Z5462⟩,⟨⟨(R u84 Z1240 84),Z7720,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u49 Z2523 49),Z3830,(R Z6778 u64 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z7085,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u113 (R u65 Z1705 65) 113),(R u104 Z2874 104),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u16 Z577 16),(R Z7325 u44 44),(R u16 Z577 16),(R u16 Z577 16)⟩,(R u104 (R u103 Z2009 103) 104),Z3293,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u84 Z1031 84),Z7600,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z2337 45),Z3613,Z5648⟩,⟨⟨Z1368,(R Z7752 u44 44),Z1368,Z1368⟩,(R u113 Z2557 113),Z3881,(R Z6828 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6838 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1394,Z7761,Z1394,Z1394⟩,(R u49 Z2586 49),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u65 Z221 65),Z7097,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1736,(R u104 Z2880 104),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z599,Z7349,Z599,Z599⟩,(R u103 Z2015 103),Z3306,(R (R (R Z4852 u8 8) u72 72) u106 106)⟩,⟨⟨(R u84 Z1036 84),(R Z7614 u44 44),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u109 Z2359 109),Z3620,(R Z5718 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6865 u44 44),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1444 84),(R Z7795 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u60 Z2645 60),(R (R (R Z4024 u8 8) u72 72) u106 106)⟩,⟨⟨(R u103 Z342 103),(R Z7152 u44 44),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1834,(R (R Z2995 u106 106) u124 124),(R (R (R Z4761 u8 8) u72 72) u106 106)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z7397 u64 64),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R Z2159 u44 44),Z3351,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z1154,(R Z7651 u64 64),Z1154,Z1154⟩,(R u104 Z2466 104),Z3708,Z6726⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6952 u44 44),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7835,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,Z2784,Z4316⟩,⟨⟨Z499,Z7183,Z499,Z499⟩,Z1860,(R u60 Z3054 60),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R Z906 u20 20),(R Z7532 u44 44),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2232,Z3489,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z1210,(R Z7690 u44 44),Z1210,Z1210⟩,(R u113 Z2511 113),Z3811,Z6755⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 Z1645 94),Z2841,Z4470⟩,⟨⟨(R Z561 u79 79),(R Z7272 u44 44),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u104 Z1961 104),Z3196,(R (R (R Z4831 u8 8) u72 72) u106 106)⟩,⟨⟨(R u84 Z1019 84),(R Z7571 u44 44),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 Z2313 109),Z3566,Z5521⟩,⟨⟨Z1309,Z7727,Z1309,Z1309⟩,(R u49 Z2529 49),Z3864,Z6801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1410 u89 89),(R Z7768 u64 64),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u49 Z2590 49),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z268 u8 8),(R Z7106 u64 64),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1761,Z2888,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z606,Z7360,Z606,Z606⟩,(R u104 (R u103 Z2059 103) 104),(R Z3313 u124 124),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u84 Z1041 84),Z7623,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u45 (R u15 Z2386 15) 45),Z3642,(R Z5737 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6873 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1453 84),(R Z7820 u44 44),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u84 Z2670 84),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),(R Z7156 u44 44),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u104 Z1845 104),Z2999,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z7500 u64 64),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,(R Z2212 u44 44),Z3359,(R (R (R Z4885 u8 8) u72 72) u106 106)⟩,⟨⟨Z1165,(R Z7668 u44 44),Z1165,Z1165⟩,(R u104 Z2478 104),Z3716,Z6735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6979,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7843,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,Z2792,Z4336⟩,⟨⟨(R Z509 u106 106),(R Z7214 u64 64),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1864,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z936,(R Z7538 u64 64),Z936,Z936⟩,Z2238,Z3496,Z5427⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z7702,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u113 Z2515 113),Z3821,(R Z6763 u64 64)⟩⟩,⟨⟨⟨Z141,Z7055,Z141,Z141⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2861 u40 40) u64 64),Z4550⟩,⟨⟨(R u16 Z566 16),Z7284,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u104 Z1965 104),(R Z3234 u64 64),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u84 Z1023 84),Z7588,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3575,(R Z5601 u106 106)⟩,⟨⟨Z1327,(R Z7734 u44 44),Z1327,Z1327⟩,(R u113 Z2549 113),Z3874,Z6808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6849 u44 44),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u60 Z1420 60),(R Z7779 u44 44),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2604 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z291,(R Z7127 u64 64),Z291,Z291⟩,(R Z1788 u39 39),(R u60 Z2950 60),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R Z614 u80 80),(R Z7377 u44 44),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u104 Z2070 104),Z3318,(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z1107,(R Z7629 u64 64),Z1107,Z1107⟩,(R u109 Z2409 109),Z3652,Z5752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z7824 u44 44),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,Z2748,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z459,Z7163,Z459,Z459⟩,(R u104 Z1851 104),Z3018,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z7515 u44 44),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,Z2220,Z3385,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R (R Z1195 u85 85) u95 95),(R (R Z7672 u44 44) u64 64),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,(R u49 Z2493 49),Z3756,Z6743⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6994 u44 44),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1566 29),(R Z7847 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2812 u39 39),Z4362⟩,⟨⟨(R u15 Z519 15),(R Z7241 u44 44),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u109 (R u103 Z1912 103) 109),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R Z960 u20 20),(R Z7549 u44 44),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2277,Z3503,Z5441⟩,⟨⟨(R u84 Z1232 84),(R Z7714 u44 44),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u113 Z2519 113),Z3827,(R Z6772 u44 44)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z7064,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R u113 (R u65 Z1695 65) 113),Z2870,(R Z4666 u106 106)⟩,⟨⟨(R u16 Z571 16),Z7310,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u104 (R u103 Z2006 103) 104),(R (R Z3260 u95 95) u125 125),(R (R (R Z4842 u8 8) u72 72) u106 106)⟩,⟨⟨(R u84 Z1028 84),Z7595,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u45 Z2334 45),Z3591,Z5623⟩,⟨⟨(R Z1357 u89 89),(R Z7749 u44 44),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u113 Z2553 113),Z3878,(R Z6817 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u60 Z1432 60),Z7788,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2614 113),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R Z297 u72 72),(R Z7136 u64 64),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1818,(R u60 Z2962 60),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z671,Z7383,Z671,Z671⟩,(R Z2133 u106 106),Z3333,(R (R Z4867 u8 8) u72 72)⟩,⟨⟨(R Z1119 u30 30),Z7638,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u109 Z2420 109),Z3672,Z5868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6883 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z7829 u44 44) u64 64),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,Z2757,Z4070⟩,⟨⟨Z475,(R Z7169 u64 64),Z475,Z475⟩,(R u104 Z1855 104),(R Z3047 u124 124),(R (R (R Z4806 u8 8) u72 72) u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7522,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2225,Z3456,(R (R Z4896 u8 8) u72 72)⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R Z7684 u64 64),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u113 Z2507 113),Z3774,(R Z6747 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7017 u44 44),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u16 Z1612 16),(R Z7851 u64 64),(R u16 Z1612 16),(R u16 Z1612 16)⟩,Z2831,Z4378⟩,⟨⟨Z542,(R Z7256 u64 64),Z542,Z542⟩,Z1943,(R Z3179 u64 64),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z979,Z7559,Z979,Z979⟩,(R Z2293 u124 124),Z3531,Z5463⟩,⟨⟨(R u84 Z1245 84),(R Z7722 u64 64),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u49 Z2524 49),Z3854,Z6793⟩⟩,⟨⟨⟨(R u84 Z187 84),Z7086,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1712,Z2875,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z579,(R Z7331 u64 64),Z579,Z579⟩,(R u104 (R u103 Z2010 103) 104),Z3298,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u84 Z1032 84),Z7601,(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u45 Z2338 45),Z3614,(R Z5656 u106 106)⟩,⟨⟨Z1369,(R (R Z7753 u44 44) u64 64),Z1369,Z1369⟩,(R u113 Z2558 113),Z3882,(R Z6832 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6839,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z7762 u64 64),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u49 Z2587 49),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z7098,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,Z1737,(R u104 Z2883 104),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z600,(R Z7352 u64 64),Z600,Z600⟩,(R u103 Z2020 103),Z3310,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R u84 Z1037 84),(R Z7615 u44 44),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u109 Z2363 109),Z3632,Z5723⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6866 u44 44),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1445,(R Z7796 u64 64),Z1445,Z1445⟩,(R Z2651 u20 20),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u103 Z345 103),(R Z7153 u44 44),(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1839 u40 40) u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z7491,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,Z2161,Z3352,(R (R Z4875 u8 8) u72 72)⟩,⟨⟨Z1155,(R Z7653 u44 44),Z1155,Z1155⟩,(R u104 Z2469 104),Z3710,Z6731⟩⟩,⟨⟨⟨Z88,Z6956,Z88,Z88⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7836 u64 64),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,Z2785,Z4318⟩,⟨⟨Z506,(R Z7187 u64 64),Z506,Z506⟩,(R u104 Z1861 104),(R u60 Z3056 60),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R Z907 u20 20),Z7534,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2235,Z3491,Z4964⟩,⟨⟨Z1216,Z7694,Z1216,Z1216⟩,(R u113 Z2512 113),Z3813,(R Z6757 u44 44)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7030 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 Z1647 94),Z2844,Z4500⟩,⟨⟨(R Z563 u79 79),(R Z7273 u44 44),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u104 Z1962 104),(R u94 Z3197 94),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R u84 Z1020 84),(R Z7577 u64 64),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u109 Z2314 109),Z3570,Z5531⟩,⟨⟨Z1321,(R Z7729 u64 64),Z1321,Z1321⟩,(R u49 Z2530 49),Z3866,Z6802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1413,(R Z7776 u44 44),Z1413,Z1413⟩,(R u49 Z2591 49),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R Z269 u8 8),(R Z7111 u44 44),(R Z269 u8 8),(R Z269 u8 8)⟩,(R Z1762 u106 106),(R u113 Z2921 113),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z607,(R Z7361 u64 64),Z607,Z607⟩,(R u104 (R u103 Z2061 103) 104),(R Z3315 u124 124),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z7624,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2394 45),Z3644,Z5745⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1456 84),(R Z7821 u44 44),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R Z2675 u124 124),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R u65 Z441 65),(R (R Z7157 u44 44) u64 64),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1847,(R u60 Z3005 60),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z7505 u44 44),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,Z2217,Z3372,(R (R (R Z4887 u8 8) u72 72) u106 106)⟩,⟨⟨Z1167,(R Z7669 u44 44),Z1167,Z1167⟩,(R Z2484 u80 80),Z3722,Z6738⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6981 u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1557 29),Z7844,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2796,Z4350⟩,⟨⟨(R Z510 u106 106),(R Z7231 u44 44),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1868,(R (R u60 Z3074 60) u64 64),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R Z957 u20 20),(R Z7546 u44 44),(R Z957 u20 20),(R Z957 u20 20)⟩,Z2239,Z3498,Z5434⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R Z7704 u64 64),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u113 Z2516 113),Z3823,Z6765⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z7058,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2864 u40 40) u64 64),Z4606⟩,⟨⟨Z567,Z7285,Z567,Z567⟩,(R u104 Z1966 104),(R Z3235 u64 64),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u84 Z1024 84),(R Z7590 u44 44),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2329,Z3579,Z5603⟩,⟨⟨(R Z1329 u30 30),Z7736,(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u113 Z2550 113),Z3875,Z6809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6851,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u60 Z1423 60),(R Z7780 u44 44),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2605 113),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R Z294 u72 72),(R Z7130 u44 44),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1789,(R u60 Z2958 60),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z615,(R Z7380 u44 44),Z615,Z615⟩,(R u104 (R Z2082 u72 72) 104),Z3319,(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z1108,Z7630,Z1108,Z1108⟩,(R u109 (R u103 Z2410 103) 109),Z3653,Z5813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z7825 u44 44),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,Z2749,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z465,Z7164,Z465,Z465⟩,Z1852,Z3038,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7517,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2222,Z3417,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R (R Z1196 u85 85) u95 95),Z7679,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,(R u49 Z2495 49),Z3759,Z6744⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7002 u44 44),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1568 29),(R Z7848 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u103 Z2821 103),Z4363⟩,⟨⟨(R u15 Z531 15),Z7243,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1924,(R u45 (R u29 Z3115 29) 45),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z962,(R Z7550 u44 44),Z962,Z962⟩,Z2286,Z3505,(R Z5457 u106 106)⟩,⟨⟨(R u84 Z1234 84),(R Z7715 u44 44),(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u113 Z2521 113),Z3828,Z6774⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z7067 u64 64),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,(R u113 (R u65 Z1701 65) 113),Z2871,(R Z4667 u106 106)⟩,⟨⟨Z573,(R Z7313 u44 44),Z573,Z573⟩,(R u104 (R u103 Z2007 103) 104),(R (R Z3261 u95 95) u125 125),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R u84 Z1029 84),(R Z7596 u64 64),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u45 Z2335 45),Z3594,(R Z5633 u106 106)⟩,⟨⟨Z1360,(R Z7750 u44 44),Z1360,Z1360⟩,(R u113 Z2554 113),Z3879,(R Z6822 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6855 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1434 u20 20),Z7789,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u113 Z2615 113),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z299 u72 72),(R Z7138 u44 44),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1821,Z2965,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u16 Z682 16),(R Z7387 u64 64),(R u16 Z682 16),(R u16 Z682 16)⟩,Z2156,Z3335,(R (R (R Z4869 u8 8) u72 72) u106 106)⟩,⟨⟨Z1133,Z7640,Z1133,Z1133⟩,(R u109 (R u103 Z2422 103) 109),Z3674,Z5871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6896,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z7830 u44 44),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,Z2781,Z4114⟩,⟨⟨Z478,(R Z7171 u64 64),Z478,Z478⟩,(R u104 Z1856 104),(R Z3048 u124 124),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z883,(R Z7524 u44 44),Z883,Z883⟩,Z2229,Z3458,(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z1201,Z7685,Z1201,Z1201⟩,(R u113 Z2508 113),Z3793,Z6750⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7019 u44 44),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u16 Z1623 16),(R Z7852 u64 64),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u103 Z2833 103),(R Z4442 u106 106)⟩,⟨⟨Z546,(R Z7258 u44 44),Z546,Z546⟩,(R Z1945 u40 40),(R (R Z3180 u30 30) u64 64),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z988,(R Z7560 u64 64),Z988,Z988⟩,(R (R Z2294 u106 106) u124 124),Z3545,Z5480⟩,⟨⟨(R Z1251 u72 72),Z7724,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u49 Z2525 49),Z3860,Z6796⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z7088 u44 44),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1723,(R u104 Z2876 104),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u16 Z582 16),(R Z7336 u44 44),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u104 (R u103 Z2011 103) 104),Z3299,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R u84 Z1033 84),(R Z7604 u64 64),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u45 Z2339 45),Z3615,Z5658⟩,⟨⟨Z1380,Z7754,Z1380,Z1380⟩,(R u49 Z2576 49),Z3883,Z6834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6841 u44 44),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z7765 u64 64),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u49 Z2588 49),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z247,(R Z7100 u44 44),Z247,Z247⟩,(R Z1759 u106 106),(R u104 Z2885 104),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z601,(R Z7355 u44 44),Z601,Z601⟩,(R u103 Z2029 103),(R Z3311 u124 124),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R u84 Z1038 84),(R Z7616 u44 44),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z2364 109),Z3633,(R Z5734 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6867 u44 44),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1447 84),(R Z7818 u44 44),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u84 Z2664 84),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z7154 u44 44),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R (R Z1843 u40 40) u44 44),(R Z2997 u106 106),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z7492,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,Z2189,Z3353,(R (R (R Z4883 u8 8) u72 72) u106 106)⟩,⟨⟨Z1158,(R Z7659 u64 64),Z1158,Z1158⟩,(R u104 Z2472 104),Z3712,Z6732⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6964 u44 44),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1554 29),(R Z7841 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2786,Z4322⟩,⟨⟨(R Z507 u106 106),Z7210,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u104 Z1862 104),(R u60 Z3061 60),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u84 Z920 84),Z7535,(R u84 Z920 84),(R u84 Z920 84)⟩,Z2236,Z3493,Z4992⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R Z7696 u64 64),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u113 Z2513 113),Z3818,Z6759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7033 u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1650,Z2847,(R Z4526 u106 106)⟩,⟨⟨(R Z564 u79 79),Z7280,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u104 Z1963 104),(R Z3205 u125 125),(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R u84 Z1021 84),(R Z7581 u44 44),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u109 Z2318 109),Z3572,Z5541⟩,⟨⟨Z1322,(R Z7731 u64 64),Z1322,Z1322⟩,(R u49 Z2531 49),Z3868,Z6803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1414,(R Z7777 u44 44),Z1414,Z1414⟩,(R u113 Z2602 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R Z270 u8 8),(R Z7117 u64 64),(R Z270 u8 8),(R Z270 u8 8)⟩,(R Z1763 u106 106),(R u113 Z2927 113),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z611,(R Z7363 u44 44),Z611,Z611⟩,(R u104 (R u103 Z2064 103) 104),(R Z3316 u124 124),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1095,Z7625,Z1095,Z1095⟩,(R u45 (R u15 Z2395 15) 45),Z3649,Z5748⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1477 29),(R (R Z7822 u44 44) u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2682 49),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨(R u65 Z447 65),Z7158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u104 Z1849 104),(R u60 Z3006 60),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z7509,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,Z2218,Z3373,(R (R (R Z4888 u8 8) u72 72) u106 106)⟩,⟨⟨Z1180,(R Z7670 u44 44),Z1180,Z1180⟩,(R u49 Z2490 49),Z3735,Z6739⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6985 u44 44),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1564 29),(R Z7845 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2810 u39 39),Z4354⟩,⟨⟨(R Z511 u106 106),Z7235,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u109 (R u103 Z1899 103) 109),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R Z958 u20 20),(R Z7547 u44 44),(R Z958 u20 20),(R Z958 u20 20)⟩,Z2240,Z3500,(R Z5436 u106 106)⟩,⟨⟨(R u84 Z1228 84),(R Z7712 u44 44),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u113 Z2517 113),Z3825,Z6766⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z7059,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2865 u40 40) u64 64),Z4614⟩,⟨⟨Z568,(R Z7289 u64 64),Z568,Z568⟩,Z1975,Z3242,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),Z7592,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u45 Z2331 45),Z3585,Z5606⟩,⟨⟨(R Z1330 u30 30),(R Z7740 u64 64),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u113 Z2551 113),Z3876,(R Z6811 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u60 Z1426 60),(R (R Z7781 u44 44) u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2612 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z295 u72 72),Z7132,(R Z295 u72 72),(R Z295 u72 72)⟩,(R Z1791 u39 39),(R u60 Z2959 60),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z616 u80 80),(R Z7381 u44 44),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u45 Z2084 45),Z3320,(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z1111,(R Z7631 u64 64),Z1111,Z1111⟩,(R u109 Z2411 109),Z3654,Z5816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6880 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z7826 u44 44) u64 64),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,Z2750,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z471,Z7165,Z471,Z471⟩,Z1853,Z3044,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7519,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2223,Z3427,(R (R Z4893 u8 8) u72 72)⟩,⟨⟨(R (R Z1198 u85 85) u95 95),Z7680,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,(R u49 Z2505 49),Z3762,Z6745⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7008 u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z7849,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2822,Z4366⟩,⟨⟨Z536,(R Z7247 u64 64),Z536,Z536⟩,Z1931,(R u45 (R u29 Z3121 29) 45),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u84 Z967 84),(R (R Z7551 u44 44) u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,(R (R Z2289 u106 106) u124 124),Z3506,Z5460⟩,⟨⟨(R u84 Z1238 84),(R Z7716 u44 44),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2522,Z3829,Z6775⟩⟩,⟨⟨⟨(R u84 Z175 84),Z7082,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u113 (R u65 Z1704 65) 113),(R u104 Z2872 104),Z4714⟩,⟨⟨(R u16 Z576 16),Z7322,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u104 (R u103 Z2008 103) 104),(R (R Z3263 u95 95) u125 125),(R (R Z4844 u8 8) u72 72)⟩,⟨⟨(R u84 Z1030 84),(R Z7598 u44 44),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u45 Z2336 45),Z3596,Z5645⟩,⟨⟨Z1362,(R Z7751 u44 44),Z1362,Z1362⟩,(R u113 Z2556 113),Z3880,Z6824⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6863 u44 44),Z35,Z35⟩,⟨Z1440,(R Z7790 u64 64),Z1440,Z1440⟩,(R u113 Z2617 113),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z300,Z7140,Z300,Z300⟩,Z1822,(R (R Z2993 u106 106) u124 124),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R (R Z696 u13 13) u30 30),Z7390,(R (R Z696 u13 13) u30 30),(R (R Z696 u13 13) u30 30)⟩,(R Z2157 u44 44),Z3337,(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R Z1144 u85 85),(R Z7642 u64 64),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2435,Z3675,Z6683⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6914,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R (R Z7831 u44 44) u64 64),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,Z2782,Z4130⟩,⟨⟨Z483,(R Z7172 u64 64),Z483,Z483⟩,Z1858,(R Z3049 u124 124),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R Z904 u20 20),Z7526,(R Z904 u20 20),(R Z904 u20 20)⟩,Z2230,Z3460,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z1203,(R Z7686 u64 64),Z1203,Z1203⟩,(R u113 Z2509 113),Z3794,Z6751⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7020 u44 44),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1628 u30 30) u64 64),Z2835,Z4456⟩,⟨⟨Z547,Z7260,Z547,Z547⟩,(R Z1946 u40 40),(R (R Z3181 u30 30) u64 64),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),(R Z7563 u64 64),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u45 Z2306 45),Z3546,Z5505⟩,⟨⟨(R u29 Z1255 29),Z7725,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2526 49),Z3861,Z6797⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7091,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1725,Z2877,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z593,(R Z7342 u64 64),Z593,Z593⟩,(R u104 (R u103 Z2012 103) 104),Z3300,(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u84 Z1034 84),(R Z7612 u44 44),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u109 Z2357 109),Z3616,Z5662⟩,⟨⟨Z1381,(R Z7758 u64 64),Z1381,Z1381⟩,(R u49 Z2578 49),Z3885,Z6835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17913 ok17913)
