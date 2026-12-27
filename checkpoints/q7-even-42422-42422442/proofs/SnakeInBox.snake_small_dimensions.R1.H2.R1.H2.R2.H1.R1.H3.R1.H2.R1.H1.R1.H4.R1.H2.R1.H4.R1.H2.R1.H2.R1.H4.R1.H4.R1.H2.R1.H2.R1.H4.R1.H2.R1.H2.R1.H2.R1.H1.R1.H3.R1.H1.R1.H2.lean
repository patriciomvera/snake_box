import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822230214356251344912) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1146892) (lf 128104447385737) (lf 128104447385737)) (lf 134704470319301) (lf 16712081633)) (node (node (lf 13490004101) (lf 7822239229252087496734) (lf 13490004101) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 135255903092846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892547) (lf 3277113)) (node (node (lf 9731940489) (lf 7379517379178834346028) (lf 9731940489) (lf 9731940489)) (lf 105565801316524) (lf 8855486620552901755048) (lf 3416479)) (node (node (lf 1581215) (lf 8855337974269622157364) (lf 1581215) (lf 1581215)) (lf 1044949476249747652) (lf 16443662515) (lf 1008906378532118582))) (node (node (node (lf 872488965) (lf 8855301925681393827856) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 108861583835156) (lf 15771984011) (lf 15771984011)) (lf 135804116164807) (lf 3326211)) (node (node (lf 3020005387) (lf 8265096195010743402526) (lf 3020005387) (lf 3020005387)) (lf 9002857884217955877012) (lf 15638241477) (lf 3162439)) (node (node (lf 3556941829) (lf 8855392013067104190508) (lf 3556941829) (lf 3556941829)) (lf 1630403) (lf 7584194605) (lf 963849490866135056)) (node (node (lf 29140078370853) (lf 8855401025763917086774) (lf 29140078370853) (lf 29140078370853)) (lf 129757137731724) (lf 136905641205973) (lf 1008923970718318659))) (node (node (node (lf 7231862348606289805445) (lf 7084306415907579953182) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 114360215797796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14899970258) (lf 3211543)) (node (node (lf 25840603766799) (lf 7822230227550390878248) (lf 25840603766799) (lf 25840603766799)) (lf 135802505322663) (lf 16577798375) (lf 3490139)) (node (node (lf 47832447049751) (lf 7822239238048180518958) (lf 47832447049751) (lf 47832447049751)) (lf 56630687899719) (lf 7449927727) (lf 774711505823563816)) (node (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (lf 53331750363153) (lf 7986798647) (lf 9150296708473952649232))) (node (node (node (lf 13355901063) (lf 7084333437505344225310) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1605700) (lf 131403384938639) (lf 131403384938639)) (lf 1843297) (lf 3326247)) (node (node (lf 10671480967) (lf 9150593959243499175976) (lf 10671480967) (lf 10671480967)) (lf 8120705065) (lf 132506789404873) (lf 3244397)) (node (node (lf 1237141) (lf 8265105211006091182126) (lf 1237141) (lf 1237141)) (lf 44535120453641) (lf 1657386792662171728) (lf 1008913530458210348)) (node (node (lf 8486322024707295297670) (lf 91268592222216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15101206729) (lf 8121131113) (lf 7895981161854204739600)))) (node (node (node (node (lf 1204357) (lf 9150395787665754980368) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 91268994875406) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 134704470204565) (lf 16644964576)) (node (node (lf 7379454313395251101828) (lf 7379562407478526738462) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852171301) (lf 114362497499206) (lf 7852171301) (lf 7852171301)) (lf 1925283) (lf 3506491)) (node (node (lf 1543675923) (lf 9150404810258172526636) (lf 1543675923) (lf 1543675923)) (lf 12819292319) (lf 7449976939) (lf 3359103)) (node (node (lf 1843345) (lf 9150548929844295155764) (lf 1843345) (lf 1843345)) (lf 1044949476249747592) (lf 1108019665060905138) (lf 954868685058244672))) (node (node (node (lf 4630683653) (lf 8265096187314162008080) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 91269531746326) (lf 59926403964941) (lf 59926403964941)) (lf 122609976533143) (lf 3547567)) (node (node (lf 9887652990688889487364) (lf 8855401012569777553438) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 3691405335) (lf 15906676901) (lf 3457353)) (node (node (lf 12147925139) (lf 9150548925446248644652) (lf 12147925139) (lf 12147925139)) (lf 11953940565910645915652) (lf 132507057873069) (lf 1080943082922598416)) (node (node (lf 99517413531813) (lf 7822320312737077985344) (lf 99517413531813) (lf 99517413531813)) (lf 16040730767) (lf 1117027414004498644) (lf 1117015865977405536))) (node (node (node (lf 1543626759) (lf 9150341752166807830558) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810447) (lf 108862657576996) (lf 61026049810447) (lf 61026049810447)) (lf 1826911) (lf 3473693)) (node (node (lf 87420906365067) (lf 7084369471799921393704) (lf 87420906365067) (lf 87420906365067)) (lf 1107989974220161174) (lf 16040911047) (lf 3408225)) (node (node (lf 12282224791) (lf 9150404811357684154414) (lf 12282224791) (lf 12282224791)) (lf 14430052551) (lf 16175194343) (lf 1008898686447255592)) (node (node (lf 100617059377319) (lf 9150593976835685220424) (lf 100617059377319) (lf 100617059377319)) (lf 1513262256791027728) (lf 136905775538359) (lf 7084306408210998558736))) (node (node (node (lf 40134926016521) (lf 8264925058224903012382) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 127557308317776) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1843423) (lf 3326251)) (node (node (lf 1187857) (lf 7822203208151649861676) (lf 1187857) (lf 1187857)) (lf 417835) (lf 128108608430249) (lf 3309935)) (node (node (lf 10067542152) (lf 9150593962542034059310) (lf 10067542152) (lf 10067542152)) (lf 57729259970569) (lf 16175194349) (lf 1008901980485607470)) (node (node (lf 57727112241189) (lf 127552476479496) (lf 57727112241189) (lf 57727112241189)) (lf 132505178546321) (lf 16712114409) (lf 6641611572038928285712)))) (node (node (node (node (lf 1204359) (lf 7896026197850478526480) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 135249460641806) (lf 3154485291) (lf 3154485291)) (lf 1098995421161226388) (lf 136355549806784)) (node (node (lf 5033271307) (lf 8855301933377975222302) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573477) (lf 134155988795496) (lf 134702322573477) (lf 134702322573477)) (lf 7047258181) (lf 3408193)) (node (node (lf 12013707411) (lf 8265006130714777223212) (lf 12013707411) (lf 12013707411)) (lf 2621505) (lf 16040960235) (lf 3473791)) (node (node (lf 319523) (lf 7822284278442500816950) (lf 319523) (lf 319523)) (lf 14832771213) (lf 7852679221) (lf 1008911876090257472))) (node (node (node (lf 11074084997) (lf 8855401004873196158992) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 130851950936086) (lf 95119232770189) (lf 95119232770189)) (lf 1108007568553951382) (lf 3293449)) (node (node (lf 95117487743109) (lf 7379472340983537303592) (lf 95117487743109) (lf 95117487743109)) (lf 7986405399) (lf 7047274567) (lf 3342667)) (node (node (lf 14295408773) (lf 7084360467899201519662) (lf 14295408773) (lf 14295408773)) (lf 125908377215173) (lf 16175177901) (lf 783713199668355102)) (node (node (lf 125906229469349) (lf 7896161332227578953792) (lf 125906229469349) (lf 125906229469349)) (lf 16040845455) (lf 2023543) (lf 6641539514444890226704))) (node (node (node (lf 9597689991) (lf 7084324430306089467934) (lf 9597689991) (lf 9597689991)) (node (lf 1360147563759878158) (lf 127554489745446) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 778327) (lf 3408159)) (node (node (lf 96216999387271) (lf 8265006128515753967656) (lf 96216999387271) (lf 96216999387271)) (lf 3691421737) (lf 15503777959) (lf 3539297)) (node (node (lf 14429905047) (lf 8265006131814288850990) (lf 14429905047) (lf 14429905047)) (lf 15503909063) (lf 16040911023) (lf 864785690750451747)) (node (node (lf 127005875314855) (lf 9150593983432754987092) (lf 127005875314855) (lf 127005875314855)) (lf 1843409) (lf 135805995245751) (lf 8264898028930557345808))) (node (node (node (lf 9740205152083120300038) (lf 7379508364282998194206) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 1933420) (lf 3691421747) (lf 3691421747)) (lf 106994141370981130044981282) (lf 3162419)) (node (node (lf 44531361882121) (lf 9150368781461153497132) (lf 44531361882121) (lf 44531361882121)) (lf 1548459) (lf 136904835899593) (lf 3482023)) (node (node (lf 2326540) (lf 8855256909476329340980) (lf 2326540) (lf 2326540)) (lf 114912455614661) (lf 16175177937) (lf 864790095440904244)) (node (node (lf 2751766537) (lf 107761266884616) (lf 2751766537) (lf 2751766537)) (lf 16309199059) (lf 3113076) (lf 7822203192758487072784)))) (node (node (node (node (lf 1335435) (lf 7379562399781945344016) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 91269397528596) (lf 11611234443) (lf 11611234443)) (lf 65427317907479) (lf 3227907)) (node (node (lf 11476787339) (lf 8265042151815214858270) (lf 11476787339) (lf 11476787339)) (lf 846776247694688404) (lf 7852564517) (lf 3547567)) (node (node (lf 945853788350218387) (lf 7896107278036934131756) (lf 945853788350218387) (lf 945853788350218387)) (lf 581699) (lf 1941613) (lf 774698303698001936)) (node (node (lf 1368227) (lf 8265042165009354391606) (lf 1368227) (lf 1368227)) (lf 15906414733) (lf 7852433461) (lf 1008916280780783688))) (node (node (node (lf 13221601413) (lf 6346436652957855711262) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 127553416003606) (lf 846771849111306380) (lf 846771849111306380)) (lf 190221820510282) (lf 3408145)) (node (node (lf 774698310208405636) (lf 7379481348182792060968) (lf 774698310208405636) (lf 774698310208405636)) (lf 11437512780695877238806) (lf 7449927719) (lf 3359063)) (node (node (lf 1237015) (lf 8855247898978539700270) (lf 1237015) (lf 1237015)) (lf 14295801989) (lf 7584211051) (lf 1008893184392585246)) (node (node (lf 8412526040113757855906) (lf 8265105220901695832128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 130856783577230) (lf 8121147447) (lf 7822131135164449013776))) (node (node (node (lf 10134610055) (lf 8855211861385427648542) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 114360350015526) (lf 131403384971431) (lf 131403384971431)) (lf 1843423) (lf 3195173)) (node (node (lf 96217938911371) (lf 8265096200508301541416) (lf 96217938911371) (lf 96217938911371)) (lf 8120623145) (lf 108807456308923179341512744) (lf 3309923)) (node (node (lf 100615985488007) (lf 8855337970971087274030) (lf 100615985488007) (lf 100615985488007)) (lf 44535120453701) (lf 62129856946257) (lf 963864884028997667)) (node (node (lf 6715398561535624495238) (lf 76974940848136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16174948553) (lf 1112522164304265398) (lf 6641602564839673528336))) (node (node (node (lf 11342520455) (lf 8855247890182446678046) (lf 11342520455) (lf 11342520455)) (node (lf 16308936883) (lf 129757942218856) (lf 16308936883) (lf 16308936883)) (lf 1876163) (lf 3424567)) (node (node (lf 1225023080250834952) (lf 8264952087519248678956) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 104466222563498) (lf 132506789159081) (lf 3187075)) (node (node (lf 10671546511) (lf 8265006135112823734324) (lf 10671546511) (lf 10671546511)) (lf 128106595147913) (lf 7852679219) (lf 1008905279020490804)) (node (node (lf 10920940888539839889416) (lf 78074720927756) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 16309182611) (lf 25636552814) (lf 9150368766067990708240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896017190651223769104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919873962120) (lf 127552744914956) (lf 92919873962120) (lf 92919873962120)) (lf 117112149942421) (lf 16712081601)) (node (node (lf 11342585993) (lf 7896026205547059920926) (lf 11342585993) (lf 11342585993)) (node (lf 1482805) (lf 108864805060676) (lf 1482805) (lf 1482805)) (lf 1892515) (lf 3309881)) (node (node (lf 114908697043081) (lf 7822239236948668891180) (lf 114908697043081) (lf 114908697043081)) (lf 12953575607) (lf 9150634525732254580904) (lf 3473789)) (node (node (lf 1843359) (lf 8265096207105371308084) (lf 1843359) (lf 1843359)) (lf 936859236700815496) (lf 16577880275) (lf 1008913531129298998))) (node (node (node (lf 4630585349) (lf 9150449830861283524624) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 127553281785876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 118211661586583) (lf 3416479)) (node (node (lf 1140957189) (lf 8855392005370522796062) (lf 1140957189) (lf 1140957189)) (lf 1098981675319459988) (lf 15638241445) (lf 3260743)) (node (node (lf 5704425477) (lf 9150539918246993887276) (lf 5704425477) (lf 5704425477)) (lf 1728707) (lf 7315693613) (lf 1008885487810928656)) (node (node (lf 88253503491431971867082756) (lf 8855446061760190873654) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 129757137633420) (lf 136905641205941) (lf 1080981565829988387))) (node (node (node (lf 1105927) (lf 7379454321087469649950) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 1343524) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15101305045) (lf 3277079)) (node (node (lf 25840603750411) (lf 8264952085320225423400) (lf 25840603750411) (lf 25840603750411)) (lf 135801968320663) (lf 15638257863) (lf 3539291)) (node (node (lf 10256777044238822162438) (lf 7896026214343152943150) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12027736542807803314182) (lf 13503521126143666995246) (lf 864783498371137576)) (node (node (lf 30239724216359) (lf 8265096218100487585864) (lf 30239724216359) (lf 30239724216359)) (lf 62127843385361) (lf 7986667575) (lf 6420223621556246741008))) (node (node (node (lf 13356032135) (lf 7379481342685233922078) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 114362497499206) (lf 855780147877691534) (lf 855780147877691534)) (lf 23623114846) (lf 3457321)) (node (node (lf 11745222791) (lf 6641611587432091074604) (lf 11745222791) (lf 11745222791)) (lf 1405158271735988264) (lf 132506789404841) (lf 3342701)) (node (node (lf 10134659209) (lf 8855401021365870575662) (lf 10134659209) (lf 10134659209)) (lf 57729259986953) (lf 1657386792662138960) (lf 864786790262095907)) (node (node (lf 1384489) (lf 7674593206973476683784) (lf 1384489) (lf 1384489)) (lf 16174948553) (lf 16712130805) (lf 8264916043329066860560)))) (node (node (node (node (lf 1335429) (lf 7084369458605781860368) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 114358739402766) (lf 127554691580040) (lf 127554691580040)) (lf 1098999269653364932) (lf 16644964544)) (node (node (lf 1138699) (lf 7822284265248361283614) (lf 1138699) (lf 1138699)) (node (lf 7852171285) (lf 127556637229126) (lf 7852171285) (lf 7852171285)) (lf 1990819) (lf 3522875)) (node (node (lf 3422724115) (lf 7379562415175108132908) (lf 3422724115) (lf 3422724115)) (lf 12819226783) (lf 7315742795) (lf 3383707)) (node (node (lf 1843393) (lf 8855446060660679245876) (lf 1843393) (lf 1843393)) (lf 1044949476249731208) (lf 2007157) (lf 963875879145439267))) (node (node (node (lf 4630814725) (lf 8855391997673941401616) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 91269531746326) (lf 59926403915789) (lf 59926403915789)) (lf 135804116066455) (lf 3383707)) (node (node (lf 95117487743115) (lf 9150548917749667250206) (lf 95117487743115) (lf 95117487743115)) (lf 7986405427) (lf 16443547845) (lf 3162443)) (node (node (lf 14295408787) (lf 8855446056262632734764) (lf 14295408787) (lf 14295408787)) (lf 14295834821) (lf 15906726061) (lf 1080971122617221136)) (node (node (lf 95119098552453) (lf 7896107289032050409536) (lf 95119098552453) (lf 95119098552453)) (lf 16040845511) (lf 1117027414004367540) (lf 6198817656675055681552))) (node (node (node (lf 2617434119) (lf 6420241643651337650206) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 127554355527716) (lf 61026049777679) (lf 61026049777679)) (lf 6510338135) (lf 3490077)) (node (node (lf 96216999387275) (lf 8264961092519480180776) (lf 96216999387275) (lf 96216999387275)) (lf 1107986125593821334) (lf 16040911015) (lf 3473761)) (node (node (lf 14429708439) (lf 7379562416274619760686) (lf 14429708439) (lf 14429708439)) (lf 15503794375) (lf 132507192058031) (lf 1008913530189774888)) (node (node (lf 96218610196615) (lf 8265105231896812109908) (lf 96218610196615) (lf 96218610196615)) (lf 1513271052884049936) (lf 136905775440087) (lf 7379454313390888255504))) (node (node (node (lf 9740061023700435124228) (lf 8855220868584682405918) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664227982) (lf 129756331606096) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1843421) (lf 3457325)) (node (node (lf 9346855575561) (lf 7895990184446622285868) (lf 9346855575561) (lf 9346855575561)) (lf 21072592938) (lf 136905372803301) (lf 3375473)) (node (node (lf 19059081228) (lf 7084369478396991160372) (lf 19059081228) (lf 19059081228)) (lf 57729796874249) (lf 16175194345) (lf 1008913530592428078)) (node (node (lf 2751782921) (lf 130851011411976) (lf 2751782921) (lf 2751782921)) (lf 1728595) (lf 136905708437736) (lf 6715398548333900709904)))) (node (node (node (node (lf 1335431) (lf 8264961079325340647440) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 127552879132686) (lf 7181033515) (lf 7181033515)) (lf 1098999269653250196) (lf 3162371)) (node (node (lf 5033287691) (lf 9150449838557864919070) (lf 5033287691) (lf 5033287691)) (node (lf 103915996881045) (lf 135255500439656) (lf 103915996881045) (lf 103915996881045)) (lf 7047258149) (lf 3473729)) (node (node (lf 14161191059) (lf 8855301941074556616748) (lf 14161191059) (lf 14161191059)) (lf 1581247) (lf 15906726059) (lf 3506559)) (node (node (lf 352291) (lf 7896071254737473241142) (lf 352291) (lf 352291)) (lf 15906513037) (lf 8121131093) (lf 1008913531800387648))) (node (node (node (lf 13221568645) (lf 9150548910053085855760) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 135249997512726) (lf 130303739125925) (lf 130303739125925)) (lf 1108003719927611542) (lf 3178765)) (node (node (lf 9731940485) (lf 8264916056523206393896) (lf 9731940485) (lf 9731940485)) (lf 30239992635415) (lf 7047274535) (lf 3178833)) (node (node (lf 14295670933) (lf 7822230230848925761582) (lf 14295670933) (lf 14295670933)) (lf 117111478853765) (lf 15906676909) (lf 864780749256523806)) (node (node (lf 99517413499013) (lf 8265096213702441074752) (lf 99517413499013) (lf 99517413499013)) (lf 130856783577286) (lf 8121147507) (lf 6715326490739862650896))) (node (node (node (lf 10134560903) (lf 7822194193255813709854) (lf 10134560903) (lf 10134560903)) (node (lf 1360147563759845390) (lf 134151559610406) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 6376054815) (lf 3473695)) (node (node (lf 9731956871) (lf 8855301938875533361192) (lf 9731956871) (lf 9731956871)) (lf 8120623157) (lf 1908841) (lf 3195235)) (node (node (lf 100615985488019) (lf 8855301942174068244526) (lf 100615985488019) (lf 100615985488019)) (lf 14430036103) (lf 1080995317913796782) (lf 864785697394393132)) (node (node (lf 100617059360903) (lf 8855446079352376918102) (lf 100617059360903) (lf 100617059360903)) (lf 1974481) (lf 135805189939383) (lf 8855193839290336739344))) (node (node (node (lf 9740205152083120300036) (lf 7822230222052832739358) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 92487031301390908245950482) (lf 1949806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1892581) (lf 3277107)) (node (node (lf 1224988445433233416) (lf 7084360466799689891884) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1564851) (lf 136904835899561) (lf 3252619)) (node (node (lf 157232243326990) (lf 7379562419573154644020) (lf 157232243326990) (lf 157232243326990)) (lf 128106595147973) (lf 16175145169) (lf 954870335466537012)) (node (node (lf 7046766629) (lf 108860778528776) (lf 7046766629) (lf 7046766629)) (lf 14295916691) (lf 3113068) (lf 7895990169053459496976)))) (node (node (node (node (lf 1597579) (lf 7822284257551779889168) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 107762072190996) (lf 15772000427) (lf 15772000427)) (lf 65426780905495) (lf 3260675)) (node (node (lf 93468018966667) (lf 8855337962174994251806) (lf 93468018966667) (lf 93468018966667)) (lf 1098981675319574692) (lf 6778560549) (lf 3178821)) (node (node (lf 1220629) (lf 8265042159511796252716) (lf 1220629) (lf 1220629)) (lf 614467) (lf 7584194667) (lf 783705503086960656)) (node (node (lf 1400995) (lf 8855337975369133785142) (lf 1400995) (lf 1400995)) (lf 129757137731780) (lf 136905641320661) (lf 1008922875703066708))) (node (node (node (lf 11074183301) (lf 6420223629252828135454) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 129752439291926) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1827037) (lf 3457297)) (node (node (lf 1171471) (lf 8264925063722461151272) (lf 1171471) (lf 1171471)) (lf 100617327796375) (lf 7986798631) (lf 3490135)) (node (node (lf 47830836371475) (lf 9150395804158429397038) (lf 47830836371475) (lf 47830836371475)) (lf 15369543813) (lf 7584211047) (lf 1008913529518686238)) (node (node (lf 8412490009117514285188) (lf 8855401031261475225664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 130856783495310) (lf 7986896983) (lf 7895918111459421437968))) (node (node (node (lf 11208351879) (lf 9150359766565317345310) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 127554489745446) (lf 131403384971407) (lf 131403384971407)) (lf 1827031) (lf 3162407)) (node (node (lf 10671480971) (lf 9150539916047970631720) (lf 10671480971) (lf 10671480971)) (lf 4362510377) (lf 108807751488355205487591464) (lf 3342691)) (node (node (lf 118209782210711) (lf 8265096203806836424750) (lf 118209782210711) (lf 118209782210711)) (lf 57729259987013) (lf 62129856913489) (lf 1008900880973791267)) (node (node (lf 8486322024707362447522) (lf 78074452492296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 14027399313) (lf 2039929) (lf 6715389541134645952528))) (node (node (node (lf 13490004103) (lf 9150395795362336374814) (lf 13490004103) (lf 13490004103)) (node (lf 12282388627) (lf 130857453863016) (lf 12282388627) (lf 12282388627)) (lf 1876131) (lf 3178809)) (node (node (lf 79724190736521) (lf 8855247897879028072492) (lf 79724190736521) (lf 79724190736521)) (lf 12953559221) (lf 136904835670185) (lf 3219847)) (node (node (lf 12819095703) (lf 8855301945472603127860) (lf 12819095703) (lf 12819095703)) (lf 114912455598217) (lf 7986896947) (lf 1008913530995081268)) (node (node (lf 92919941079177) (lf 90169349013516) (lf 92919941079177) (lf 92919941079177)) (lf 8929188018558074372242) (lf 25636552798) (lf 6715425569931664982032))))) (node (node (node (node (node (lf 1106053) (lf 8264952072126085890064) (lf 1106053) (lf 1106053)) (node (lf 127554691580068) (lf 130851279847436) (lf 127554691580068) (lf 127554691580068)) (lf 134705007206597) (lf 16711950529)) (node (node (lf 13490069641) (lf 8264961087021922041886) (lf 13490069641) (lf 13490069641)) (node (lf 64324987412501) (lf 114362363281476) (lf 64324987412501) (lf 64324987412501)) (lf 1990891) (lf 3359035)) (node (node (lf 936828446616682632) (lf 8264961094718503436332) (lf 936828446616682632) (lf 936828446616682632)) (lf 12953575599) (lf 9150666052579047833768) (lf 3506557)) (node (node (lf 12953313425) (lf 8265105214304626065460) (lf 12953313425) (lf 12953313425)) (lf 8560226109437932765320) (lf 16577880243) (lf 900827140743299136))) (node (node (node (lf 1409392645) (lf 7822320286348798918672) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 134150351650836) (lf 1417261) (lf 1417261)) (lf 135804116164759) (lf 3482023)) (node (node (lf 3020038157) (lf 9150539910550412492830) (lf 3020038157) (lf 3020038157)) (lf 1499191) (lf 16443613413) (lf 3293511)) (node (node (lf 5704687637) (lf 8265105209906579554348) (lf 5704687637) (lf 5704687637)) (lf 1613893) (lf 13429734148749317144620) (lf 1008885487811190800)) (node (node (lf 88255274378863047984037892) (lf 9150593966940080570422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16040730823) (lf 136905641074869) (lf 1117010363385823267))) (node (node (node (lf 1006706695) (lf 8264898036627138740254) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 127554355527716) (lf 1433647) (lf 1433647)) (lf 1843421) (lf 3375389)) (node (node (lf 25840603750407) (lf 8855247895680004816936) (lf 25840603750407) (lf 25840603750407)) (lf 855784546461073558) (lf 15638257831) (lf 3318163)) (node (node (lf 12282159251) (lf 8264961095818015064110) (lf 12282159251) (lf 12282159251)) (lf 98531217821732469624815622) (lf 16175194347) (lf 900827139132686376)) (node (node (lf 25841275035655) (lf 8855392028460266979400) (lf 25841275035655) (lf 25841275035655)) (lf 62128917192721) (lf 113038991888536552793096246) (lf 6641584550441164013584))) (node (node (node (lf 7305658333200028598407) (lf 7822203200455068467230) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 1622086) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 193520556818512) (lf 3244331)) (node (node (lf 11745353871) (lf 6715398563727063498796) (lf 11745353871) (lf 11745353871)) (lf 1405189058061565992) (lf 136904835915977) (lf 3211631)) (node (node (lf 1237129) (lf 9150548926545760272430) (lf 1237129) (lf 1237129)) (lf 57729796874309) (lf 1657386792527921232) (lf 963865983540641827)) (node (node (lf 2751782949) (lf 114358336749576) (lf 2751782949) (lf 2751782949)) (lf 14027399313) (lf 136905775554793) (lf 8855211853688846254096)))) (node (node (node (node (lf 1597573) (lf 7379517363785671557136) (lf 1597573) (lf 1597573)) (node (lf 127554691563656) (lf 1163278) (lf 127554691563656) (lf 127554691563656)) (lf 990909030104334484) (lf 16644833472)) (node (node (lf 1006739467) (lf 7896071241543333707806) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 134153707094086) (lf 64324987297813) (lf 64324987297813)) (lf 8929278100447367282850) (lf 3350935)) (node (node (lf 3422740499) (lf 7822284272944942678060) (lf 3422740499) (lf 3422740499)) (lf 864796144030826654) (lf 7315742763) (lf 3408255)) (node (node (lf 123158188507280) (lf 9150593965840568942644) (lf 123158188507280) (lf 123158188507280)) (lf 1486246156182241290) (lf 8121131123) (lf 1008911876090232867))) (node (node (node (lf 9463472261) (lf 9150539902853831098384) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 1228822) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1108007568553951430) (lf 3178761)) (node (node (lf 9731940491) (lf 8855446048566051340318) (lf 9731940491) (lf 9731940491)) (lf 3691307031) (lf 16443547813) (lf 3244363)) (node (node (lf 117110136283283) (lf 9150593961442522431532) (lf 117110136283283) (lf 117110136283283)) (lf 15369576645) (lf 16175177957) (lf 774706000279396382)) (node (node (lf 125905692598437) (lf 8265042170506912530496) (lf 125905692598437) (lf 125905692598437)) (lf 14966907023) (lf 1103514964915290292) (lf 6346391609265000529936))) (node (node (node (lf 4764917767) (lf 6641602572536254922782) (lf 4764917767) (lf 4764917767)) (node (lf 1360112928808026126) (lf 114360350015526) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 794719) (lf 3522845)) (node (node (lf 9731956875) (lf 7822284270745919422504) (lf 9731956875) (lf 9731956875)) (lf 1107989974220062870) (lf 16577781959) (lf 3490145)) (node (node (lf 12282159239) (lf 7822284274044454305838) (lf 12282159239) (lf 12282159239)) (lf 13490512007) (lf 16175194287) (lf 783720896249823267)) (node (node (lf 127005338443943) (lf 9150548947436481200212) (lf 127005338443943) (lf 127005338443943)) (lf 1513271053890756624) (lf 136905775440055) (lf 7822176171160722800656))) (node (node (node (lf 9740205138888510980100) (lf 9150368773764572102686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 130855843250256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843409) (lf 3359023)) (node (node (lf 44531361898509) (lf 8264925065921484406828) (lf 44531361898509) (lf 44531361898509)) (lf 1564861) (lf 132506789388489) (lf 3408241)) (node (node (lf 19059081228) (lf 7896026217641687826484) (lf 19059081228) (lf 19059081228)) (lf 12101532530700077023300) (lf 16175194321) (lf 819754099167117364)) (node (node (lf 7046766631) (lf 134149546344456) (lf 7046766631) (lf 7046766631)) (lf 5839167571) (lf 25502318700) (lf 7084333429808762830864)))) (node (node (node (node (lf 1597575) (lf 8855256889685120040976) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 134149948997646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1761367) (lf 3195139)) (node (node (lf 9597722763) (lf 7822320294045380313118) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 135256305746036) (lf 134702859460773) (lf 134702859460773)) (lf 7852630117) (lf 3506497)) (node (node (lf 14161207443) (lf 9150449846254446313516) (lf 14161207443) (lf 14161207443)) (lf 1581245) (lf 16040943787) (lf 756694357259911184)) (node (node (lf 417827) (lf 8265006136212335362102) (lf 417827) (lf 417827)) (lf 15906611397) (lf 8121131061) (lf 1116998271643877440))) (node (node (node (lf 10000375941) (lf 8855446040869469945872) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 108861718052886) (lf 130304812884133) (lf 130304812884133)) (lf 1108007568553853078) (lf 3244303)) (node (node (lf 11611021453) (lf 6641611585233067819048) (lf 11611021453) (lf 11611021453)) (lf 65424633258023) (lf 7986864231) (lf 3244369)) (node (node (lf 117110136283269) (lf 7896017207143898185774) (lf 117110136283269) (lf 117110136283269)) (lf 125907571875973) (lf 1080994218402152620) (lf 864777994370547742)) (node (node (lf 125906229502117) (lf 8855392024062220468288) (lf 125906229502117) (lf 125906229502117)) (lf 122059750949006) (lf 8121147495) (lf 7084261372214724771856))) (node (node (node (lf 11208302727) (lf 7895981169550786134046) (lf 11208302727) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 135251071254566) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 778271) (lf 3490079)) (node (node (lf 10671497359) (lf 8265042157312772997160) (lf 10671497359) (lf 10671497359)) (lf 4362526761) (lf 62129453998121) (lf 3228003)) (node (node (lf 118208171532435) (lf 9150449847353957941294) (lf 118208171532435) (lf 118208171532435)) (lf 8486466154191170060422) (lf 1974385) (lf 954857684640038947)) (node (node (lf 127005875364007) (lf 9150593984532266614870) (lf 127005875364007) (lf 127005875364007)) (lf 1712273) (lf 1117028513516142806) (lf 9150341744470226436112))) (node (node (node (lf 9731907719) (lf 7896017198347805163550) (lf 9731907719) (lf 9731907719)) (node (lf 12282405043) (lf 1998964) (lf 12282405043) (lf 12282405043)) (lf 1925349) (lf 3309875)) (node (node (lf 1225023080250851340) (lf 7822230229749414133804) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1564843) (lf 136905372803273) (lf 3277175)) (node (node (lf 157236471259158) (lf 7822284277342989189172) (lf 157236471259158) (lf 157236471259158)) (lf 110514274869385) (lf 1085498367919587536) (lf 963869287243235380)) (node (node (lf 57727112224777) (lf 114358336749576) (lf 57727112224777) (lf 57727112224777)) (lf 16309215443) (lf 25502318700) (lf 8264925050528321617936)))) (node (node (node (node (lf 1335443) (lf 7896071233846752313360) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1212436) (lf 11745452171) (lf 11745452171)) (lf 12618104422856248672326) (lf 3293443)) (node (node (lf 1155085) (lf 9150485867354883948574) (lf 1155085) (lf 1155085)) (lf 1098981675319574676) (lf 15906709733) (lf 3195205)) (node (node (lf 3556941843) (lf 7896161321232462676012) (lf 3556941843) (lf 3556941843)) (lf 680003) (lf 7315742765) (lf 864780748316999696)) (node (node (lf 1466531) (lf 8265096208204882935862) (lf 1466531) (lf 1466531)) (lf 120960239304844) (lf 136905641320629) (lf 1008922871206674499))) (node (node (node (lf 13221666949) (lf 6641584558137745408030) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 134150485868566) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1810643) (lf 3277077)) (node (node (lf 17043571204107) (lf 9150368779262130241576) (lf 17043571204107) (lf 17043571204107)) (lf 135801968418983) (lf 6912794663) (lf 3359067)) (node (node (lf 30238650327047) (lf 7084369475098456277038) (lf 30238650327047) (lf 30238650327047)) (lf 8412670170696942895236) (lf 7584210991) (lf 1080950779503992862)) (node (node (lf 8412526037914533249156) (lf 9150548936441364922432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1712209) (lf 7986896951) (lf 8264852992934283558928))) (node (node (node (lf 13355835527) (lf 6641611579735509680158) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 129753513033766) (lf 105015105872015) (lf 105015105872015)) (lf 14967038111) (lf 3260711)) (node (node (lf 11745222795) (lf 8265105207707556298792) (lf 11745222795) (lf 11745222795)) (lf 8120705077) (lf 108807751488355205353373736) (lf 3260777)) (node (node (lf 118209782145159) (lf 8855392014166615818286) (lf 118209782145159) (lf 118209782145159)) (lf 40136939708425) (lf 62129722695761) (lf 1008900885470511148)) (node (node (lf 8486285992611741450374) (lf 90169080578056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16175079633) (lf 8121147509) (lf 7084324422609508073488))) (node (node (node (lf 9731907717) (lf 7084369466302363254814) (lf 9731907717) (lf 9731907717)) (node (lf 16308953267) (lf 135255500439656) (lf 16308953267) (lf 16308953267)) (lf 1925351) (lf 3211577)) (node (node (lf 9731956877) (lf 9150395803058917769260) (lf 9731956877) (lf 9731956877)) (lf 12953559213) (lf 9150666052579048063176) (lf 3375485)) (node (node (lf 999903581552427150) (lf 9150449850652492824628) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595131529) (lf 16577896691) (lf 864791194952532022)) (node (node (lf 128104447402149) (lf 91268860657676) (lf 128104447402149) (lf 128104447402149)) (lf 64327135158293) (lf 25636487262) (lf 7084360451406527102992))))) (node (node (node (node (node (lf 1138821) (lf 8855247882485865283600) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 82472901722126) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 121510330671253) (lf 16175079617)) (node (node (lf 13490266249) (lf 8855256897381701435422) (lf 13490266249) (lf 13490266249)) (node (lf 3557072917) (lf 127556503011396) (lf 3557072917) (lf 3557072917)) (lf 1925315) (lf 3391803)) (node (node (lf 1204243) (lf 8855256905078282829868) (lf 1204243) (lf 1204243)) (lf 12819292335) (lf 9150666052578913616040) (lf 3539325)) (node (node (lf 1581201) (lf 8855401024664405458996) (lf 1581201) (lf 1581201)) (lf 1044945627757707400) (lf 16309182643) (lf 954868679756480547))) (node (node (node (lf 2483200005) (lf 8265042144118633463824) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 90170020102166) (lf 59926403964965) (lf 59926403964965)) (lf 135804653068487) (lf 3514795)) (node (node (lf 3020005381) (lf 8265105202209998159902) (lf 3020005381) (lf 3020005381)) (lf 3691405351) (lf 15906676933) (lf 3342663)) (node (node (lf 10182981059645083369476) (lf 8855401020266358947884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 11953940559313576148996) (lf 16175177963) (lf 1008913528579162128)) (node (node (lf 88255274414891845003001860) (lf 9150666024534118629430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14027382927) (lf 134705544077493) (lf 1080987063388209187))) (node (node (node (lf 4764803079) (lf 8855193846986918133790) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 134151425392676) (lf 25841409253391) (lf 25841409253391)) (lf 1810645) (lf 3391773)) (node (node (lf 9961448974183116652550) (lf 9150395800859894513704) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1107989974220161190) (lf 16577847527) (lf 3375457)) (node (node (lf 14429642899) (lf 8855256906177794457646) (lf 14429642899) (lf 14429642899)) (lf 12027736550504384708614) (lf 132507192090799) (lf 954870334661230632)) (node (node (lf 88859811120682653817520134) (lf 8265105225299742343240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1513271053890756680) (lf 136905775538391) (lf 6715371526736136437776))) (node (node (node (lf 1122313) (lf 7895990176750040891422) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 1704016) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 23623114832) (lf 3309867)) (node (node (lf 6420178585566483398790) (lf 7084333445201925619756) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1405189058732654632) (lf 136904835915945) (lf 3285391)) (node (node (lf 1220745) (lf 8855446057362144362542) (lf 1220745) (lf 1220745)) (lf 44535120437257) (lf 132507192107241) (lf 1008901980485435427)) (node (node (lf 22542605918217) (lf 1114120) (lf 22542605918217) (lf 22542605918217)) (lf 16174948497) (lf 16712130793) (lf 9150359758868735950864)))) (node (node (node (node (lf 1138823) (lf 7822239221555506102288) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 127552879132686) (lf 1400875) (lf 1400875)) (lf 1098999269653364884) (lf 16107962560)) (node (node (lf 2885787659) (lf 8265006123018195828766) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 127557308317776) (lf 99517816152213) (lf 99517816152213)) (lf 7315726437) (lf 3375425)) (node (node (lf 10134659219) (lf 7896071249239915102252) (lf 10134659219) (lf 10134659219)) (lf 1581121) (lf 7449960523) (lf 3441023)) (node (node (lf 303139) (lf 7379562420672666271798) (lf 303139) (lf 303139)) (lf 15906611409) (lf 7852679253) (lf 1008911880586788928))) (node (node (node (lf 10000343173) (lf 8265105194513416765456) (lf 10000343173) (lf 10000343173)) (node (lf 1351139264859291684) (lf 127553416003606) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 999917328870719638) (lf 3227913)) (node (node (lf 11610988683) (lf 9150593953745941037086) (lf 11610988683) (lf 11610988683)) (lf 7986405415) (lf 15369543845) (lf 3293515)) (node (node (lf 12147925125) (lf 6715425586424339398702) (lf 12147925125) (lf 12147925125)) (lf 13490495621) (lf 132507057823917) (lf 878296495940796446)) (node (node (lf 99517145063557) (lf 8855337980866691924032) (lf 99517145063557) (lf 99517145063557)) (lf 16040648847) (lf 1117027413064843444) (lf 6420178585559972954128))) (node (node (node (lf 4765048839) (lf 6715389548831227346974) (lf 4765048839) (lf 4765048839)) (node (lf 1360147563759878182) (lf 1359910) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 6510338079) (lf 3359007)) (node (node (lf 87420906365063) (lf 7896071247040891846696) (lf 87420906365063) (lf 87420906365063)) (lf 4362526773) (lf 16577781927) (lf 3514795)) (node (node (lf 14429642887) (lf 7896071250339426730030) (lf 14429642887) (lf 14429642887)) (lf 127008023060679) (lf 16040943791) (lf 810742494416699427)) (node (node (lf 100616656707719) (lf 8855446078252865290324) (lf 100616656707719) (lf 100616656707719)) (lf 1712329) (lf 136905775308983) (lf 7895963147455695224848))) (node (node (node (lf 9740205152082650513412) (lf 7084360459103108497438) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1900648) (lf 1466419) (lf 1466419)) (lf 843877) (lf 3457327)) (node (node (lf 44531361898505) (lf 8855220876281263800364) (lf 44531361898505) (lf 44531361898505)) (lf 1548467) (lf 132506789388457) (lf 3457393)) (node (node (lf 2326548) (lf 8264961099116549947444) (lf 2326548) (lf 2326548)) (lf 12101532530700077006856) (lf 16175177961) (lf 864790088797028387)) (node (node (lf 57727112241161) (lf 135249057988616) (lf 57727112241161) (lf 57727112241161)) (lf 14430150867) (lf 25502318700) (lf 7379481334988652527632)))) (node (node (node (node (lf 1204363) (lf 9150404794865009737744) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 90169885884436) (lf 11745468587) (lf 11745468587)) (lf 65426781003799) (lf 3219847)) (node (node (lf 11476770955) (lf 7896107270340352737310) (lf 11476770955) (lf 11476770955)) (lf 134702322458773) (lf 7852564549) (lf 3522881)) (node (node (lf 14161436819) (lf 7822320301741961707564) (lf 14161436819) (lf 14161436819)) (lf 565315) (lf 130857723322538) (lf 878294295977984016)) (node (node (lf 1351843) (lf 8855301946572114755638) (lf 1351843) (lf 1351843)) (lf 14832672909) (lf 7852564533) (lf 1008916274136809507))) (node (node (node (lf 11074117765) (lf 9150593946049359642640) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 114359276273686) (lf 130303739076749) (lf 130303739076749)) (lf 9076798001593970114710) (lf 3375377)) (node (node (lf 11610988677) (lf 6715398561528040243240) (lf 11610988677) (lf 11610988677)) (lf 65424633258007) (lf 7449927751) (lf 3260753)) (node (node (lf 954862087049461892) (lf 8264952088618760306734) (lf 954862087049461892) (lf 954862087049461892)) (lf 15369674949) (lf 1957999) (lf 900827138461597726)) (node (node (lf 6641602578041397330052) (lf 9150539929242110165056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 130855843971214) (lf 8121147479) (lf 7379409277394614468624))) (node (node (node (lf 13355786375) (lf 8264916051025648255006) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 108862791794726) (lf 96218744414351) (lf 96218744414351)) (lf 15101321431) (lf 3522847)) (node (node (lf 11745239183) (lf 8855337967672552390696) (lf 11745239183) (lf 11745239183)) (lf 8120705079) (lf 108807751488355205487820872) (lf 3260771)) (node (node (lf 118209782145171) (lf 8265042160611307880494) (lf 118209782145171) (lf 118209782145171)) (lf 1646665) (lf 62129856946281) (lf 954870334929666092)) (node (node (lf 127005338427527) (lf 9150666047623862812768) (lf 127005338427527) (lf 127005338427527)) (lf 15101206729) (lf 1117028513516142774) (lf 6420241635954756255760))) (node (node (node (lf 110510650499207) (lf 8264952079822667284510) (lf 110510650499207) (lf 110510650499207)) (node (lf 12148170899) (lf 2015350) (lf 12148170899) (lf 12148170899)) (lf 1990885) (lf 3326259)) (node (node (lf 1225023080250851336) (lf 7896017206044386557996) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1466539) (lf 136905372803241) (lf 3449251)) (node (node (lf 157236471259150) (lf 7896071253637961613364) (lf 157236471259150) (lf 157236471259150)) (lf 114912455614601) (lf 7986913395) (lf 1008905283517022260)) (node (node (lf 7046766601) (lf 127552476479496) (lf 7046766601) (lf 7046766601)) (lf 14430134419) (lf 210014640652382) (lf 8855220860888101011472)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265006115321614434320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 134150351650836) (lf 15772016811) (lf 15772016811)) (lf 12618104422856248672278) (lf 3318163)) (node (node (lf 1140957195) (lf 7896161313535881281566) (lf 1140957195) (lf 1140957195)) (lf 1098977826827436180) (lf 16443580645) (lf 3260741)) (node (node (lf 5704425491) (lf 8265096202707324796972) (lf 5704425491) (lf 5704425491)) (lf 1614019) (lf 7584194661) (lf 954870333050617872)) (node (node (lf 1351717) (lf 8265105215404137693238) (lf 1351717) (lf 1351717)) (lf 129756332327052) (lf 134706483601589) (lf 1008922877850550356))) (node (node (node (lf 13221798021) (lf 6715371534432717832222) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 91270471270436) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1827027) (lf 3293461)) (node (node (lf 17043571204103) (lf 7084360464600666636328) (lf 17043571204103) (lf 17043571204103)) (lf 105015642742935) (lf 16040927463) (lf 3391835)) (node (node (lf 47830836371463) (lf 7379517380278345973806) (lf 47830836371463) (lf 47830836371463)) (lf 1630279) (lf 7449960495) (lf 1116979577059827742)) (node (node (lf 8412526040113556504708) (lf 8855446067257749012544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 62128917192777) (lf 7986798679) (lf 8855148803294062952464))) (node (node (node (lf 11208417415) (lf 6715398556030482104350) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 114362363281476) (lf 131404458746023) (lf 131404458746023)) (lf 1826975) (lf 3309863)) (node (node (lf 96217938911367) (lf 8855446054063609479208) (lf 96217938911367) (lf 96217938911367)) (lf 8120606761) (lf 136905372803303) (lf 3309929)) (node (node (lf 7896026205551422750854) (lf 9150539919346505515054) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 57729796874311) (lf 1657386792662171752) (lf 1008900880973979692)) (node (node (lf 8486322021408760414342) (lf 90169080578056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16174948497) (lf 8121147497) (lf 7822194185559232315408))) (node (node (node (lf 11342520453) (lf 7379517371482252951582) (lf 11342520453) (lf 11342520453)) (node (lf 16308920467) (lf 130857722298476) (lf 16308920467) (lf 16308920467)) (lf 1990887) (lf 3227961)) (node (node (lf 9731956873) (lf 7084369473998944649260) (lf 9731956873) (lf 9731956873)) (lf 12685058221) (lf 9150666052579048063144) (lf 3391869)) (node (node (lf 1302673) (lf 8265042163909842763828) (lf 1302673) (lf 1302673)) (lf 128107132035209) (lf 16443662547) (lf 1008906378532012067)) (node (node (lf 128104447402121) (lf 114358605185036) (lf 128104447402121) (lf 128104447402121)) (lf 64327135043605) (lf 210014640652382) (lf 7379508356586416799760))))))
set_option maxRecDepth 524288 in
private def p22935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed2366ca4503da28fa362c4cb03b91b0e21d83b48c7b18f400146c189a20d52203c4c306a90d1656084068653111c38141a3831e068a0d3c18f034d0c5e18b832886330c641a2434786320d1a34cc5e30df5195e34c86568c9b1a6432646ab8d9e1aaa346c6cf0d9919a634686688c371a3430d46218d1a188233ac6c50ce91876362861c8d4b1b1435246a98de21aa2331c6f10cc518ee378863a8d131c0434446738e0219ca356c70b0d59199e37386668d7f1b9c37a46878de61a1a332c6f30cc91ad637986b48cef1be433b46718df219c2309c6f90c2511c636d84708d7b1b6423846b18dae11c2357c6d508e110e636184388d5b1af421c46ab8d8210e2344c6bf08710e36358838c8d0f1ab41c646778d560e3233ac6af07190bae34482ea8ce71a1c17542738cea09ca338c67104e519a633b82728ccf19cc13942158cce0852332c6650429186e33482148007186c00146198c32000a309c6130005187630e80028c4318840014b7b890a14d232ec04f0cb90b3619082cc9693065c5a44b41809e2d02249c1f3092518fe262863e9633016c58c42238336088a0eec19903b9076e0cc81da837f065c0df41bd832e06f20dcc197037106ee0cb81ba83b306640ec435586420d52140c19d05010fee19183fa836f065c0db442b899a10aa576c06315d9090e17b82f5058d08f611e82f104852de62a6857496ef116c1dc4abb860e2aea330c68d0cc12dd626385d496e714441d9465b83da196a5afc45f0765101e33d8441022a0fea201c45f03190b0e0898440838f101c20141918322071a0f0c05f03320b0c0f046fb894a2ba2372c0dd003d109e2138b5e8da70eb4220442b8642018421583548c87150c23886e50df61b4a025c04b0c852dc6223840e964711345914b6f86060b22342c70b0d0a0baa5b6c57d0ba92dae14583ff024d2b9e0cc8ae68827173c1654411882210f42094b698b9e10ca19ec31f06792d9e01a813696cb14242924b638212050a32fc65f0d492d861cb844096bf10842204b5d88b61102160c2bd05820be25adc3730a01077e0cc81de80e7130c1b980718942140a000c071000201ca5acc6470ca119760c884bd038d196e15685e10516196c32e465f8d8a197a568c4c715a22cc62428552886b0c841ba8b30886710cc21f843496af0fbc2184b55815a026a5a9cb5302851a5e18f869696a70a8c35146318d8a18c2166c4cd00ae0d52165c2cb05e60b32249c18f09252d462d482790b5519760c8865c8c6b1bcc31a465d8966012c0e346438322042415681c702861974151c6e70c8504d60d78135053f0a8c177829e969f17ec5a6caa902e92d2e22d834908592b9e0318ae6940b065c01b81b69407113c30b45af940627fc2ad8a048b5716bc23b85aa8cd71bc43354b49895e06fa201c40308812ade04a80b8942b0c1c162447588e611d42a94a139426178450a4251956e0942536c09501cd29ae5358a6d0aae29a257cc19903c3133c0f046f7860a2be2345c2eb0d321a2a33cc6f70cf12d1e1f88588963b2c745374b458336086400f4b43802612325a0c4bd06870c641a14b3f8bc22a5259ec27505f12cee0cc84cb09192ce622c83b4966f01445964b358b2a164c40046a18d421be43164b33842e098a598c03306791bfe2468583088117b62f686238dfe188c597c6c908c50c9e18b8326834b063c0d2467b8afe1102249c2870926009c0d3465b85ca196c37c867a965b085c04c80e69657052c594c45d02f9185e30b8462964f111c195839c964b119430bc3110d9a1b3c34a46158006185c30a4b2388ca2c862fe8b1f954e1b1a58ec5df14ed18fe25181fd0a01187e30f863e880b0b24218827507de04da200c401080a110258dc46103192c6604c825701cd2c5e13e82f8962b111c1d04b138b4a17aa588c275058d2c3e32c867c8d031b9c3404b0d863e065c01f801e96170fbc2204b0985220a5417c4b07888e110232cc6fb0cb1044608882f895c303a40c6404581e2299c0238a65008a0e9c506464f95c2193a582c44507a20e72581c1ab003d2bd657a864e960314dc1344aff82e618ae327862b15fb1b1c2324afb8332078257cc21704d12bde072826895eb1c2c3634af3825604c400f4af1888e1032577cae308c92bb60cc84d103c12bae22283e107391a7e34f863d8dce18f2370c6f30dc12ba62be85a88d3b1bec34e4ae789a2077a35cc70b0d712b9632386c895c72acc3644ae18e161bf235dc6cf0d752b7e17e8ac895bb144429a4adb842e099256cc4c109f92b5e10b8533035a08ea283c4730bad141628284730a0d2b56313870495a7027428c8ac895a3131c2eb47098e121c2c3754703826a0ce420946ef957a148438185610c4b18943774acf954e1bf2566cab3158d2b2e0cd819d05f12b2610b823e958f16542f84ac58d22191e3808646958706a417f823895830c8c220441f87da107a55fc11b0b16103a55ec5210be52aee13a8ab9842e0bfc17c469789560cf2314c6290d2d2ade2fe87110cdf1bc4337466d8e1619b255ac3ef081d2ace38086fe95630c44557c177155b1a3c555c70b0c9d2aa638986558d9e1952553c70b0e112a9604e823e95470bfc11d4aa186222a7e384870b0d1d2a7618880a50c971a540b886278c4e192a54dc0a502e203d454cc6470e0218e254bc44f02e9) (q (ReplayFast.packedGroup 6 0xbdc1204ccb823605ba664c5c90b9a1232663c5450a921232662c087198706a41064cc185fe06d45dcc2170475152e1a484328a8f151c2a5848c893307ec5dc441f8896107a0d3c499034d30ce1fb8c3297d30bfc5f441a3804e068a036c36100d919c60ca867084e706541394669832a19a2333c1950ccd08560c982148c37064c30d466583261992343c31b0d0d0e3618d838c8ceb0c6c33a4677863619da65ac4550bf5326e22c8cb4990b111464d410380ae040a5ddc4c719092d6e2618b5a967f128c5dd45df8bbe2cfa658c45f196132362548c8c973700fc5cd4bb384022eca360c0630d812d2601f8b48997f2aac55384550bf605d42d88139086132f63838cbb8c520c425f2c647156605bc5f285f08dab162c2f185f105921bf409c86d49973072450a4bcd88a22f3265bc5c90b9a316a65ac3d1077132ce22a8aab154e05d415885fa99630c2c072817c995f113423146e78dce0e72656c48d04f22ae2655c27717c532a6225846289b7056c26d463d811a009431e4ca7889e119459186c70a6e2aac37b80bb02ed32962318ca3963e17ea5e1c3071785328621d843f17f716945fd4c9f82920c241624c9d85ee0bbc0d4823a97c70994134809517c52f4e17f8bd30535326e1e883a0993305c464bc64d0e0e17ca64ac05b15f1323e64783b8992700f40e38c008c5718ac0bb4c9187a60e82647ca6d00ba0eca646c037046e06fa1bbc3950881040e1bb81029917133c0ef4b0b8db2116c2508435088e2c2a644c4a106e6018c19e84071747111c5d14bb980aa133c5dc449b8b3a0a720d3c28d034d06960b28430805700ac24d81a4968700545a14c878ace154a248c0b70a690c9e2488326990b14442b4855299072bbc2f94c81879e0ed2633c03718cd31fe29b83ba98cf12a411b81ba881310246334103820631f6016808898f702741d04c7988aa05da1a1c063068531de335869298eb0c3c0c6463d8c7a049a639c49d0a0131c619083b298df05442e782c898db035c0824bdb88aa2f6a635c0d70f9531a60a88168808b0ebc082402180420112633c297026d0e1e2888b3a80d70c7c1908386808f011c0354c43889e310a632c4c503b9318e2688063177131860e4820a98bf04cc0b44c5d89ee05a401d820c98b7149c296848c98b3066c0cc826298af0f8c197838a98ab0cac1cd4c53889a1a22628c21d04d1313e18f839a989b113460c8c4b963e118a572cc3b15ca118a624cc3b188f2b942324c4589c20d3c1c04c4382ee2bd657a846298832a9c5558c1b02ee14dc05d83ba987f116c1dd4c3d87a60ee261dc0a502e130e60e782ca982b020c60a4bf185e20bb40e58bf0986f134c2f54c35895a06fa135c45b06a60eea133c26b05ea099a619c45b028e10c2618c0d7185f15341344c2d80ba0d52615c1c90595090e1218264953f2a7c2fd4c298cda0932613c4cf03b530961fb811898470d4c1da4c2180b6076260fcae7076d307629e8c1b88aa17f25f2c11b17c92cc623f8b308b07160c1fd4b0181762c020dcc4a9037130662268bca982f0f7c2a680d70771305627b820c9827033404d4c1183a62852294c52f0a5212325f7c45117dd303e2c585f0981b1c1c5e84c0b8b3217c2604c1a904ee0a62603c4530b6e2f245e84c058a7a17f2601c27505393006253833c97ff16c409c82ca97fb11545e54bfb8266103a5fcc4cb03b52fde55385fc97eb0fcc08c4bf383ce29425f8c0d104c52fbe2db85fa97db12a40de4beb8a3217ca5f4c1a905352f9e1f7842e97cb162c14e4be380b6007a5f0c07904192f7e1a9814f08652f7629880b5047d093e337824e97b717ec5eccaa902ed2f5e04e8519047d2f56566870c97a70bdc11d4bd18b2617c25e7c30504d12f362e185fa979716e42fd4bc9959e17ea35dc6bb0e252f1e09c8bc58b620b225e1c1c904c52f0625181b89767128c5c6c03103751b661bc86d896b712845ad44b797660a2425b406f80b62e32022c04500dd2c260038099161206f25c4c05b17112efe01b81ba977b1a3c18841a3850e068a5dbc4af176d2eee0fe81bc8b0316041404bb9895e00fc5cf45158a2a088a022c04500012ede01f833c8db700f436d4ba183fa2e825d9c28917652ed624f85e909f92ece24c81a6976304cc14e4b0f89861402350c275059112de58782e4868713440ee406d896e011c01080f106861a840364baf8c2618cc0544bad84ea0c1c1644bab887610c25d4c2ff15912e9e0a38118974b128c0dd4ba387de2d72249c28709262c3c1734635897e18d25d0c4c509462e7e0ef81dd037a2aec0dd4b9d895e06f25cdc4af03752e6601881b6972f015c1bc8088972b00cc1be8088972714c42ba4b91873a2e3e21d83b2971b09845c5c4cb15f52e2613086c4970f1b1c2314b8588c61a243644b8384ea0a625c0c4cf03b92d1e13e8b4696ff1c342fe4b7d843e12325bac43f07712d0622f817c8e17145404b82228bcb127c26085e509fd1c0e323816e8e030c4454f85fc8df7110c20646f98afa178c5ba46f5888a0e6a379c12d0231136e22f830902f9031e26d80c68cbb0ab432e46358ad613f226ec1ff00aa022226dc6350c3111be26e846f09b51bc604686148dcf129c1d046db88121a5a36cc057080d1b5e24e85670a011b5655581748cbf13241aa465d9682197c32e46cf887e) (ReplayFast.packedGroup 6 0x124411c4db79b6e31e26e3c1d504c937161348263099601540ef4dc3815e007a6e0ca0113ce03ac5064dbf94e629bc2ab8a7082db191c0b64dbd841a081402a8af8971701545c54dbb861e023a6dcc53d0bde36de5548c1a9b6b11446024af7842e2bda660c52f19812bde1858af69b67173c0ad82c89b632b0c17b82989b532fe46d44daf8d9e10ba6d6cc2715da07646d5c05f086536a65768c21076d368608d8da0956b111c55a4da790ae17bc4764da5817631e25e2c14906122f1257bc54d15ed368e0fd81689ae314dc6b84c7b87a631ea6d0c09d02d5367e5ac85ee9b3b0f641c54d9b88b61b026ccc5a51a69365e2d28d9582660a7a6c9c5b10a6e17fa6c8c4f50711363e298823c9b1b16742f54d8b8746339c5db4d8986960e0a680c92508a6340210fc21f0a2d361e1a483b281ef030407b4d8588a62ac26c1c039017136064b488af1a8e2752371c6e3117535fe0d7829e9afb01cc1cf4d7b825e0a6230dc1710a620f4c30d4d79917603044224d7782be05a26b3cd6710ad34e60748d389acf33344564d25999a268a630c16518c11d2e3a5890499570bcc17b8caa811f34940478d6704ea0c44183868f0d222aac55386471a6e359422a8bc7996a2f1c0ba4d5d88be15346ae4d75976e35ce21e83a29acf349404780e9031a0c4434886470d1e2a9c6b08bcd1852359a6b8c0bb187935be34883109abb039461e4d2b833a342a692c3110d22278c0474c37919632cc4224b0198362c0463c4c29829632c2595c09d19312a9656a817093c72acc32381710be6027428c8ba8933f10ec1d0417d9a4a259a047c60f011e267c0be476b8382093405d8b4082fb0c4434886471ac60c443478aab0bde1a443238d6506221a3c55382750612327c0a481c103320b242d884cf0bf617e422484510a6e05f405d805b1852077449285d10ed5267e695808e9167086c17c42b385fe06d42d1829a81ef2aac33682b30d09023e04783110d22191c07b8d628f07116c61e474b925a2ff442b40f7811e0c4434886470d1e2aac07b8d650bdf115467c40f7811e0c4434886471ac21a3c5538bcd156617bc07b80bb181e05bc08d829f0362117c61d81710be6249404e851907a6052c1d083b5073e05a4223843481ef17bc04783110d22191c6b0860d19960c443488ab3181e1a3c5538bcd0d2618ec32384f7187617cc4928519029605a42f580670b6203dc2fc83bd0a6e15d22f7c08f06221a443238d6118760b54459452599661bf2123c5b1186d023e57082470aaa023a123c3110d22191c66583110d222acc323874b01760bfc2f78c0f053a0bcc22f8b411aba05c461e83d302ca091c07680eb17f2278a047c31105fe08943488d5d0c8e2acc0b885f10be6023c24a85248e970c44348864719960c44349863b0d222acc3478aa705fe03a43a585ef181e352414e819d05e609dc5958aa5133e26643c188cb08a201a42fe80f70a6e0ef422f8d6e954b2f345524b2b9656052c0b48cc580a20222552c2d511b917be17f81a90bdd1d2e18886930c761a44559868f154e0bfc662860d09ea303c6a4829d0bd6067417b82770b6217e42fd8537089217cc28c874b077a2a9407a474b8e9635be69483b89a5b34b44b34d6d958a05ba6b5c2ff05f20a640d98b448e971e0c16a874a9ad306d42d1829e8ed70c4434786910cda191c5598be5049a05bc2f885f305e2046c2c585190a2e0a7c0d8876a9acf30ec4924d659876215a6b1cc3b11d9358661d89049a53038469445ef85320a7c2f78c9c9abf06a410246e3908a351c46e461b813a2c52292c50d0c361b8c2924d5d8d221a3c5f28d5b84de1a126accab30be51b9607186e49aaf09dc55c4d5597d2354e14c8d518b16046c6a7cd4502dd0ae612682e9057135361d783a90701352e1e78a4c9a33037c68c4d49836604bc14f4d47818233aa6a2cad50be134ee33586488bdf14642f742e185c234ec47042e185c20b544d24d0f87c62e4a3b5cd0f091a08443b54d2b84ea34aa6a1c31117ca1a426a0cbe50ca134fe02f81dc98530c441088c290d1d34f62d4829c9a770b5c4654d399a6e0632562cac5062134de0a48cb0955b2ab41884d35853e2e6c2084d338a2e1232698c14b031934be17f82f7051e08e2696c0c1115934ae188869105fe2f92694c0db003d349e2d185ea9a4b33344764ced99da348e17b8be499db33b411f4d2184ea2f9268fc20f05f1340648289251a02215a68ec2f705e22df268dc2f705e20a6a68cc0d9003d345e23d847905ee0bc410e829d053600ec094801e9a2b058414e4d1384f21622688c29b053a00ec0dd4d0f8eba1d842464d0d997a17ca685c277003d342617f8ab9159609e424642b3849a0acc0b94d07992e30ea682c64702e1340e1328cfd04d134060a0817496fb2b2c5be82f899ff00dc55b4cfd80b6077a2f7c58b0bdd33ee13c82f899f303040bb42a192d20304457424184820a8267bc2f91596086c2464cf5836a08f2679c05503b1088e04c822299e306cc11e4c55888e3152677c3cf073d33b604e817099d7114c0bb4ce9879e2c9a673c3cf074133960d48c9d0531338e10d8516998b13e46624ce184ea327a66fc3e318a933760a0845302e9336e1958cd98266104266bc1b1041933562d885ea99a709d4668c1490591333e1958410999b2af456a8c3a8483))) (q (ReplayFast.packedGroup 6 0x2a06459855294fb131427f473b88aa09d41638a0b054316c409c8b4e805f0a84017830506162b820edc43300aa322a0bdc537183500be15082f305fe00bc0d48d54805f36ec39d88d1005e0d0c1508a81061205ec4ca81db184e33cc26284331372170c4f781f714f927e62db8bda8dc70d2c1db402f8e7636ec1508a81061226540bd82f3005e254446881c3145218341588a550c1e23440e18b4d0dc601a40fb89f913592d3617f81671613178c14e4a818e762b82518c3f50b8e16746894a118a5234ca4fcc4f514a1278e2f486088e770c4c150449182ca10ca150c4911b761cec44784550542085c4fc82690a6e278c60d49f9911e02ec50881768e770a8455d84911b762654150821713f209a429b873b138216e42fc89e393c61c3239dc2a1042e12446dd89f90e7609a2509c455169a306a39dc78f0f2632c42a7855102c235a4656449196120a8455d82a109220604304854d0dee02ec39d8c791423278c328473b908a221416c88ae883310642f8449185422aec150873b042e124413484cb03be085c50880150a9e3422248c73b0542180c10b8cfd0922284a517c169052e17aa509ccfd090206646ab86e493f30394150449188fa11cc17f84908e770a844fc8adb0e76283a508c2ff036a14cc11d4a0f8a9a182239dc73b04ea0b1c61b8a0a8e772b6c29b8ddb154e306c39d854f0aa2283c0b08d691a11283e56d8537042e098c6ed8aa7183622145e685f9114e16c41d78432941709d416249f98542085c6e549db965a0be2371c1c313c117d638385f488331bf45538bcc854336ec07482a10dc627e420c81d1031a0bfc13a88b317d206a46dd878f0f26276c0a4820d193a0b2220cc2a101d206346dd82a10dc627e40d489db083127e60748dc313f206346c0827503ba133c66849f992a223440ed81d91842131402f8a0f01822d0444746e39b760a84371899501d233840c646e3805e1b8a4edc1a905fe059c51782988dc70a84074818d1b760a84371895091bf34a45a046e39b7623440e182d91382376c55388df14520aa4158868514aa083c37148df82962f344dc46e39b7623443c7879305fe179c2f18a511a9207dc6e989e085432c241504419841a13146c08afa85431b8c0c082a08567276c4fc80f114150a866e182ff054209d420c82c90b6237ac17f8dc3054209d420c82c9099e077402d80150686066415988df140e13fc2b9856b076d281e17f8dee91bf16c413a8be50e1a237c22d8c7f0bf1237e68a8b6d053a046c0998a130182303445042b384ea0bfc45982b2883309d417f805f02c205140ee8299090206cc5a282f885430d0c0ed8bf9184e076461084c500be0a846d68dde8543106446f82a1141d237e4658d79140e0ac450844198c06237c50780c11a5a30fc6ed853d114e2a9c5188a81083217f26e1ccf300aa09d46ec4d8180b637424ecc9db13b203b44f24d6b8b520a6a507c9db03ee283a371c6e3005f06a4101802f040932762be849f09192c260d482ff1aaa28be17b8c9d1586282628c8b2a805f00bc0d482ff00f2021c0b38299053e067417b8277193a17a424f8ac30ade13f42408dc28dc728bc13a82c70b621b8c0c0886904ea0bfc6f446e3945e060413a82c502ca0b1c17f814d02c205440a28299053a1be437181b501d22c246c08a091ad6030439d4d8183d6276c12589ea96132c240734d159a823602371cd410dc530de13a82ff0bc63452517ca2f030230dc4a288691966376e17f86450dfa05bc0b88c0f0be6046c04e8d4b853a146417b823e986f060461b8ddb1a9622144d280c10bde2f6c3288de18bba38026edcde11bf6376c0e18a0905b201646fe88ae9bb7376c5064e01956617c26edc84500b2376c6feca2905622f6a6edc2af17b530de0c082ff01d230dc46588850182376c6fc8a0903d6276a6fccb2d14da08fa6edc0c10a3217cc37e87051556189c0b98dd582de04e46ea4d4b8c06376a61bc18101d237846fd8c3703862784504806905b229b44e489fd01e2352a61bcdfb141a0bfc0748b2d14da08fc28c85f3186e1bf2517c18102ca37e4028805700f637f44ab8945117638144a2860312ce377c26a84330bce29441568a2e9bf3059c0b281811bf2251417f8e011176377c7018e0585b225a2701c8bb0c0635a44b38e0308660d241a889570a02135453e82af14a1380e22d80e90bc635240448c8186923202700c86901d202ec59b80e714da001c11f80890a3217cc37e8aab02ee114c1e789611bea0d245ddcbbb086537e60c08df91bf937fe2dc8bda9bfb37845068dfb9af20a8606082a105b222126fcc0e903020bfc59b8a6d047e37846fbc5310c1137d61a48df09bc3180c46f8de1149d37ce14c8db185ee08e2017c1a905fe00bc0168db09be3116c1d94def836a127c14d42b384ea0aca6f6c537076d37ae4348de988aa373a606c16f0c9a30326f3c0510112001c0734de59746057a6f1c3fb08812a660b88a9901e537860e18dda9bbf25144b088691bbb114c5e681411699376e4d18db91109237e45d88df1b722112147c28f05f137660ee84cf02ca0b226ebc58b0bd5375608d81689ba705945a08d2904ee0be2552c09d1549374602f8b4085670acc6644dcf8bf62f943864dcd805a08e26e5c0e504c537260608bda9ad70bfc17c8d6b025e2d12248c1b30476) (q (ReplayFast.packedGroup 6 0xfe42c44c7f84fe0be2580caab154e2c020b5cc7f02d52b3656685ee9c470d241c44e21888e31ec0b84e1f8c8e360256acd8115aa302a70ec1491681386e0d5807f0419094e05d82529c3335a43864e17832e06641024e159ad235ba709c1ab016e08f2708c4730aa5383e13d82c89c1b1bf4322816f050a17c2129c1c104a5382e55b81791c09382636086c28c97192c1884e07805a05a2702c02d006a05a2701c4fb0415380618381c91c0219543898cb5183616c429b82429c03115463c8175017604e46fecbc305ee32e2630cc611971377e1838dde993f08441268673038209bc64f476b84f632e228ac21119a209bc3b58c9e84b7096c28a4dfb823a04843104def842e2b2411d80371bd7128c0de4de9813a2c9a6efcaab154e2f1c17b8b009bb7085c569870d0ca22c026eccac7159e2fba6e9c5cf02a2104c1a184329ba32e7411e4dcf894608f26e5c5590be5370e28c839e9b7719343838ac6959b2b343284db382a236be22d8b569b4f14c43354d9f87de111c55fc16f157e17c26c8c28d0be13606092816e95a7191c5598ad29aff16541364d7b8b2609b2569c17115a617ca6bccbd517f92e7601f8b9c9ad3191c5598d6782de0a2c2f84d659aca25bc16d89949acb0b4416a89788b43168424645f5813a17d40b84d6386460c7c2054d17806e00d414c4d018036003405c4ccb835e35ea656c45502e931660b38c1e984f111c1d14c1f81ee00c414c4c11954e2ff2607cccd12492f662a68c3c869f0d3c1c44aa98946127c14f4a1588b636ba4ffc5370176099a3d4cc1f04cd1d861958af08ebb087404d475b83360664132450d8dca3162113c45517b103de14c8d3b0375023e2548534805f089c01780e9011e244407b818d199a35744df4227844e09d428680f7060a0bec0178c37053a05846088cb9142a0b246888d170581089e0c082268e97153c2a8848c8dab358455b447d88fa14d2113c02f044e359c36a850c8c332a9c0bd8aab154e31e415b80bb0c321a1236ac02f195a30ec65986448c33083c134422781ee143430c854d05f603dc182860304da162c3c781e3005e03a43d480bb156e162c07b80a51876341c3138a9b0a32309c1de826f05ee15d413281fd13f6089c175461985f603dc182850d186e153461d8d070c92146431d80a501ee186417b826504d2340c05d84c501ea0ef42ba461981ee00bc6658d11041e11cc681450d830214320a9c15902a6007a286c02f01ee143430c8d65060a359c304827505f6115436a8d688c3303dc18282fb005e1434301892d030209d442b874b178e2aa414e450d830227fc304802f01ee0c144ff8d670eba1d842868c0f0c320bdc13b878f0dca098c13481cb0a6e007c6b1809d0135186617d84550eba1d845f2829d0536373c3868651007605840b381290b62306c68086e5086628bc29b8267069218fa286c02f01ee0c1417d89ff1ace1154482875b0ebe09146078d6904de0bdc6bc85371ac6306c051809f0e1a1c4c3238ab30ce619540b785f30a1a19940ba8109027a18626bcc2651a06133c26285ea9ad30a7414d8dcf1a2205840b385b1094628ba607c02f1ace24142928c0e93ff060401780f7060a0bec301892d120a16e442b89ff08aa153405d8dcf05ee09a26b2c609060a09d40e482c719720bec2f185e7053a058c1054c5984ce31440e9801e856f115465a82b702e91ea617d830518b209a41338c5105ee0a7408d812f025204cc6b281cb003e1ea4606879e9acb23642c988e09ac705c463f8c1a9ac300d401b829e93ff24b46ff890493b309a413184cb03bd145604c85148567276415980eb01de27fa6adc3f7088135560e082c49a8b0c246d94d4187a60ed25dfcd3b177e0a625e3c45515562a9c5e34d3b853212b414e46698cd211c25f9c3d3077215145f94d2d845219ca68fc29b0952344268ac205041a015457d4cb18b723722613cd1f19611e4e0e082c68f1f04bc6bf40f79b7603da335c3d3162908b6108822c83eb0e6c0bec039156d03de07b802f02fa25444888c3b014a084432286490cd608b40cf829f025e04a46ad829b05da1e3c3c980e903e91d2e08d8133181a247a0bec02f0e9605f40c08c268e970bec68a8603030203dc3a58211199609bc1088cd18d0a191461d4ccb814a32c614d829d033e3344665474b805e32c413a874a9a2b0bec07b802f1ac619143268aa70e0e180c4b48bd112b604cc14e8275128a2ff40c0886881ef03dc68a4d2594da001455b4d158b1600bc047826d1221344e223839a99e7168c2ce8cc699c3117c61e4c8b86a20eca5b7c27516dd03de0c080f698ff189c38940f78b1600bc07b8c27191530de2c5826c984f00bc6138c371acd309e42b8db9125503de17d858b01ee09d4658826d9a8a30ea07bcc7f0b1600bc13686030e96309c10880f715531bf4607474b9b4e2aa43a54cd19a7608b2658c02f1a82369a63fc58b005e31fa656cd25120932760f98a50991723b44b38d630a4217d632685f498ff35146b14c379b3e30ea613cd451ac930861ec8d9097e70f4c1dc8549091a316c5f4c4ab073509b66b08d9f110907d65f4818c83d307a45228bf313d107a60f481ef03ea28fa0ebc09b0aa2007c0eb826c97d3058446f4b6d80a201541314b4f829a3042148c2f7052208ea0f4c9dd03d227825a6c4cb0aa5) (ReplayFast.packedGroup 6 0x118473f8e77031a0bec189813301c615d40b484470a5a149c630829704ee379214bc29d0532167c73d843f052e0be458c820a9cf731c41d98e7b09a20d441058e85940e057a630c27518c20a645df8b9b073939de23080410de6063417d831302662b040b48e7701ce026417c8de584ea379273fc0410ade111c6488ea11a25281e0048277025a03da379ce93008113863d98c4d0f8105b61f986f281cb0da4542404181ca180c230818d01ca010422f83d318e22e4c2f4856f17a6065c27040e5808205b475783d30a622e4c17f831301ca3a0c503821715b608ec2628d7d8352140a503c3d3172614c40038df909da01745c740e587a62e4c17f845f01ca036c070817918e20ecc50381a909de080c7428aec940f2e4c261853105fe35f42818d171a56281a148c2ff03663524148829886c70d8c543835d15151c560cd823a86c70d8c1b48a8280830f4c02046d593ce07c452140418082180c0b686d50ade146458d845f18e20ecc23084e1032e3a7c38a46d58aea3a0427585e9053e1b540978e7e9d032edc67f839e9b1b2edc1cf4b51864213443608a31091917b65db839c80db137c27585e90ade34440ce82f71a6501060b6846100da183417d818107a60c4c6c685ed035e332c3c7804109562d422f6ce9107a63a042ba820b18022c645c88cfb064217b25d3c3f7174d3aa6226870388c61c0c3644ea7976e0a7a036c46102da18341e982fb1b1a3a9c28c856f03020c4c03645ed89a2316a036c06d0bda299c1e08d07116101b65288b1905f209d4573806c9d4f0f4c1d08d7d171d1cee39d87aa9cdb0544505465d945a29445278e6d0cba2992742c27514160b240fe8ae90535363668b8ab69ac327940f58a4c99fb127c251829a89db15bc1cd822389420cf20b6c16d09f2330c11144e19d0e3a22111c16d09f20f641c4816d09f2088c10681b11d220f642ba83ad06960c841c583950a4e316c7218d8c844705b427c83d9071205b427c83d90aea0c841a58eaf05f63a44105852718b606ec67d8257044506ee181830515d905b60dd8c2102d9100e01f8e8482db0f642768b93080613b41ec81bb0ade138417f8b8f062606041d083b3013a11246b08cfd15b637e473b811b08c605b43644d6185fe2aec6b08df888070f640dd846108060eca148c2ff0521339e02d8df889db0f640dd838909da2adc1ec81bb171e15bc6734ea584ee057a276c1bb07b20e2423081bb001600341ec856f09c213b4752821f091a09e430682fb1d4e00f401f82989d4f0f640dd83829d4b2d7c0034d1f8faa31343e34ca5889a32923a0c0091d4906ee1ec84611a3e180c27a838b0aea129c28c8eab1a1e06ec38ac321031a039474483431d0e07a438a8d070e81347e1a4834b075a0c841ec8ea91d5e0bec6b58eb10ade0e2c1ca8ea71a3d3ac602e832107b215d4039831303020e7c04a8ab714da34ac55c4ead9486293c0f389e69d530d2c19083d9025e3abc17d8ea90aea3ab414c803f07153aa62b78ea89d5f11843064ea784ee3a9a756c00b04f2316a755c4f518ad347e6878c5b0cf6347a754cd171af93a9e13c8de29d4b00fc5c1815e9d4707842164ea186722ada74fc19703320822748c1971d212bfe2278afe9d3b02cc00f46f384ee1bca74dc4a917192e9e13b8ba69d331fac66e87f29d2f169c14d42979736103414b840a800f001c00280e69d2b0bfc14e4cf785fe33da749c1331d1135f66be85749d2306641014e8f95122a3c1b189f4808304bc0204e8d80ae00c404445ed8f561f542f687cc9d17113c57a81749d1305e40b44e87825e04a46944e8585fe00e401e82409d0706d424f8bd29d0315bc2778e7f867a0e7a73ec7410e2a2a743a14a519cfa29440fb89e09cfb07ac0f689e89cf712343ad8a1e9cf309dc094811880db29945398a67140201b44f34d6180b2016c50545ed889e164c2f64d0b9596342c17c4d179a2e35845a884a5093e15d26b5c197033a35aa73bc05900a205a273ac58b1ce732f42f84e718352080a6b5c48b08f635aa737ca71140208ac5214e6d94de279c1b18a649563113c5584e6b853a15f469ecd3b1a791076225841c8b43004400281368b37166c2d04e69816a0f5458a4e6780be10ba732cb9b037228141cf4e6387aa0e72719c647156605c42f9809d1c65398656389d49cbf2b3c2f94cb984e232e26aac14d03a60b2a56ec49d15b912ee2ca84ba85832c641604a1f9aaa287c2464e5d895206fa72dc05f15f535966b288cb11860b3c4684ac1802e004407346ff95821bfa50fcb430036039a143c289050e287a72cc1af00fe080a72bc585050139560d088d09ca712942d64e51828a1daa727c5a5176139361a88432930706e45028b49184d12ee2c98982807700ec11c44b9897212ec2fc4e4b9c8e16b2722c5c71c8939261fa84409c8f171c1fa842c9c8b172c62d4e43899a1bfa65cc2110ce50a8618381c908aa32e415082c69c232b742888e108f27194432986730cde09bc3c9824c9c8319ec2d64e31835638c271fc3a9074138f608a84409b2336440b74e3b835a081271cc4f7041538de25585a89aab006400980e685d30ba41378d55049938d60a482ca84a7094c1654e338a3208f2718c0b7047138be2c383f70501376e18282fd1bb538b613e82c69c5710ec1dc4e298392389e1838ada9c4b)))) (q (q (ReplayFast.packedGroup 6 0x1b0c3678bfb067a0e6a0b5c06d003a05fc0c3856b0a6e05ac528844d08c61b1c3688aa70c52306c12d416b86e6007403683df020a153404e85490ad614dc0cc81dd1a7e00540b48cf3023617ac2d8844d02d617da2f6c1331b3113b60c3860c81670bb4164406d86e600741ef80b300da13dc74f8e39182a15d40d784ed01a6033407e86b70df217b235bc01f161a0c845c845ed81ae2bb464a8389171e2c4c07e85ec8cbb2f3443e44ed8dc60eda059c3df016a2e4c298839f047a13d47348bb680db0dcc00e83df0e1615bc27a84df09d6179c2f480b301aa035c06981dd00da1adc276406d89be007427584f50ade0f7c22d8a3118e201b4178851717461234005833d0b4f03f41cf44ed89ea101c32e8b8f0b4e13b2059ce2b16ea04141cd8bfb01660cf2385c01d07be15d428c86f3889a1bca37cc129028a05a2379c4631ab21b22371c10516ee0e641c586c08d6f09d46308b108cbb00240978d768b4f32841d9437388c20dcc306440382522e9a089c11302d10f2e4f281e714990dce0c3801c869b030462143338c8e05c404e82ff1a4608fa198ce990f5d096e1888840821f24f46ee894e81ef1b041db406b889e2b9200ec3d30039010622d842e803b0cc407b810f0082100c18983330ad201ac1a686c3076a0e6c22d801d02661b6c5db8bd2803b15a41cd83a10072313c2a2854902d2096c00e8be906790d3607b854d198601041a186b680d703dc17f83330ad21bcc2a285490a9a0cc42018cc30626180c0878041071201ac1c5834d07560d0c5288c57065a123413c82f9168a0fe422083970dc50cce1988b9301ed0cc607b82ff021e0104230856b0ade0edc71583210986063430183311d0619742818ccb1ce232241cd4331808215ac1b940f787a603da0f7c43f077503de08784611a2207bc2308041021e0f2c2b485450a9215342b5813302d2183417d831301ee00745d3814f02a22bec1058447074237945df401d85c61b0c367840f081a169c2cf86f9063e2d0c59d848d162200740af40f7826605a41c4806b07160d241a68331066603dc74f820b198e167c3e740f7940e03dc13a815e879704cc0b483b71c562dd4030840f081a169430682fb06260cac1e58b7708560184360820b16223a121e5c3b716ee101a0f7c10f08c234440f742e380c20d520f7c1ef0a9215342b685691842043c0208461031a0c3c17d83131ad60b8c1e5845b076a0c841a987410e1633ec39d4741873e2edc10681dd14a21b8a1e5c5690ada15242a6810f00820f2c680870b19f6003c39dccc719ae077435bca5117f1003e007800501710f2e1d08e090e750b8e6b5854d0ada043c020855506ae0e24035838b06920cb46638cfb0e160a0c6a48dc10e82082c57682a505c60f2c53342e38d6e1a0417141ef87a607ba3e7c169053a017c13a8ea48e8335246e087cf0faa1f3460387aa8e77294410586e39b821cea0f7c6e31842043c0208461076e347c0c682fb0e820e645bb86c1041607ba3a0ce2b073a2ddc6008005007a1d040b44d1f984215d2371cc21021e010423083d90dc601ac0c682fb0c0635ac2ba8c3d18b6112413c846317ca1b2268bc8ff1bba243a610c10f008211842b9856b0ade38ac610818d05f6180c6488d1709d930862b580410ae60dce1db8e2b0ade0dcc1cd465d833a197239dc73b1a3d1c5e5bb83548cbb0bdc13c8d328807043c58d42218442145a12dc2ff0de62f4c14e81b50e2d043e12d856b008215342a4865d198605645288297021e15b45fc410f85fe15a437985450ada15ac22f8c2107160d340358cf3080617ac5e981b5198e390c13c829d072e08fc17a8b45021e2d026a4ca6f03ee279a508c48d04362842651c47306a91976020865d0ad2117c2b883b88cbb0f4c32e47159946119232ec2970e2a13dc748820b19ae330422f804116f219741da4cc187b20e24035857516f233cc2a28b3b19822bb2692c44d0bf51c561e98714943f0c2470e4715852e180c0208a1f1a4a15d45bc85370a9205645288e7d0e2a33cc22f85eb076a10ac5a082f305da1d145cd839f013a0a7408d844d02d617f2692c45f0ad60ee25fcca6714de279c506836b01de1f2a50fc2970c06010427a857516f215240ac8a511cfa13d41c5806b173633cc14f874502c22d023a2c2f305da0a6a0accbf903ba0c240ac8b408e2f09e4663465d95da136c360425b80823382125c44d164907be1338a7313ce29845378a0d149e0da412581ef1171010602085690ad6153412d871719862e2417f83af030237e402c865c8e2f3abc020856b04b6330c5c48a510ad20bfc37983af0ada14dc230818d01b603841c4871519e63a1c6a48d248e2b1c5c3a283c116451bce0cb871484b7287c02085450a9215342b6856908c2096c3018e930319096e12d84610c1a0bec18981811a260cdc3794d259a560a72660c5c90bd5287e2308a1f0c06063450f860300820ebc2b6856b0ad20e24740820d1712382c7448a51073e04bc0948e7d063e34a250fc04104b615142a4854d0ada15a475782fb06260a5c692839f19f6287c25784ab053e046c75446f399f6287a14bc1811d5d01061e986f300820a5c17f84610c1a39dc10b8cc1060a09942988b931a2608ec262832b1af90a5e1e982969a23180c0c64c6185da3442379c6030de62c6a14bc6f30082) (q (ReplayFast.packedGroup 6 0xe4e2f384fe870f0bb4162423780fe06ac10141b583922c420d9c8370b72204a006c1b3060a2ae417d8acb042e08dc55181b5006e003211bc1b3060a085c17d8cfb15961dec6ab8237053e129405780b707320e4c2958cd90b4e33245b68d6b070e12fc6108385051a1b34665816b1ac506ce55d83051572085c17d8ac3047206cc5d48d0101ba27626bbcae7051534be017882697530bec10b8239060a2ea42548cfb15961d2c37b805b05151dee10b82fb060a1dec69782f88ef70c1410b82fb0ef60a3c5514d6b80ba018c1314d639bb6210a3bdc5331ac507de3bd81f303ee27726b1c30515720bec56580350019354e24684c9097e0e0214dcd530535320622d8c809ab30bdc5804d5187aa0e82574ca15076e04e429b8a12893f127c574415587ee05542184d3f889e33e255fc44d0c46302a52ac3490081291610b82631592291411c4a338c8e2acc55f4233846608d417c42b185620ab452a4a2994660abc5144d33810201ec00f4d2b8d9e2d2a694cb9b1d360e7a691c29f1736309a36bc4bf0dad132628884c90919347e33d84010b59347633a82148c7b05bc31e81709a3311543854d0b8c8a1bf4684c1710be6027428c8c848e172aac5538c790bfa02ec29b8c9a801b00343854cf7801a33da508c00d142134060068d2a99df00347434cd9801a342a2cdc00d0b35054e006815299af0034722450d801a14323a5c00d0e952fce0068bf283af00340eb4cc7801a331a46fc00d11bd1b9600686e499a700346944ccb801a3462664c00d1a112df60068b7c996f003468e45a7801a169a64ec00d196d0e1e00683868a5300342944547801a151a64bc00d19912bce0068af298b7003462d4b45801a2d12246c00d0919007e006801e989f015c1ba8355174610d2199c03106652e062268b2e83b32e0416481d8896700b455b404b8966012a5c8c49d172122564388ad51129311e07f86c2972315bc29a4b3380aa11cc0ee4045808a15d2581c4c10ba92bf623985d495df0f145924adb801a08fc11d809516052b3e17b82f105312a5e00680ad1d39291600684a9070d29062be8e2c93bf09d45e3479f889a185a3ccc44d18091e161e28bf88ef729140f889e88d9b1b340f28c9c8ee72bbc5634757889e2c0457e474781ae099a39bc0d7076d1cbe2268ae487970f2c520472b9cbe306a393c53716451c7e6238d808beb0c24669448785f6300a240c41b147911e670f86c8881704e454b43db8b4a3362199c2010379039e0c180e686472b3c5e843219996299218fc457085d0a361828b3285170c1456d400d8f0a0032120c46b08d2110200dc7451621003600d83db001a0d641908a64801b0034533401b863e298200acc9702dd003600d800d06461e7a006c01b077a0c7c1ea8b3b0d92191c559816f02e217c42f9811b013a162c28c8c270e3e30ec3ab800d0e8e09041458772801b0ef400d8b3b0d92191c0b8809d156617cc28c831f184e0f5438f83db03c601a4006801507b60d5c04486470e3e30ec3ab8ab30be614642f8816f08f20ccc3b981bd051a277a1f0c193032a19ca00dc3d5077a0f8423386c9156617cc28c864702e20274363831f07a60e8c21d840b00362e442408c3b157a1caa240c32103021514397401b890e120419080150036060407385530775102e1e9860e87c32b541ea872687b71cdc205832307c21e7c56a83db0e4d0f861f0873686470c7c1918af11aa217d21edc321063e0f6a205c40b08ce1cdc18f86c90c8e2acc0b885f3013a146467745f5888e358a1edc3db0f310f861f085f48817102c39b45f5888a17d2205c3bd063e0c846278383010a17d4222872715aa102c3cf47278e4e00bc3bd4c4f877a0c7c2268463189e1b223ccc08507051cde19087850f321cdc1de8cd70e1a17d45c7853719e711342fe47378f0a1e6423386c70d921b443238ab30c5205c439b85f299af0ef418f8c4f8c8e2acc0b885f3013a370a3c2c44508da17d239bcc4f08761e1419085450e6d1e160c083110f09313e28c809d063e0e8a2fac31f189e28241ce440b863e0c8c223840b1a260e742c585190be90c5e1ff8316999729dc20d8a2c9983178446344b78bc212da655c5cb08590d2e1a58388991315645b24c7d82ca0462638c4bf077531860c5860a98bb0c847214409807e102262bc4c30415310602a803103f60222610c4bf0996081a603c4bf0ad614025fcc53d16452fa61e28be3818218aa5dfc44f16492ec62908c828c57113c3154ba7889e320a5c8c2fd15a52da601e803302d12d4614f8b43823635b254fc451153e0c4258fc44f08ca2c7c65a4b3b889a1192590c45717cd2c4e0078c7c8e2b113438a4a07888e102a3e7c05503b91d0605a823c84830bfc0d482408e7732bc6528de10d911c5e13a8bb08e1709e43a58caa8df3148468646e380b63192361c717076d069e01381a68d6f03743ae45f784fe389210fc54f043d169e3ad8be28a8b1154620437380fe31721b1c44d1642118a0b5c3631d1e03564f8836513ed01b614d86db0531007600e83df00da15ac0b580cd01a615a406a820b041a01bc37c8b0d0b4d096e0a88b6881ab0074036856b02d60ebc1d880d517120dcc5288603089a118c36386d1188218a412d416b80da15142b58569003a0f7c230818702d63a7c1058cd7041a06bc3068cc116a2) (ReplayFast.packedGroup 6 0x1cd421c8791005e1de418886910c8e36045d1879c8873061c39a87250e6a2ce418d831d0e6a28a4356864502e2027461d875f05fa1aac3d084390cae17bc3c48c7919ba1da409c80bb0f020c1437b8a4503d6387430446ab8e6a0c6c18e8a290d5a191421c86570d561c4c480879d07de060439c85ef0f1231e461d8769027202ec3af86f708b6364c2184a298e6a115459c49018e6a24043228d811451240639a89011673060439c4a2994521de2595c349079e37c2480c31d06362402579c3cf18a92ba62d28cda8e130cac3844adb877a2dda564c1810c1d2a5e2fe85371be9294e1a98040947f391c1c0832d091528a601781870e49032606780c9003128466ab8ac694172c1c1f9847a93f70df454549ef80ae328c21a473583162ae439a49ed8236121a4eec6e70679266e01c869692031154356480d863a0c6c40648df84ea351246acc550a322cac5934335869201046f88a1507ea0fdc2b58d4d09160cd423d479591aa17ca39ac79503061cd23c4c31d063610e432b817482f711543c480bb02ee1954389817b07ae37d246ac51918a922c62c98e7290ff02140b4480d997610e23cac455063a0c6c3568d0a8f130d24574477d85f62cf23bac1ad09de08323b8c2751a76066c3504753842e0bbc13d823b159200dc00c470b8e161a3a39bc3d116711c2627a8d9c8ac7158c3848c1a8d2b017420346258e8a282a25dc4bb131a16644e8455f80660df42508ba306790cce5ea8c18855f08a432541eb8a622b7a0c2cd2f12fd058e2628a4f098229dc0b185e9030a07940f582af0abe279c5218333176609d474a4163830a130426286950c4a07ac157855f0596058c4f346258d2a061426084c503d618944f74695898a293a312c16305960ac42af42278d2a1a343478aa7089a28fc68641858e6e061426f860e830b139c272873711aa137c26284bf098606142268bb108ca22c4363828b154e1e6445c4185877a235c3e58625076e061445c80bb1086089c3cc4737897e130c3024625877a235c63583b68abf139425f84c30abe2664302c45907a20eca2afc4e509be266c302853d127e157c4c784bf098611345778b25101a0ef439b4605897e29ca2afc4df09ca266c25f84c50ea60a2c49f84c309a618144cc87990a7a1c44312855f0ac614641de83c5101a02d45c78d508ea7061c272890109be266c4068181031621fc4cc84551d011d2e2c48749887a0e8206fc4c10bce13f2005c00b01bd1d0e0058d328993002c26447338016354a38ec00b15b51bfe0058a968dcb002c50845b980161bfa2d4c00b19dd166e005859a8b4f002c62e41538016054a2a3c00b19ad14a6005874a891b002c5f9448b8016331a244c00b11bd120e00586e488f7002c66942c78016332a14dc00b1939079e0058528833b002c2a3419b8016325a0ccc00b15e5065e0058c5a803f002c24640198016007a009c00b0a22131c1d886fe8017002c5a885b900160b6c3ba800b8016061c0cd800b033216e40cb86cd03c6120c23d80130ee200642f4819d010a301c2808573188d06762dc8199032e079c14489dc83370a6c00581990b72065c36681e30912120c23d848b14a6066c17f8b91033a13fc281808515ba16a439981e6833b0bb4529819b033216e40cb86cd033a179c2f482c7053e1df44f681991451066e1768a53033216e40cb86cd033a1dc42d380198e8616e2005ca53001635f400580190b72065c0cd8771141208ec176871d0e870b7c3ca471d833216e40cb86cd033a169e2f382c70b4d00660cc85b9032e1b34529823d0ade3a12005c5b900160064529875301721c7405289fa8e671e542c987888b73294c399860d14a61d0c39985b90c1d1d0e52987430e661e7c3a44e858e66183a741c44d0bfa14dc6704e81878a2ec273fcaab1a7d2ffe5558aa7195a2ffc65a4e7d87de116c1a88caa8ed71354034836e81bf037c06c801f02a61daa73dc4f71cef082c01882049c8b0afc15d82f8818f012404680c69c8709ec6124e2580c62e8270fcba30d8138762e4827d0591368621f8b271b421d8270bc3f1160d382e11e8b9d073d382609c8a129bcb173c6d94cdf8a6e370a286c3070a192b762238cde862f00a418b4159971205622b3c56715b9055622e8154996f0bd465b433389460cca3adc52b19c5075e24181d68a1b1d6c2864291825e0a420acc4cb02b128466638a109bc312747414dc387aa2dda6cfc27d0b11235e1e083c511ad36661f78a549b1f116c5ec440d87e610325dfc0b51b1d2abe2278bbf062203b45574d2b803a00ba4fec3c50edb113462445a78b4e1dc416a876c93f706640cb89fb03ca27f23cdc3491a551dde225861688e3165c2c884708eeb1e6c399877706221a4434a864715661a346cf8ca90ee91e6e3cf87330eee2b543cd4d7d85fe0a6a5a8c1971ce6162c5a84d6b8b862a7a6b1c5b7153d355e5718ca893ff31e44ff8c1a9a1332041fd4cfb889a2bba514c16305630ac45144cd98a422b2e1df8c8294a70c4c565429b833a065c14d4a3f8bfa156423249dd947e2772523c31505f127b60cb86d483cf291c52981e713d928fe0f58a3e95970c54565473383162ae43994cc98d222ea63238ab31a111cce0c18733162334646854ab9958a05c404e8c850ef7146468645b989ee385a2d3c2d105b61df2209c1510825))) (q (q (ReplayFast.packedGroup 6 0x2dea2b1c3c30ac5070e0768ab903062c4444640ed83860c3c07646e19aba183a0e1c1c308e200bc4c280ed0c1e0c4456a8d0d0d22272c28c87708b830cbc1cf41c38f3e03b207ac31b16c903b623880ed01ea070c370802f130a17044928c3b0c9a1c1c3018e608b831704370c1c308e21b843a983bd0782180c226847115ca24a448c872111aa24723a9c4710c060c140c0844d08ca1b1c364864715661d4c17d8c3b17ca356442a475398762072370c1c3001a1b841de821705fa14c40f5823b016e15345bc8b3f05151b8617e844d0fe611920e1c4710386274c60785c18302376c45341c388e2070c0c085c1078a22a403589268b8b19d435e45c1889a1d4c23286c70d922aac5538647156630ec0b8816f0be617c43ac8927013e028c28f851b163e31e46568c1b0aee12d405f810903cf187435e41c385fa06042268ad30d9211941e28ddb115103d6076860f1aba0632076c5c101ea180c0c080ed13aa11c40c088a712c200bc566898481db11c407681c310ce01ac47541c3889a070c1de83c103ce1c841a6889f11aa225a0f3c8ab0dc224a2076c4710a6211342e2886712ca1d940f386fd0e0a2aac313868d18f205c407684648ecb0bf438b879d0e1a2f2c4a145c585fa113429884710eca1e4439087a3069a227c2e28aa50cd51e8e3d18ac706661bf473f88828f4721d4658896c8f2322ac4c48d3f15aa19444e687718c8e38823b2c531165e1c5e3238cec8dc31f8469f41c388ca31243638e7f10a903d6238894f137203d41a6888c81eb170423881c301ea243c4dc89bd07a609b468385930a3226c462a844d13560f0462440f5937226f422f844d0e4203d44d841c3937211340e1890f1876312413686450782162c55389ab0bf613d466a41c39372113422f80f513622b544bb81c30d7f0bfc13a81490612287c45985a90ee103d6298844715ba203407a41c3932626e422683d3129e1afc4678da90386293a35fc53107a613dc2ba85370a922c8c2fe8d1507821c340d489ab156627b44bb45c18dc2170430445c58be22f44563858b113e1c5c43a45c1830211c435f85c112c236e44e945c188e2060435f84550bb61704408879112c61e8c0608d3f04222f6c328865304a219cc559866f0a8214fc2bd85f3049a148c15a85c48b83060423886bf044a11c42e0879d0eca258c4c38d3f1ad219423b2c455078a36e423289350ccb35a436445c188aa19944b187a31342030469f8bdb0ca22aac32a85c10b7a2acc36387130be217cc23285fd092a3224284831a8ccb11541e28db9174e2c8c3158b1f08ca1d944a1851f0a3614ec05e85bd0d8e0adc33286ae91ef33e43f0cb5918751b8623888f713711afe3f088a68b8b171435f86b086371b8435740c78636031a31ec31b0c792ce618d8dfa80070c6c001462186361882309c31b0c251abe18d86ae8d7b0c6c35e46b186361ac230ec31b0c392b8e6428c01160916762ce85a309152abe5ba83f3090527b62f98c0b0a322b744d840f588ca2c8c36486cb0a6e2acc31d8c3d0be602ec28c8c7b01e923de4a78785137520ce4f6816e906316ac53a482f877a235240ec8f7158e24a2408c811078a249a408c8eb17f2249a321c31b08ca2c8c36386c9154e2acc65a85f10be615dc25a84950a3a190a406c3c11355200e557864a8fe72b4c36447e190ce1e1445447bb84fa08ca3c8c44f17d23a0447541e783ce25923a9c8551d0222a2385c5ef018208445ed85b10f25079e563893483ab0c2c0a48e1d03aa0b240f3875288e31c2c23887bb089a1e423d0caa118091e460c1882e8e171c2c417847103061eea390c62317a11c2e23084710f762b2423084710f76117c3d083d3154e17f42fd85370b620ee45af80e10e422074306870b1bae39ca390c47103021eea385c4f5080d190606186158c8e1902238c7210c2a089423888310e161fcc334c53d1426307438686470e26195463c80c50186190618d816f02e204240128bae88e31c2c3f984550e42190440e8311197a1a3c3488aab154e32b463c85fb0bfa031425a82490a7e0adc339810d0af60c6c2f885f308e2125433446418e161fcc22a879115562a9c63c85fd0492190415b88108f23185417e86450dfa05c40b787910be217cc04e811b1006162c6a546418606180c419879d10062b1c56d86fc8c2b1c2c3f987e10422203440e83110d1e2aac34282b7195a31e408680c501860c6c18886910c8e1c846b68b6302e21904053861495b71a141378bc694531484480ce5f18390ade5558aa7056e1a12406c7e10e161fcc10884550f422aac5538685056e09bc4088303178d1e863638d0b08c620ba3cec2fb0ef309d45f287788f232b1c3018832854309d4150447186360c4434886471ce634340b8816f0a1202346fd84708f132b1c5718cae844f089c188470b88aa1e24417818b103a1c2c188478988aa185c40e8305195e1b1c6ef861910211e061768bc68de30c6c2ca8049158e353c38281090242189c0a181710de219023bcc6510e1a32d465685b102722dba3b4c33907391d7e1e788d48e73020c0824735817614dc56d431d983631e429b831c887305c404e85f30a322c5218ec0bb16ed0c6e21c844d063a0c6c5c247258b4a121a355c5cb0b8e007a32bc21d02a510e639a84390f22203439a845508a21ce43d0817f0e4a) (ReplayFast.packedGroup 6 0x193a45bcc570c9d20ee01d872788c2182238fc1671c86246238ec45b07691aae2e88d9e8c9f082c5d782028b03082c10184a30c6915465a2871c840f081c6108afa8a9f2b1c45244e587ee2d146514405810e380a1ffca6f03da293a1e5c3ff14e90ea61a884bf1be10a361e7896318a9037602d8051041500ee01d80dd0403116c1a48b2b079e391c2a7852909e20cb41c040dd8076055417e80dd0402116c1a48e47051a01446fc896302ca2492146c03b01ba08041a481550c060bf459583cf071209ae2f384e500b2154a100c18102a9058e32785f2829f32c45a540dd990200ee0aa82fd0402058c10b800d060a09ac0a7803b051a03741d4845b1a06328c655403b842e173c0a88c3302d2120c01a803a81bb055410081630c060bf4182826b029e0a3406e80bb0302116c3938e47079609846f843cb85160f2c52884a30a510a361d78d7681bb0554301820102c60bf4182826b029e235c22684650d920c14006821705fa116c06e828b1a062b9c23985cb1cfa131464b40dd81ba116c10b83af0aa2153c723801f154a0a340b48be702222d9a146c6bd006e38ca135c21716da02240188dcc829f1bdc182800d042e09ac1d2825b174627642d0814f02d109ae1468305056609ac2e7825b02a230cc6cd8169006a1012135c28d060a085c4ec8ae70b01058e10081550c0609ac05d81811ba6379c6d6845b0d561c9c38f83a7174629442f38059085a10cc5e5813918e62bfc0b1806913cd058e0b1889a8e4f0f141e08c4311351c7e6e98dad14a20f2c11b84a3161e37c2355c8d70c5620ea2c4c4a30a0109ae10081550c06116c2c485e7046e30cc1dd826b098624642808c73016e373a2c4c1550c0608040c08dd30b120ef422d86ab1b5a29443668e8d0e4e0eea355c44d107611945f186c7196622da2c4c1550c0608042c4823716ed16260aa86030402374c6d6858911ae12b452845898e4e2dda2c0c14f142912b622d8ba316ee0ed423a8b3100ae10d42648bd5011108de23a8c068403055417e8201042e0c1411b8ad7095a02dc05786bd09060fdc22d8c7f086214a43ad86aa895b0bf456b8adf12c214ac0d586ab1866120a11bc305042e0bf437b828d0996072c11b80b7015e246435e811118fe05a44b18c41177108de10b8961148a026c0d58c7f003108060aa82fd046e12b4028818115822cdc6fc8a6d154a2b0c11c852b040207ec35584130bd6160418982f8895b12b411b807f00f224640aa81810c06116c6198d5b0b620e44715853716460f141e0889b1b922562256c23702ce08dc03f80791232051c1fb815505fa046417b827f047e24944b1427d847a08e44b182f7119d08de0aa8603046e02ec0c0800708b62e8c13e85e90bce13cc2738059067a331c59d8139095a0f141e08981138912b657f84ad10ca2b5442e44ad991211345fc871f10f109f60c0800715820bf4661820b026e2c640b48313123a0be211bc1550c060bf425685e7046e02dc05786bd086630cc1a98918846f139c27985e70bd2154c3ad8c33003e09ac1fa858904fa24646498236895b0bf4661820d0416386c0d684ad015e08c435e81690626044448c81cf00c632bc21944ad841a06b41058cc30c060bf41898ba31482116c57684ad0776172c2a94cc78352346c5614cbb9946110257ccaed15f210ca48ec15103c2247241dc83b17f2211a02cca6d00b20d4c2194aa5847e12a411c45539662154c4b18aa4994738bc17c44ad8bd612b464b4a4188b6173c2f58c970b5a0d4c5208ca31c3932c61fa8e2f1166007a657c6ab1cae22ca651c157168a391264ec0070565325e72585ea99272bb42f384c51cb610ca644c44d08ca1b1c5558d3f17f2228a63dc4ef1c7531ae226872098bb113462dcc4b0f31311e21e839a82bb05740ab89188dcb116c3728c1989160d445d64c0f85fe33924c4c56f09be26225fdc88b1b0221ba5f9c0b712312f5605b839e87ff28741ff8a60979735d411e4baf894613f25d6c3d307652eae6c0882c947f0f4c22d834909ea28fc5954b7b816e384c7054b5f95562a9c5a8cc791ae2306a58fc80715aa20aa412c82515aa1ffa19dc82b17f21fc20aacb1f02aa2d64219415588c206341a9833b16a22d640aa433b86a22c7c19d8b598b6232924c0cad513012d4623d8918867702dc22d899308622cec1fa833b12c6007c1d083a50eb52cf6230860e9677264c21883a307ea258a58fc4611a612b363d88ad50f71246648c80af00312a9610d823e954715cc52849ed87b2361a4eac4f9010e388a4d5c1a9154525f64d5897d0b3226da4d5c5950b2625d24d0cc0b0f61264e21e8baa9313145c00f49878f722f443e0496d90122afc41649638a6614ac00f4919923200624b0c2170471250e1ce8c93074124d669e8e6b07ea10da493c47b07ee1b4c02044f189ca13c400f492586a2172c219491d8b0217aa48ccb450135233e1fa8588913f07bc020481d82a22eb235ec14f103916f62de86bc912f0d2412d488388b610cc2d88bdb0a8a02ec3638a15077a2cea43ac3ef088e2fea433c5990b2621ea40ec14700310cd61ec8334902307445ff467b839238b2008c01106a9123633d848c901b1d6c00f47e18176287a3d1c1430f230a8c0014771889a1e823b2c4f71c351d666dd81708387125407a40ed81da062c0e1475388ee)) (q (ReplayFast.packedGroup 6 0x12ac68f42378a221cca0ebc48303ad08060f984b683df07cc24941d181762dd465f41ab8a920d446f841798e1a194418e415589162dda071c2ff00c1016e23a84c88077055402d846100760bf410b8531047607ac05b86030a9a0f4c327828b0aea038c5d0403b88c2182401d815500b600340c0820117462b3458f8825077e329a0aec08709f2082a037caed00de010202dcba300b503763648061956606aa02dc05b00c203742b9856b0ade0a4400e81671be2303c5cb40dd82f2059c0b2815505fa016c03080dd0626180c22d815d1cda09d41a1893482bb016c0aa8603007606040bc816505fa018406e815d0eea1b34270888306923a320bcc05b003a018206eccc30352357c0b3829904ea1dd2030c155030200ec02d8acd06c6310c29b80bb00c215cc5bb40618076055402d8603194a16c44b68b350b56017e2ef8a9080b72e8c0aa831300b60bf403083431b5a054402f8a550aa22e2406e405f8076016c0aa80611b5a05e40a883131b5a0d0c17e805f0bee1542030c46100c2182206ec34902aa060401d81ef1bea02ec1de80dc82f31f4c62e87c282bb1f543e687ab029f113c390406182aa060402d803b05fa11340308c811656053c0ae8a5100f6059453689250aa50576595826b1901053e3e98c5b0f85018601d81550302116c02d82fd029e074411c83bd00c208dc0ae85f702ce1c7c1dd415d82ba05e405d813915fd08de11b83fe8473116c11c8a511bc208dc6458500847317dc25641d1963e20941df833b17f22afc3f441ad944607b450c41ab97d61c5a02fcdad1a921b8c632805f0aa105e65288ead124a16220aec45b14a208dc75684a30a020d441dd414f8f961f4c3e183bf17f10376315806080df2bb475140618f7e2fe43d7405b82aa1184030805b01ba01840aa815d010e0c4c17e8b2b00de2b44101820b035a06a4274814e82bb10140378b2a81bb01840aa846102ba016e30482fd06060374209805b03a237e411c87bb12c503762e781791a8a0b2c70e82f704f6016c0e88e3101b90576030815d00a2055417e831302ca06045608b2d14da2b0c1c7415d88c218240aa831300c20bf40ae805b15da3254649820d198606ac272842d087611742e8415d82aa018405d803b040606a40c08ba3104a2c7c56680df877e18aa030cc8102aa118403080df093e0bf418181d102ba173c304415d872202dc0d5820d176a09f206fc06115da037c5c58c3e81bf018423080df1926182206fc061041a330c0d6815506260bf4576845b0776132c57d8cb11ccd0186030849f0406082c0d681ab01be0574165406188b6055417e831300c220ec1a883bb098e124241dc46102aa0bf41898061107606a40d6845b196205945ac84309077116c102883d05fa2ed430485e704fa02dc03c883a80c3116c1058061107b0d4463840618416080c0d680df035206ac22d8cb1086210b4030883b986624623bac05502ca2be2077ca0d01de279a025c1ed00950dbe354836e8baf175c219475b8d7a295238ec4ef003d1bde28884bf190d08e65968a6d04711b961818b168c3b02fc05e861c8077055417e803b042e003441d81eb0a6202dc11d86e505162cfc1e98b788dcb00ec2a6883a8c9f283c37b45518866227c15e84cf150100ee2a883cf007515c652883430711046617b8119168915460aa803b0aa20d2422d82fd00ba01440c0816507662eec6fc456d8ad6116c4f6455180760d2441d8b2b0ad60e22081c3f506ed01761a4871c8077040c2b683bd02aa01742fb803b05fa11843048d2b0ae206046fc855100b62a8a2b6c56d078211840aa805d020617dc01d86091a56116c17e8181000e193c37281f714a22fb467346e58ade15ac6f58c8f0479193e45c834d108515b6230815500ba040c2fb803b0c1234ac22d81810aa235841a18b890765141e23b85068207017432781650dca20ec2b8856d113e040c746823c8e3f040c7468df28dcb01743278165007628541a180571d1a0224016823d0a62141436688d714cd193e02e803b02aa118441d8d2b0c9e0ef42b686e515460d0c61f46e583021546226855108ca1b245598ac7116a2f8c41e464f90760acc04e87831a0a113429b8b7e8bef06046f34551917a2f8c424438f99460e3a118c3d91c4503764b1855080bb08c40aa803b05fa11840c0845b0c1214c46fc805d01ba15ac5d645d787ea175a2e8c45b165a32ea2c0cacf15850e3e22d843114a6395c4ed4231974608c2029c05300ae2f9a118c38f0462127e0a8807f0bed0e460ae86e484630e3c1188155062600ec23081510c1214c42b9856d0eea384c105875b0dca07442e8438f893e08c40aa831305fa01fc03c816502ce24641fb845b008211041a8838f0722247224fcc8104620f4c01d849f08b60eec2c08ad1099636ac32745d18ba2007a355c3f50d551b9616582c904f6073c48c449f95da22da118c155062600ec17e883b0a62384c4c080af0d7a08c424f85f780f21c7a24fc4610a62384c4c080af0d7a00ec3ba81691a561b942d581370ba217da118c5311c2602bc35e823100f2059c48c8af9184a31ec13f86e48463384c05786bd02d208c42d081a9198639c45e98aed093e10ca4c0c2b3047a0e7c0438bb6846302dc48c8af9040608c4088415782ae390a48ec23d047e06a40d682f7168a32c408c464f95f6) (ReplayFast.packedGroup 6 0x242c25a85bb0a16024c1f0848b0a3e17122dec10f030e113417d8291117a119436386c9154e2f34690885e8653061c148410f8c0618540c3810f089e16f43eb88ef11d20f1409984650e4a21d419480ec8b7b113c2de83bd0c861fdc4ae874d878223544ac46439d0233643f888d50fdd043e0c3810e8b7b113c2328bb10d8e1b2448586471566251c0b885f304520ada087c2fb124e113c6258c1b196a12d43a687d711de0f1427c853908ca18ac5d3817102de242c28f8025023e043c30e85bc8c2b212c435844d1d02061c3d7410f91ca1fac666894681bb0a5c06e879f10c2113417f810f0c8624f2087c10f01d208943b1813c821f0bfc148803b1952043c69086c8827b113c2318e8b18861b2409e86470c2a02340b846439a422cba06ec06111e2280c473864301ba25346cb83db1736020c62f81391d1503764738763089e1fb406e894f19520fb43798ca518861b1c35685230a3a16ec2df80930b89037632180dd127a20f622786f308c61b1c36482b70c8e08a40b847ed889e20f2321c763089e1fb474089530c860f044a58a3f01da2474574894c923b113c1f686f3194a310c5c285230a3a16ec2df80bd0b8923c614b879f10c123ae2258ae491070cbc00c433189ea1f2a06ec5cf02a2374c04184f7145e3052030c8eb052e0184436818705f60374148844f08c61b1c3648aab17ca337413a894881bb1fe444186470d9223c43fc844f189232a41de817912c90186475818711d603741488ca90d920bec03040dd852e23ac06e82fb123a04cc22784630d8e1b245558ab317ca17c413a858b156a0cc2493c44f08c61b243238ab317ca05c42f9826f1a592476227891d0e4223a248ec44f0e422b943f840dd830e0bec06e844d15ca1eba06ec84b0522037465448eb852e23ac39d8a0312a914be024852f02dd23ae39d886c8663113c1988ae511d63374472465782e202840b780250cad174e0a885d305961344219490b8d920bec690483d8c4620f245ec7af078a21aa41ec953157a239a14bc17f052d0ca636386c9154e2acc5e68abd11c90a5e14b879f06520604498432983021fb4194844d15ca239c35f8291127a312c5e643298fda25542268721129a0ca441e88e6865333341368c4912a6162c1de845f0651220e61d88f0852f05fc14b879f12160a5c3cf888303021e144bd4883917a00ec14b879f0302220c4bb48bd852e1e7c45e890b83021ff246bc587050122f60c082970f3e1134405cae511e508161028e771cb9056622f834302b22eb225bc3c515350cd60d88e96851b385c146429782fe0a5c0c08b3d0f3e0cd401d86bf01da220c25b880a910715542d4cca506c616ec2df853f11050cd63cf83350fba16a427480ec8b53052c65285a906c50cd619a80ed003a22f446b432987ca0ca41dc48bd80ce22f246bc44d189632945e685b10bea23fa19ac14b066a007403388bd12160f0438a85a9164522f661d80a50c8a2a6455380bb1d051f3629b87cc91730f4c1f28bac916f16dc2e18816916b2acc323817102de17cc04e811b0a32348a44fc2ff1a41220e2268ae503850f8e1f188d48387113423186c915660d8c37985f107c2070a34ac3d307ca2b7461e8bad0d2a15d2274c21119520d8c65286f30d8e1b24368853f0b86148c342864707c213a4085816e8653117c1948a0a8b8302d42988d8d177d038e07186c889172f344a3412d82da04b408a8b7087cb152470b848b032e0cde19b8d12819f0f9446a40c987ca033c06486ff0b81086610c809a908702d4298839f080a10d4082474b816a0f9c2988b930c1a137c2f385e90e96007a41ec4ad052120ee54e89208f2b1b2465446bb95661e5220fc5c3179a1aec20f4825979a203a3e9c68d195116a629b85b1132628c40a5892519c2065c2d489271c0e32423e6c0bb19c103d628480f487d30fa41c547cb87d20e223e1c3e71cc91eee7348e1712c51ea63a983fa8f470514707477d860e2f1a174c0bb05d11dd65f58e2086030c0417c40d581aa27d2058c0b119e107660ec82c484cf0f7c133443788b61af421b476b84220c4434782b70d1e1a44555864718f232b40b8816f0092029c05086568e8f15343a3438785de0e1a3a2c1a114851cce13d812b17e91c7e5a4820c8e2f356c37f46f199721c32371c4e7003d093e12787108cf702ec66f4657823e1e8a327c6ff074108be108831118ee08ba31ec0831c7117de06980188ba318fc3a245ab80ea00622c4c129025e00622c0c1a90b01065610c8c128327064c0ca86848ae7199c001432386462fba2a9c695077115461078bd68a8b0d0c129c0bb1bd9056e26d815b04a514be084863c89f3113432286470c9a2a9c36487071836372c23244e9994a1a2c2dd85bf09951396163827c85e30bdc178829c8997199c358400b839239ec0058bc30cae37f225bc5c3194901de0698077020912b62db8ca4855f2ef429282b7055e17ca133c0d70a9a0edc5bc8e2504cd12ae56386fd155632b43788c78893f035c24f44a385da2b4a24fc3df0f51125e06b854d0f51124e1a483ba892332342ba44058a5e33d21ddc45b0a890e461e1876a805300a45b5405b9662016a147c293051d0e3e183867a86770bfc604431d86ea27ea18bc3030ef90a4601d80ec85170dd44f7427d842e2f0a0dac307036909ae24b83168473))))) (q (q (q (ReplayFast.packedGroup 6 0x4f20d7c171024616d209ec1d7021a113c12284630d8e1b245558647156605bc0b885f1023600942c5813d030e1d442da890c827b1c643ee813d090e1f6a086c5d9021a11341f386f308c614643648647156605c40b785f1013a046c2c5839f053e2e6c0d78266821b176420281d7099611840c686030219176620281d7099617640c3879f0ae715cc44845d98f7e15ce29086f2880b113c23186c91566191c3638aab050605c40b785f3045220f46528363195a0424202453b889e118c36486c71d16310c1f08685009215ca297c4f5010a0d243e54467983619ec63c43bb8a5e32b20ebc4cb08c203a40eb8d110bb2119c22784630d8e03a41dd80ed0a76113c23186c7155633743648ab3120e0f1464185d78be2125424f43bb88ce113c23186c7155603a40eb84cb1462175c17d830506c631e41dd853701760d441a9826918a20bdc65b85891a75176603584668baf03a458d453b84ea1df2233c0e908cd142e2e7881c88cf075c285872f0c06132c429872d10b20f1423386c90c8e2acc0b8816f0be217cc04f83fd092a163c28d83630a760a862e28c5283af175c2278ae50bae113c23186c91566191c3638aa71556176418282fb003a0a84076840317ca05c40b785f10be60bdc13c809d0236162c28c878f053e087c0eb81b1003d0a8600e8cdd05422fbc48445d98bae113c23186c90da22acc31483110bb1175e265844d08c61b243238ab30bae2f44572885a8baf30ec42945b5823e03ae65680c718f1007600e861d0d9232a430a401d803a16d426580eb05f6175c22784630d921b44323817115662f942f9826f0d3e08a4345469f8fbe2f443f345d78996007408640eb81d6113c3da401d8bae1a1c00e4615974603b200ec5d70266007461b8d34803b132c00e85d7026616d430a82fb183e09d44278c4d10b5185630a8687889e118c364861d956617c42c588b48c2b1cbc42845d78bae113c23186c9156616d400e85d90c2a0bec62c8c4301760a9418282f71b89085630e82148c2b0c1422784630d922acc3638ae513be240c5e889088bb32b944868bd11229175e00e85b50996175c17d85d904ea31622ecc72f10b620e416c884e8baf222c4288d7b112516d6187850a8b67050474545ab955632b200ec461003a1822281ccfd0a05142e23084cb031903ae07588228997060423086e0805309ac34f8028893f118c3638aab0d920d8c6528c79195a0f8428484b50b76105c3578b8501261a1a21cc54d093d101625a8ab30be215dc19acab30be617c41f08685092a1424265421b9bba26ea0edc21d01962d520bccae703b505d61b08a8a81df03bc533415d85ee0cd465b41198bae10ba058c47708e6176203bc44701a6033437f8769003101be03b806f030e03b2037c077030e02c408c8077174600ec17d845b07a605e43238ab317ca05bc0b885f30be209d408d809d0a32162c648839f053e10f45cd8bb700de0572058c077030e037408c8ba30076113c058821b17d228a43ef40b18076113c285834d0fca1ca457a817702ea0314058421b905623dc490411980ee037414b8119030e086a1dbc07d0b55086e301821a8233061c08c436f8dfe304a08cc03b17460464397810d821a1f0208cc11910b5086e01d844d18ba1efc57288588233113462684630d92191c55985f10e42162c4198880821b31ac3dc40eb8e42206a03bc36f01ba18543928077140603ac321870d0ca232845a840eb8f1603b41f3844f1362312c57a817702ea02ec0628c1b0a6e0edc421890f0163113c231883d01d61b2203bc7250c2a0dbc06e810d01da0f9c03b8cbd158a10e203bc0ed07ce11842d982ff0a622f7405a80b1032a10143ba82f70436324403b85890e9610f429b8e09023116ce39d87a5139a1dac494410d8e4a18541b780dd0f1626f42aa8ca506c604342da85b30a7e070a086c211089e118c7458c4d194a0d8c37986c70b6a16cc29f85230d0a1ac408686668e4b18541b7845b089e118c5af86c68c2b0a5c39282970c2a21d41b782970ec618523bac5c105211d8e518845b07a628fc226846306c61b2429b864715662eb41a8819702e205bc2f8809d0236162c753839e8c2b1854392c79f1119195e18886910c87191c55987748c2b1e7c5d1889318d6222a2dec3d307350dbe14b836f0b7a26ec50188a88b7b0dbc06e82970a16089c446440b881605a21b7c29701ba155c3cf8891089e0dbc57a81770176370c29b836286df00ec1b789128aaf317406e450b889e142a194c3d50651142e6258c1c89171bf43828aab0c4e37540ba436f889e23dc410432986920214640838301a60334441410f88b60f5461140dd821e01841b789310c06061c03087e912720f14194829710ba113c23286c901ba1a241f583ed1266111c51940dd852e018442e844f0fd224e41e280dd06de24c423286c90c8e05c404f8c830a360ca43638aab19ba24bc18182251a3a2b6a194c06106de24c419480dd80c20dbc498848b00c20374471448b830e1fa21edc6470f290dbe14b806114062172087c0610e7624ea075c6470cad037614b806b10b90186030829701ba180c0c385bd021e0bec148848b0ef2377422687eb128e25041e284f907b6169466d846519062c8c3158171064a24fc365855701d60dba245c44d07da32a46258c4306c632943798b850d92) (q (ReplayFast.packedGroup 6 0xba417d86d514862c4c0f281f31402293c537822b098a31cc53842fb97322f046a440cb803a03b42258ca90d922acc57280ca85d311343e28e8111890b0e0c380a6856f113c38142b596022e1a13bc87b114a037c455426f810a13d41f442678896113c44642479bbe1bf2075c4fb01d5086e45180df10f107f628785430cea1ba20d8c6cb0d521b1c35c841d048e0db20d7c4f516f103ae043871f0715037e23c8ca8819f0f945578c8e814f029c13b80cf035e050413380ea819f06bc0538141003a033c489889112f6113c56a89b501be208462483bd078223544d740df80ee089c5d1821b132d033e0d780a70176050415a80cf089e037c13784b70361037e0678141014e06bc15a80bb01ae093403b82271746345c06f81fc819f050405381af056a02ec42884b7019e1ed215ac01d01a209de05d8c4284df1f741e2862a80ef0f5403b425181ba36044a6424d87aa0334069807703320cac1f98af0835f0504230818d014e02ec55881af049a050400e884d15aa214c5d186430f2a2152126c0a7017609bc70a80dd089a08441888d6d04a21a3c3488541154e19b43428d25049a0ad42bd810b066909be06b80a6844f051439941af814e035c0a0801d06221a3c3488aa70c8e05c404e81af044e111c3bd8d50835f21e43cc80dc814f0504230818d014e06bc2268643165d099e5d186430f2a2232116c333095507f6514894a835f029c22381af089e118c3648647156605c404e8beb1aa1016e5ba805b0d9d06be3cf80a702822144067c891089a2ec41df80cf1111031e0fe8738814f1e7c05380eb089e007423186c90c8e031c4ba890d02e202741f38739119a1f0c3a240c78f3e03ac22784630d92191c6c0879f01d6113c23186c90c8e1b1c0a080c681d7050400e80d190de2b5444540a7814e1e7c0a0801d01a203ac4da8c5d129903ae22784630d92191c00e8d810aae25ea053c2450f3e03a40a0801d01a2113c23186c70d922aac32381af12ea1e1c486817102de029c08e80ea835f1e7c00e814101a2113c23186c90c8e1b1c555824501d236043b781af02dd03460688bfa844f35b409288a30ee22192068c6471701031e5538aab01d20074437897511e61dbc60d8c79195a05bc0b885370212048c0638dc3042225dc15b80d083fb305427b849083af317407541cd858604da0cecd55060e1e8c00c4141833a05fc30a81408397111c22e814b07de10bc2138b56833b06740a081c38c861e520d8c5211762336464c83bd1bd220620cec461159104c60988339082105760428708828305740a08181033a11340d8890d1876312432283bd07822a9c54b89a88363113454e8aef10760c441e9868f164a2a9c1e08a97122d06760c0815d02fe1e7c40d414182ba05040d8819d03020a5c4a6890d089a084461d8cd10c8a09bc1388aa713222f142fd41b1828205740ce8181121a11347408d5d136906760a0815d02fe060440d414182ba05fc076844b033a0a5c0a08a9d059e240c188814906121a3c6b68b2516822a9c08d83c101b634940b489170b621e8c3a14141833a0a5c0ae817f0fe21f7c188821102821a3c34281490612287c33682e8833b057400e819d153a23d41678d37120506760ae817f003a20041678d37101d05760bf879f15aa11340c0801d10161ff20a0c80f0de22092065c807157a1f62030c141083d0076141801d00de032c27480608197032c141801d052e05743cf885082bb061c0658283003a0a5c3d68283003a01bc03087850b5104363798523093d0346745813b1886030c0688ca4819704340658283003a01bc22584630d921b1c13a81358f023482065c283003a01bc20a80cb1406345a065c283003a01840378187019504b61888c7704590436141801d00c213a403740d18b7614ea065c34d1d1605043ed401d821a06742f685a5099621d400e815d01960344096401d8996118463a84cb08c2067468884cb021a06742f6801d026a070a0cec19d003a132c113873b0eee22aa0cec01d021a132c0ce818710a206c44468ca90ae6190c36441b1888e0fbc2268a33165d0676113801d099603b4225819d15ca118c3da86c905f62f9413a8ae509c1067611380ed003a132c42d885119520bec3648be504ea3134427412d825a057a068c1330b4a0bc406881cb17e2098c1798e4e82bb020c62f401d821a00740ae844f08c61b243238ab302e217cc04e851907ce2c520aec10d0d0e043400e81870266020c0ae80cb033a2ab420540cb84ea07247288b4f1cb20064065821d17850676227819d08c61b1c3648aab15662af44cb8cdd1375067647f85b3121d057600e8083021a04cc0b48139021a0fbc0998b710b1617c42d586fc803b1184265810d003a17b40c681359b2e06c409985a505e204d417d83051c9e09e413b81d6803b132c230818d0e4e0c1417d81cd003a113c086813308ca0ef40ae86fd0be2162c2f98d95053a0bc428c81b104f206742ba81fd04c90576099815c839b1b1c00e810d0266132c230818d02bb0c1417d8aa715562c044ff81cd02b9089e5d1810c82bb05742cf82f083af14a42418268838721443da89fd112104f65e68886821b132c0eb810d027a214c1138555089a312c2fe85fb096a113462585fd08c61bcc3648509156617c42c781c2844f132c3d6818710a2089c42c413d9406) (ReplayFast.packedGroup 6 0x8c321844f165d01860118061013e200c06180070522180c05f409f869a018603080dd15aa1fc2030c02300c2001c148809f0c06280c40d4061800e0a4465480610d8e1b246218e8b194a0d8c09d85bf0b76092406f8334817f12b406e812512bd027e2568ddd089e205c1318e8b194a202409c85b116de185c4114023817e0474011886b0242111c226873d000e0a4409e84650e2a027c36485c310f2227c443413d877a0f0446a889a813f11342328b230e2a1b242a0853f0b76191c5598a3302e217c41f5809f0b2e0a82090c0bf0046113400382911952086c62586c905fe348409e4023845a112c09f811d078a02fc3c2846501ba1cc436482191906191c559886d0a3e146c0b781710be2046c04f858b0b2210445b88ccf064a0fac01181210d1104fe116811d017e1e1406e80df10c90476116844d017e1efc08e87ae823f1b1c654411d84ca301205fc11d023e02fc11680dd017a257409f83bd0e9904fe227866508c902f622783ed194a310c1b18b850b7e02f40fe40bf845a047408f83c501ba113c23287150c562c8c36386c9017e02f429c8aab195a105c356838d0c8e05bc1f08b38824306c41a085c4823f047469f8aab0d8e001c6548290823b04fc3fb871b01ba13e40b8816f0242047408f42658fa61c4a09fc22d1bba04fc40a8a0310420c0c227846306c6310c363824915b504fe2278c050a7a28a43868a1307c2310c09f864084c70f6c5d54253889609463328462845b0a4400341778a9a02ec5e7414796920f4c1cd8c8d073903de06b8d8e81670bbc05940c78a9a1d1c06b80f680df061c116800708c2031c03740c5842e113c232875709461b22061c0dd15aa2532037c177028e01bc22784630d8e1b245558aa70326191c5598c79195a32d460d825102de05c42f885f3018603140848577096a14fc012849503cd05de03783d5089e05dc231424395562a9c5ff8c790a8a306a0bbc6c70d922aac5538177183602ec29b8e2b16ea28ca0f7caab154e2ffc0bb8c1b0d82094a063c0c70c1d00260048328828f280c03740d1816a14c4335804480df001c116806f167a031e06b821707be30c42a680c680df05fc3cf8147000e034403780e381c632a20a3c00702fe1e7c05a8ce91cd22e8c444820d0a32099c5658890808b0f5405a81470a62021427a80450661069e00b81ee801300240d3422d830e3aba10cc44b0ee5085622682b4818f0c1c24b8c150352031a106c5311cd2051a0f7c5890675075e05585f6834f0fdc3ad4195888e193a0acc307048501ae275806a829f117c505414787ce17020a0cd5d02b1043e069810e822f037449b406f850601ba088c11711ad04360578218815702ac0ca40cb80660dd42008696814f078c2b8406b8ad62622003c2c30282001c035801d174603b42268ca90d922acc05385d70be5029e6b4884c814735e4255406b858601ac003844f17460434076406b80d6028c1f18006814700740a082c301461e241618141014e1f04088889c814f029c301806a814721c408887b080d7001c0a082c300d6028c3df8d070a322bca051c00700d611344178bb080d70b0c0a0806b0146113466c40a382221efa035c0cb0f6d001e03580070282214c3aa801d11ea028c4918a110459028e1328007028201ac42982c30fbe113c00e8921078a2fa42328ba70d8e1b2428d88f5156617c432387df0eaa05c40b780a3013e04741428aab18f20854342411f889e118c3638aab03ad01ae003806b023e09940a7801d15aa23f208fc06b000e049422780a7003a1d3c47d8af5030e1f641e28465174e1b2428d8647156605c40b785f10146027c08f83fd170a31e41c680bf0c4101ae0038141003a2b544264007828e001c1618141003a069c035801d02820b0c0038147034e20044168ac7142207bc07641a78f7221cc61d864d0e0e153a0a3c0070586029c0a081a700d6180c0a341a78f72069c301882a83df113c37e870515562a9c3468c7918361cd423241a7889e188c55e414793fa228a003c1a7028e001c0f78141003a098c1068c3a84c7219c13641ef803a051c161814103dd069e16180ed028e098c225801d034d051e0a382658c06029a0d3cad5034d051e0a3806b003a0b0c0038147024a201c55e86fd0e0a1a34654849308e1098e47580ec828f00740a082c3028e2b544fe8878841b124c32242038b6230e2003c141003a001c101806b1129080e0888007800e0b0c0a0801d03df051c2278125034f1c84404414795aa1ec2092c125056d04461e0876c819727f444d402390c61e1444d4007814e180c55f82c301960ba40f180a7061e176c00e82e70cfa196423083150626001c0118167143a290c0f78a6f13c6069c53a402388c2083410184f313c6179c0118111067a00e47374111879605844c984331b3610c40e680351ae5008e2f385190ea62e4428982f90046051c0b48111026d051e0a381510501008e004828102a2096c0b489931b3600d44a183bd089a320a003c01d05d22d24003816700fe30d41e54007814e0074161814101960ba4189831508c2008c27984e713c6179c31f81bf0826002401b8263000e37043d8883d0ff5098e17d88cf05ee099413183b1075e391a17dc28116f9008e17481e3014e176c18782e7003a2d2433e869d14c2279c537802306d20c9a174c01d0586))) (q (ReplayFast.packedGroup 6 0x41e0558077076e020c03e80e501a602d423981bd020e398c19e812b07e631f41778db0820f01dc03e807501ca0f54055843d020e04bc32f80ff1c5504be1ea80770876048e07f83b4820f0d4421b84c71be101de07280d3016a0f54082818701ae00bc22d80770122048c083409187aa1eec4b1809082470f542398e7d0b960d442d680911be21bdc2f54107841a1842048c0b501220e7a03bc18701ca083430880d307aa02d40c3810501ae00bc1fa8b5d00ee02ac2e389930d7a1dec5bd40e581a602d41ea80ab010a00240c38105008a01da069c0b507aa0bfc0728581024604bc069839f07ce14cc1c58d8912c609e427f40d3815602d408383d5025e0934091818701a6035c07282ff02fe0cbc1968d01003221fc0a281631a7a0c3417f88b319ee13c41a54163815602d408380d3025e0cbc00c82ff07aa03940c3887f028a01dc2c0827905c104be05a83d501ca0bfc0978163007e37ca0b1c187015602d408380d301ae0f5407282ff1a02006414c817f176e39a4113830d046504be05580b5020e0f540c380770ef60e7a091c0ab016a03fc083c3d5020a05941db84031cf205b421e86cf0516398a072c0ab025e04a41db81d7020902a60428075076e100c32f4091976e1d0203bc17f012201dc1138ba301ca0f1a048c0d301ae07f40bf8331016a033405d80a901222efc11e82e90a322402054c17f066202d41ea839f0a32058c6d24091871a07f40748225062a2edc5868009020e0d04017845307da33ac0d486510ca6092c32386890cde05bc0b88091024602a431986770c26143c10981c504a909e613c849a8003000431786b5079110c60a884130a16368c6e943e7816a14c41f3839e82770df4019833c824b04ec0928878800f001c25d4185800e06120d9c0070365107e0038d6485c3001c170441d800e1dfa20bc0070e45102e0038812880b001c3fa43fd800e23b21f5c00710d10fa600387668793001c1e443e5800e1e9a1f1c00710690f86003881e87b7001c4a243cd800e25ba1e5c00713310f1e0038994878b001c4d243c1800e270a1dfc00710510ec600388a08723001c4ce438d800e26ca1b6c00712b50da600389d086c7001c4e3434d800e229a1a0c00713710cee00389d28673001c44c4335800e2212199c00710ed0cc6003888e8653001c4574327800e22b2192c0070f790c56003878c85f7001c4d642e9800e26fa173c00713810b0e00388f8856f001c40242b5800e25e2150c00713190a5e00387e28523001c4824285800e215a140c007122109de003892a84db001c48f4269800e24b2133c00711b9099600388c284c7001c45d4253800e2112128c0071195092e00388d08493001c3e84245800e2382116c0070799086e00383c68433001c41b4215800e259a0fec00712a107be003896883ab001c4e741c3800e268a0d8c00713ad0576003879682b3001c4e4414f800e209a0a3c00712fd04fe0038956827b001c48d413b800e2c444c54125800e060c4c54121823215246f8411f8bd6182a08ece51090503ae01e8ae281cb001c4478ddd1371038e003881f10260b3c40240d5800e03a406a40dd800e03a44d188ad13162b546ee8615139d03564348945022e377456a80ed1746256a068ce1f176d00be003804502fe223c4a889b908a625e4017853d180a28a4395870d122214645598c0b1cd226ca017c007008a26e44df802f000e25e406880c2805f011400389bf12f226e40618ad51366035460a802f1485030e0038dd9138101160c48045017b15543074093800e229c6da8868808b001c06e8189017a05fc0618985131621dc22883e7008a02fc0498bbd048a07bc07582428187001c0c4817f01ba038c56a89cb01862282071c00703122b5416d88d881bf001c56a89c281bb062406cc6570c1d0356223815d041a051a062c2430d1d030e041845109162b146b340bf800e261443b8ddd12dd024e2288bbd15562a9c6568c79196a306c2df84170d5a024c0fe40bd8312183204fcbdf0031017e02f858b0bba177c549406f94de03e41b48a6080c303540308a8f06ce2a1a030c36b01c900be00389111caa25e2011c5930b2a230200ec5e114dd003601780078046001c00e806115ee001c00e8023001a2cf2030c00700de0074011800d1635001e03780070186036401180070aaa02fc57b879f00c2001c04f8023048a21bc06280bd077a0f044ba88d512e502fe030811f013e1cec4048061089603640118007042e2a9c5e685fb19e61fec2d88537060e377c0ac82691aaa02fc3d840d981be027c06c879f12f5036607180610896001c06e809f00460f1467d8c8308ca146428f86c70d921b2c553864715661aa45e6816f02e217c406c811b013a162c1138ccf184e25cc19283390722127c45f84e510dd038e06e809f0ffa201c12583bd077e23543ff40dd81ba037e061800681bb027c22684630d8e2a9c0308bcd01b2001c3648647004634dc06e87b110f233ec5fd40dd80460c1c10b821481b325ac3fd8cfb12e1030e011829105fa1fcc65440bf81b2075204fc44d04a10186037822c80770e6c19c814e804701bc00382910046094c14b402380de018401180070522070c0038291095a00ec05f860308961ddc6548c4b0d922f3404f40bf800e038c13b409f813e227c43e409f90de037c445406180c2) (q (ReplayFast.packedGroup 6 0x2e8c0768ddd07b6089c03285190a6614ac2f9819b01ca1bf4408859a80cb060417e8e1300ca02ec6fc8bdb029a080a0a5c03100de06041f580e3022e1824049c3e90c06028c0f7403180de061c005818101c600c430180dd1b720ccc56a83b117463864049403180de06040718187001600c46dc85ef01ba04ae3288ab30c86001c2f841259566191c6c08ac70c860da2018c12b00620ca2032c919029a01e40e782cb058a082c03285850bce130421385d480df06046ed806e81c7061c069c00d001502fe1688332816b061c00540378bb618340c0803180160034018833305a60cd2018c00b001a00c420e80a3079900c66ff800b018202ec2ed800d0c1200c460886fc80632b1c08b8d8f017d002e018800b043200dc19280b5056e105c051cdd9014502d605a840b006e1e7419240b5801600dc19282a50432105c0d98d79016a2ff201bc18100631834005c1c3030200dc205800b03860f8401880d3059e0ada069c0e304920bfc069840503522ee4504896081c70b541f040d387c2037409287a08063070c005803707c2102c07182d5049213dc3b281a917c2069c5a289ab0a3217cc37e8aa7006100de069800b03860f8409286bf056e05241848e190bf616c416482ef143e1dec01b40d38302070a005c00b01a61012005c1c3024a002c06e81810f420f82069c0d31a6e070a069c40b038606041f083110d1e019c5538bcd08e1002e0e180d303020f840a5800b0492075423881e70bea08262d88a9e83cf079c12441d591be079a0a5c1c301a606041f0840b01c60b54124814b1ad611c20a5c30b0806052c5948373058d034e0e18181080a0a5c108812507c2034c20580310e1a1c3c38886730cf219bc15582a9054e07543e682b880632f3401880ec83ab093c2ff41c3864a105c0ea84051a22070c06e41d5831a0c940ea860301ba08246ed8521052d07560c6840b0c060c9406e83050c321bf46ed8abd052d070e5148668836306c40c58006836325f455c8006824b1144033847081bb075402480dd0362070c174800d059e049206ec0dd067606040d881c31bba0c9a0eac1870429037606e81d5042b0ba40bf83270362070c15781d704ed07560c380dd80920034024806701ba06c610a8ac9031a0854174823f024a2b5416e824703aa37940d84215830e01241818ac9064e08fc09283e5049a08546ef8ddb0c8a30ec13b424d8bde030438586511b6e2acc29f85410be617c424a8b650b220c6a123c04505d108fe0068049030e0ba413a823f064e2ab45508cad196a04e42d886a105da350a11fc00d02fe012211ecdd1074507d6033818c83bf00340fa41759d1e05d40ef89f2847711dc57e421385be0ca2106ca790ab229ea011c02311b616644634209848e17ca0f5c4e30e39072e2368df082b7001c6a740f38a5a30640cb403785ee09ec11d823f006e11ea035c1171b020db2033c18303021834018c1810306183c0c18031001a052c61480670612136c2e78dd31bca096c44b80db01c20e9c27b815301222da403f806080cf072c0c18031001a052c0c08a3f012201ac1e981f502b607ac030806701e507ae2f3856f132616f2079c3d30bd616c42a3839f062202743478693154e18ec2fc87cd01e5056e0c08183006200341e9806b185228fc0bf814b08ba2edc5b4833d09d617ac0ad8dbd03d507d615a8ad5071907ae0448cc51845056e0b485a115f2082420f406b830600c4006814b08ba178c4c982391c8212942de4031830605fc01881cb077d00c60c1817f1852056c0c083e115aa0adc73a8b431462100c0a58169053e0bc4035803109120bcc1768b0880d701ac2f5415b83020f84202814b009214f4188868f154e19b42fc85b10866056c57682b10815079e16d82b683bf0d7c4fb417586d605d20ebc18900ed07160c48048811b128466a404980921efc0c183e280930124410818b07c5012639483111ce634343478691092a2aac553864702e205bc01284550bf6306c6568c79096a15dc2848049021202340f3415382a6383c00c413584ea1a3c09a869082f70f5c0bd41a184d2068415041bd878a0b44150419995e634220b6c3d1088a07d46424163801e197c39b414588e611f2097c603044e0f8409781450612052450f80db091203840cc8169005a369a0a2c33118f21944323861a825f02ec50f8331018207f410b8307185d04762e4838e80df061c192800d06660bf456a8ad307621c340378335179a2e8c1a6406f864a00341998ad507620bf45698639025e0c9c10b8305023a01bc299852b0dca14a46e3801e80df0c9410b823f047637bc579809d173a0ce41e1806e825f0c9430181eb065202743ac800d0665047617e827d042e38c408e412b85fa0ccc0838603064e048e56a83b11bca024c3868aa70c8e2acc70681710be61544339410786520ccc56a8dd90c2a0ec2072c5eb168e13cc37140df8c3e09ca069c3110d1e1a4433687e1193d02d6386871317b6191c559865517a20eea055c31505ce030c051409181be051a03bc0ab00ee01f41db809104fe02d435e8167184902d60558077012202d4072820d00fa020c0698477037a041c03a847f07aa0d540914107876e0fe403a808308fe11dc280807d0876116c731833d044e04ac0ef86cd081e099c128858b0831024607280b507aa041c4b1899f0121) (ReplayFast.packedGroup 6 0x1a61e18068824b0d9c034412386ca01a208ac36100d1044e1af806882230d7403440fd86b601a2079c35900d100ee223803a807f00fc54540f18612054a073c3d913a9034622d80f2808b0c3c02240c787be031a04cc0fb0965024e250813a811f00f40e3833c80cb019408b403f9472106c549402189820e4a000c03f01a20dc400084af09a2313c010810500c6389437f83990126023c1d58b6080430004010800b193602640738b4d09a212bc073801f0042002c22c803f088a026400080631c4a067c30385690c023244120848d0b4e02741fc805f12321fe4411812d0fcd039e010800b08b212bc22280d10002134462784850a221104047819881330004010803f01a20dc4257809909a2313c0318399020a1d74005801908b20ddc1fc84c919350266257803f09a2313c07381bf01fa111422c809902d207342688c4f02d211640e34099895e00fc71280d118c600840e4809901ce06fc07e84450306018c07840fd8042041a073c4af007e13446278c6301a2008471280010392026412f825906e2018c147816901fa05fc0828349072e039a07ec063001611140c180f18692039e1d58e3d02bd035e1fc852881330dc42ba80c9038a0372049c0c90245000600084af007e0084130809304ae145c2688099003d032653581250419026624180d707f209040054093800200fc25784d1189e0e54369808f090500060688349095e00fc7128c6301a20084064800109a2313c03186d3012603340898018812700fc2578e2518c60344010812b00021b4c1d780f10a3202ec031819f01ce005c04c80db0b060fec2bf85870bd6017c04987c10ff2208c6db822f0a7a1f9c687804881cf039c00540f1895e00fc7128c6301a20084095800109a2018c3698d8b012a03f400c8135156d00061b8835703c613446278445072a0ebc00040c9804200fc068837106ae318c0f184af09a2313c71280c9022a0ebc0888241072a00062ba80dd14d6000409f40c9807e2bb407882bb03c204e401080d106e2018c712819f0032025404c8e45027a2d2418b82950bd6017c06483a10a32304c3f387f9045e208a0a3c42308520dda064c0bb088a0e54005826903de032410883290f2605ca09ec09504660e8422280cd001504ae19580d081e3097415f8aec804303c45a4800d048212bc2688c4f0042023e08a8112804312bc01f84d1189e03441b8812b0566018c00c80db095e00fc2688c4f01a20dc409582b300c6006404c874901e22d24006844508b20a0c1958c6301d20d5c0f18e25011e1024149828f04ba2bb415282c1075e017c172867f0d061ad4318813d0b5e008409fc9e513d2156c4f5413d8436299a047c28302d2108c2c183fb02be0d1402f8485054a0b94047867f0d02155435a86dd043611bc53440f1807e034425784d1189e0dc409582b31c4a04f404c80f1087a10fc3a485310a56258c11a85a70afe161c17c81bb023d04f62688c4f06e20acc0318019026a03c61b882b3075e343c1d6824106ee03740928a6b0b5e03c44f4412b81d200fc2688063095e04ac04a8019072e33fc369813587f20ebc406412b81a20dc425784d1189e03ba092ca6b0ab6157453f41238aea326c06e4111822a1b4a030c061071601a2086c50b1ba5041e03b800a8207019c22f869481f339240cb40e58206065a071c1a1048902c60588d2681ab0e240ba8068817b0e140b5806881270c4c523406f80ee034a034c06f00d20bec04981831111024e034806f16220bea037c18b030e024c0a7806f014f333406e406f8316060419c8187030a057430180a300dd024e018813c81230f440b683a102c6326a034c3110d222ea40348093153a053a034c093030a0b74037814f001a02f403480a706c6173c6d98090814f024c053814f001a11440488e750126061470c85fd0a6e17ec2d882dd00de04f406e80bd00d22d1c2f5856f09be13ac671801e817b024c1678184814f0c3c05e40938126037403b86f90279024e049806f062222c434886430781024e04980a700d205fc19c80bf826a0c42053c17f06720abc0eb813c8127051c04982cf00d1024e1878147197a302c1e08de5008901be0ac806f16222272037c18302b101b6088830080d72edc036406980d2263c0c583ca80d30c4466483ca80cb019456a836c80cb0a0c1878ba3008a063202dc05b07d60fa4051405b83020b740fe403180de061c02d8037030200c4071800b037a180c06e8065066a36e41ed4065830e002c071818100b6035401881870016038c0c0805b006e06f430180dd1b7202fa02dc06f0302061c01880e305fa016c199806501ba048c10940658c06041a02dc05b0c06038c0c3800b00ca04ac2f740658126045a02dc187060600c40f180e3001603746dc805b0a6e019409f806909aa0f0c053806b088e2e8c07680e50c6e1bac07c8565013a146411e40e597fe2f1c1a182bd05760c82053c1170c8a19243268bff0cc61c1c0e081f9051217c2032c187001636e407180310302078c1e782430c8a01ac5938da1191d016e06e8db91b6e306c05d870d0c8e01ac113810d00ca04fc3a183cf15e60cac053805b1bee17a4503406589aa158a018c1810062038c13281870016094c0328db90bde03743288603024901966ed82628063038c0c38181062601bc018811707d6052c56a836d088e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c07f800d001603dc03b83df0356043c57d863d0a5e116c0238b9b007613ac5d1833d007a17a414f841e8077003400583df01ca032201bc60f001a002c07b807707be06ac0878afb0c7a14bc22d8037075e00ec02380d9020900ee1d7800d0016107c20180a90dfe026c6948167159d00de1ef845b1a82391c06680d10ad6035403e80fb0d7a1d24217400999020334004403182c6003601d8181014e016c0528031001a00dc05183d3015a290c0c780e300ce19146ef8242815b03a40dc8a0517822e640db8b791939028e05180a7814a180c01d405b814a00ec301805b015a0294073800680b703a407680a7007602b41818031001a380402d80c113f21c2c13440a7814e028a056c0a7006f029401d8031001a03a401b8329054209a41e28c3b08aa09c4322862711ee0bac555805b041e05dc63c40a7830200ea051c031050a00340a4833280cf00c400680a301c100c6018803b80760294074865701e100ee570803b078e029407480f100ce03b45e6870d156617cc28c8102814b037430780a5050600c40c080a71b7203a456a8ccd04da0ff45d180ed1bba0a446ef8e010c8a1bf44c18d911485029e06e8ccd0509029600680a5056a00c405382c2814b0c3c30740a1812a2baa035c38d07ba18044db80a100d625342a68d0b071a2a9c0a98bef136102860c4838c80d70e3440d85ef0caa01ac38989b507ba02844db845517de2ff44d88991152e0052050c601071901ae32a87131839010e1fb831e806b15b400a4003802a02140a88169023606246cc8002802b001c1e88151002a38140038151002a2da4582401582a200545ef83530b9e37c450a8065029d0056003803502a2029413a8015015a104c2e78c6f0166010c0358167014217a42e840ad98c2001a00ac0a502a2005400380ad07ee00641fa80350c0205040698167025e010c34b80b308420572069c275000e00d40a880d501421084059806a802b001c05285d304ea02b41fb8019006a062c00a845b02a2022408681690c16034c03080650a06072c21080b281a703ac36d8bb7012a189464d8bd90d890296056843d006a116c0e6800707ea00540a880d304b6104c2e7860102d2022426e8c2b0bd6032c2d68475014a2dda069c035036220c2056c00708d62d7201acdb302a2001c2218427164100560c4800782a2005400381f500ea020c01a8167020203fc0ab83b70d6e026c17a81d8806b07d417b827b076e02b46094007830e0c0c00a845b02a2034c0038de504b6104c2e78e1d124a264c0d2860301ba00d42f582391ca60e6c1d28dbe806b157c26e81ff005a31cc6b9400780162e8c0034003830e056c00182e7181a0e3200ac035002a116c0a8815502d2071c023415589da001c0054035802a05446f285cf186605a401a80d3026e2da4023403582a2173c12d8353124a104c6f2801508b6061c3078c1703ba13dc1b985eb0d2e018200ac15102aa37942e78c33132600540c383df0c1d00560b4811b01a604dc5b480350746146400a415587a618220a4cd7f06510506032856f044207aa097c18902ce300c14f82ed188239b2021c275008605446348b83031210c46208e6b0595010e021845702a204cc1f7840f17ce31a406586fa8223094c2928250821714a46fa40a594c229bc0ae8123074e299a01dc1810c1a0604052810b02fe183c01d812e814b34dc085817f0016183c08880a50cae0a02088c149061205c432286470cda1a4418881fd0a2a0a02085c16301d20604078c0f101a6063408582b5079a0c443478aa700ce2f34076410b8016077c0788ad5059e0e42078c0d30016042c07882b5153a00ec161410b871a2a7401d826c81e3360432386910622077c00540e198760b0a003c00d000e20c2032c065017e18d206dc445074103661cb8716819315d406480dc817f02fc236849d09421bd405fc4ef09e61822058ca8513ea044454440a188da0182037cb99176602c45c640658ad61412021c4450085011e5308a67024a279a021c0d302a213b42e78992804b00ec03780d307be15540068283054a009405f8284804b2ef40c98aa7062239cc6868691092a1474323816f02e20094115822914861a1408585790ce2199c316869b0d661ac4135822d0972297c5268b9b03f600040f189e5008e298a001c0d3001a0a0c02186f9177a03740018d6e808701bc01d8bbd050a034c5558aa708cd000e1ef8193054a191c559816f02e217c42f9811b004a028411582290b16055c52186850d56042c2bc86710cce1a6c359800304d608b40218a5f161a12bc06681548077019401d806f82fe034a01dc06702fe03b430783d30a62287c06d80e1007639cc54f80070b6238d4078876502810196083806f01b20c443478d39155617bc03240d986662b5406c813c813302640a641278be62f4428c838d044e065206fc647156619cc0b781710be22f44012810b024e163406f416b81aa0004030416382fe002a0afc46d01a905765378a6101fa29920acc4011c6d054e22b8aab03a231e20a7c05101a9035e241824101ae18120a6c399029715bc0304117805a331205cc21d042e02e202dc1ef00b6045a09fce11074104e609c8a8c827b04fc09e888a827f062c1d8413d95720ec2062c0c5062104ee1738bef068104e62408a94826b0d5c26b412d86ae1362095c3570631) (q (ReplayFast.packedGroup 6 0x2be410381e901de025a023c03d012a009c02340958ada025204bc7d50f8e0b5c3e44095804e08c2047cbc9130d022e0458057004e101c14582cd0bd600c4200408b80de009c03cc0ed013e14dc2288bf7011901b61f8857d16e101560188553013d013e01280370735004603b80a900720cf423b847300220fea026c031011d012e537812314c1010e0198045008300b4012809b07360144536849d015500ce058803313e203cc4f94035897e027a019c0b1022a0494541402780de059c0b2806d006a014c05a804100860fd40258033012a0dec3a18023009a292452b831d144205e401382a504b6080471b8a8c809b2e6c05780bc806700d4037806d00a600cc027841502ce059401a806f00da014c05a80930096015450c837b004629745158a5b14b2123c02684b10aba01e409586a50dbe04d416c812c80ab0594037806d006a014c02083f5086602d404980430066059c20a849900aa05e40448019054a096c0458e37053e030451c8a231496013408480968183030450b8a2503e60a2466040c1896201e45138a3d004e080203cc04d00f1025e5b1818f004e1e4204ac03500de01b4029807f8066013e662809a809701bc036803502ca059c027804a80a700cc02b83750111012e0198075082a012c044805300ae024c34b8a3514422a2c32d8a8c80970dd418e8a3500962882027c03502ca105419f804f097a02d4049807f147207b404a837b0256008c51b86a514761b7c247855d0259025651c8113006e28da03fc03502ca0cfc05a8093097a013c0b38415068e0ab40e086a30d4e0a8c3308143032204240d6407982122d4c095406d80da00d601b803480db00dc03c807f02ca008c036804100861d2400c8095013501b60128075161601b402d8b5d0196108408f406d810e005403c807f02ce011402d807500ce00f45d18023006a0cf45db86970a0e0a7c0d283f70e92006404b80af00da024c5bc830c806b008c041402b85ca19f432c802b0346286a002c0c3155200d403a80c1018a0114037802300ea10b41fa80050f36031c02c8076818f042c00240c18982030408c40c58ad637c2060c075084a0302061c03500ea058421984c1023100d601a860a81830094220400587520012056c02d0011008e01185190be61cac37e85370159008e02d8023008a01bc3bd801b80362242042c0a30f6900ee18880850d1d008e012803b018205947268023188a0054060816500ea172c2668120804703040b2816700ea00cc253802500ce15bc0618399180210d42988087086634a407c8699099e0a7c366802314e9030e05a8daf099a313a060c075029603042b780d501860fbc1bb40c39802051c5b440c18ade388a05fca6514ce03cc53040a181422a145418113150d02860508a8901fa2a3a050c0f302462a2a001c0a10005010e0218002817b036c00140b59642000a056c153000502ae06b80028123024400140a98482000a053c16d000502960bd800281472c44001409f8c0a000a04dc737000502366858002810b346400140838dea000a03ecc9b000501de642800280eb115c001406f8312000a033c60100050176303800280b7062c00140458306000a01ec3dd000500de2368002806311a40014025888a000a00dc01b005e009200dc0030aaa0f4422c84451ab6006c6858ba3154e04f43058ad510de28c412080310a6e14a42fc85a3011900c600183d108b20ecc64d842316d2120a017cba900050096001844510c214f42aa870d0dda36d460285f901da11242d883d1004a00bc02e83491656152c02c8e471c7e04fc4b186f702ca0d3a017c003088a1ed403486ef0ac2356c4288519190a02dc057809e804b1554305401b800611141ce8a090de9003629a800b893a12942f54009960a000a003c15f0005001628280bf09f9000e003860f001a002c03b802f00060094004800d00160f7c00d800507fe2e6c27a8bb3008d00165cd8343006202f45d2800518c900c65998b8c803700bc52181f314de00940048031068600340058a43005e07c400183df09ea006c02d89e48063290c01781e503e21b3400d89e0805f001c01280370012003400583df0062092c0628252803700240038025005e000c01b84df0f9e179c2f4801a805f00240038025001a00dc001800b1ba600ba012c025001a03dc0054025801a002c001802507be06bc0634025801200340058439001a002c001802503a60c1c1ef829b03b61e8c1db86ff18d90096006874700150026001800d007a002a001c003000e00da001c00d016a000a003c00d0169000e001800d05ce00c4198800b07be001c05582b504ea2d3c6ef86fd024d001e0128003050207f410882e7054a001c1a0813b0186037c3864007801a002c0048006804b0034083400380060c3c0068037001600940224003861e00dc00680030015016e4f3811514c900f61ef8083007900ee22d80f8806f1834307800d00160f7c01d8037007b38e460a84f702d500de01d800d00160f7c01b84391b5200f4756803104a609446ee8266807b003400583df00ee00ec5cd826f008d00ee006800b010610e403a808500fa00dc03b802f0bda00ec2ce806f053e346c094836f0b1100ee006800b08720f7c6d48031007611cc26f80c90a322e3436681110be500ee1aa86c3171e03ec4ee839c806f0034005860f006e) (ReplayFast.packedGroup 5 0xa401a816500de009c076832114de15742ad803114e229cc2538511098e16e2015c8471b0a02ec04d4003806a0ef4014802b005a000a015c02900de022402b815c8007000c521801d809e319c004400382ce00d41de807b003a00943b08411081a0fc421f8c47003212940018237077100760b2805b003a00ac16582b1119200ec41f402b833e059c02d804f00121a6404e829f050e192c45f401d833e00940148035077a0e04013816500de059c02d8ae700620d0c152804f00120c1c05c80430d320a1c53a801d00560a7c45f8a9d0f89010e05987a3162e378a014c029006a011c0214035806e299a014c37f14ce00a401a404780de003c023402980de003c014804786fa024c2508b0b01162e8c56c80ed02ca0c82014c06f0052009c076402980860de40438a61001e05945168321021217940148a7480870ef405f803d804e1b6201ac167143900b6030838100f602040f18a6f07fe07cc2688a43173e12a40274015902e01a44d340118d82026c130809e801f019c0088035001e016c1ec8015008a00b446a832300d500b619188d51115004601a805b002a00b401e8c3b02e2245404e8010807b016c0228893002a00b43228aab1a8e33ac4aa80bb0a9a01f201ac03d062200d4347403d808a0054016855508a2358c39f803d06222a7c1128d0d1ce61a3c2df85bb092a2a9c07a85fc807b2a7442d4035954e2aac0188b50802b005403780ec805b01bc007804507b2114405180670f822fbc2db870d0d76023a007c03d00ce003a008c53100ed003e0168011008600c400a86c100de03b40078025008a324437385190a4e14c42b7820b040a169c14580cb00be00d453b88b71a0e17cc42d85251211010e0078025192215a404f403584ea04cc14e8165070d00b6008803500de01fc01a802d01a900d603780150d8201cc029804514a201bc029803500e6010c05188488087017c36d803102d20b8c23f8158806b10ac11d804d02d100b601a807080230024007c00f00aa01bc00a800f008602840768011005a019c34b833d176e11dc23985d502ca059c09c829f0361010e008802d001e01bc02382230085011e0088067002a01740b3804680bb00440b2800f00de005419080ec80ab00c445c404780da2c0a008c015001e0354033806500a9003e00a8011004a01bc007865f0122026403e4011808a01bc00a8531016e020c0188011019e2c1a00ac075012a011c01280271746005402e8039015e025e1118d5b000e0d4c00c405d807a008c0128c90802b011c04a803d00ce2e8c0138025004600546488bb700ea017401e806f02fa00e45b0800f0446001c2118bd90772))) (q (q (ReplayFast.packedGroup 4 0x1e8434885b10b861ebc55987b3036a268200ec03b002b016c03780450109004e007806f0092004c29e80a30f5d004e2288700800b016c0024009806e1b9a003c06f1b05000e00f8963043d000600081e30006003c5ad802b1a91000600081e3003a1b340f1801d009e000c00084c30ade31cc1bc8eac8007027c04d8037004a078c00183a10dce002400380d50dae0cbc05586f6800f01bc01b802503c6000c1d0802301da0024373809f013601445ca81650026001c01f4003806e0114037809f0136000c00a811700823532001c037008a01bc04d8039000603546628051065a02ac536400380de026c0be8039008a003c04f8031094212fc0108501051a02a40558b31158201641fd400183c600a4000800316b6019c039400383c60004001802915ce0d0c1838063006e0094027839d093a02a40a6802114fa008c3d185e9005a143409880b70f5100b62b383af17e5000e01e80288003078c000800303ed00ae0378052800300a4000801c8053026c5c4809e802b0e0c01940078006134c0034003802a021c0378027000600d41de8029005a014c0378078802b00d4014804b0116003c037802714de044c53282cd0d82059458e82b105960052001c045005602b4001402b80de016c0078053004e03b4021802b11a5010e0378053004a) (ReplayFast.packedGroup 3 0x12003c005174601bc2388045002a004c008800700de1144051802f0e1a2f342fe87b30a6e389a003c06f002a11c401280910412003c01881450ea600dc005800d0a522dcc61683b8800b0014022801d000e00c401b8025004e008c0278077016e02bc00b80a5012d005e0378acc800f00c40378037004a009c011804f00ee029c0038039076a005c2208137084605a2002c03100de003c00e8005006e005418780250046013c03b80a700720ed4640899b0446109c08f4005806e009c201802300ee02dc057801917be0d4c06a85e700090076022806f08e2007409e806f002a00043d5800f00de11440248311153e)) (q (ReplayFast.packedGroup 2 0x2242000c05b0146224c002806f199a214400380ed08a200dc000809d016e02bc0b88c990c8a14645538c050cba218455d819d10de17242e68ad5027a0cdc0014001800a01bc0768451004a33344288001011a00244208aa7180a1974430811d0a5238a2003c06f001e006a002c00f002a0c3c30580070ebe) (ReplayFast.packedGroup 1 0xb6000c2ed80450001000e007860a800300040178d6e8003016c00780010146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22935 : (runProg 6 (evenMask 217) (s22935,get4 s22935 0) p22935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h62 h63 h64 h76 h80 h88 h92 h102 h103 h108 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s22935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z1031,Z1031⟩,Z2170,(R u128 Z3307 128)⟩,⟨⟨(R u76 Z182 76),Z5251,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1304,(R (R Z7683 u24 24) u88 88),Z1304,Z1304⟩,(R u113 Z2513 113),Z3585⟩,⟨⟨(R u80 Z390 80),Z5444,(R u80 Z390 80),(R u80 Z390 80)⟩,(R (R Z1552 u78 78) u126 126),Z2677,Z3875⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5613,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R Z1865 u108 108),(R u113 Z2928 113),Z4495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R (R Z7258 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2229,Z3327⟩,⟨⟨(R u14 Z255 14),Z5293,(R u14 Z255 14),(R u14 Z255 14)⟩,Z1358,(R u113 Z2551 113),Z3642⟩,⟨⟨(R u14 Z476 14),Z5490,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u113 (R u65 Z1701 65) 113),(R u62 Z2749 62),Z4025⟩,⟨⟨Z894,Z5694,Z894,Z894⟩,(R u102 (R Z1974 u101 101) 102),Z2986,Z4675⟩⟩,⟨⟨⟨Z87,Z5197,Z87,Z87⟩,⟨Z1146,(R (R Z7504 u24 24) u88 88),Z1146,Z1146⟩,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),Z3424⟩,⟨⟨Z308,Z5345,Z308,Z308⟩,Z1404,(R u113 Z2603 113),Z3739⟩,⟨⟨Z531,Z5525,Z531,Z531⟩,Z1773,(R u63 Z2805 63),Z4254⟩,⟨⟨Z936,Z5744,Z936,Z936⟩,Z2048,(R u63 Z3017 63),Z4781⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5224,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),Z1193,Z1193⟩,Z2435,Z3506⟩,⟨⟨(R u103 Z344 103),Z5409,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u28 Z1431 28),Z2660,Z3813⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5572,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1825,(R (R Z2864 u24 24) u64 64),Z4352⟩,⟨⟨Z988,(R (R Z6806 u24 24) u88 88),Z988,Z988⟩,(R u102 Z2067 102),(R u28 Z3067 28),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u92 92),(R (R Z7095 u24 24) u88 88),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2182,(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩,⟨⟨Z190,Z5258,Z190,Z190⟩,⟨(R u28 Z1322 28),(R (R Z7769 u44 44) u108 108),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u113 Z2517 113),Z3595⟩,⟨⟨(R u1 Z408 1),Z5451,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1591 93),(R u49 Z2682 49),Z3880⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5640,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,(R Z1869 u108 108),(R Z2942 u125 125),Z4526⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z7320 u24 24) u88 88),Z1105,Z1105⟩,Z2233,Z3339⟩,⟨⟨(R Z270 u38 38),Z5299,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u28 Z1363 28),(R u113 Z2555 113),Z3656⟩,⟨⟨(R u76 Z488 76),Z5496,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1737 u38 38),Z2764,Z4033⟩,⟨⟨Z920,Z5710,Z920,Z920⟩,(R u103 Z2013 103),(R Z2993 u126 126),Z4700⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5205,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1164,(R (R Z7532 u44 44) u108 108),Z1164,Z1164⟩,Z2382,Z3455⟩,⟨⟨Z328,Z5352,Z328,Z328⟩,(R Z1409 u92 92),(R u113 Z2613 113),Z3759⟩,⟨⟨(R u76 Z544 76),Z5529,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u103 Z1796 103),(R u103 Z2819 103),Z4294⟩,⟨⟨Z967,Z5780,Z967,Z967⟩,(R (R Z2052 u38 38) u39 39),Z3029,Z4788⟩⟩,⟨⟨⟨Z160,Z5230,Z160,Z160⟩,⟨(R Z1198 u88 88),(R (R Z7661 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u128 (R u80 Z2471 80) 128),Z3525⟩,⟨⟨Z353,Z5424,Z353,Z353⟩,(R u29 Z1477 29),Z2664,Z3824⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5578,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1834,(R u128 Z2868 128),Z4403⟩,⟨⟨Z993,(R (R Z6823 u24 24) u88 88),Z993,Z993⟩,Z2075,(R u128 Z3089 128),Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z7116 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2186 u108 108),(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R u1 Z201 1),Z5264,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1342,(R (R Z7820 u44 44) u108 108),Z1342,Z1342⟩,(R u49 Z2525 49),Z3615⟩,⟨⟨(R u65 Z440 65),Z5459,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R u113 Z2708 113),Z3884⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u102 Z1965 102),(R u62 Z2953 62),Z4535⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4890,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z7339 u24 24) u88 88),Z1127,Z1127⟩,(R Z2238 u108 108),Z3357⟩,⟨⟨Z285,Z5317,Z285,Z285⟩,(R u28 Z1370 28),(R u49 Z2578 49),Z3670⟩,⟨⟨(R u76 Z500 76),Z5510,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1752,(R u102 Z2776 102),Z4197⟩,⟨⟨Z924,Z5732,Z924,Z924⟩,(R u103 Z2023 103),Z2999,Z4771⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5211,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R Z7572 u24 24) u88 88),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u63 (R u45 Z2394 45) 63),Z3462⟩,⟨⟨Z332,Z5368,Z332,Z332⟩,(R u28 Z1415 28),(R u113 Z2617 113),Z3764⟩,⟨⟨(R u76 Z548 76),Z5537,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u103 Z1808 103),(R u103 Z2832 103),Z4325⟩,⟨⟨Z971,Z5844,Z971,Z971⟩,(R u103 (R u102 Z2058 102) 103),Z3041,Z4794⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5237,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2505 49),Z3553⟩,⟨⟨Z366,Z5428,Z366,Z366⟩,(R u93 Z1486 93),Z2668,Z3830⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5594,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,Z1845,(R u128 Z2880 128),Z4426⟩,⟨⟨(R u28 Z1003 28),(R (R Z6841 u44 44) u108 108),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u109 Z2115 109),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R Z7220 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2208,Z3321⟩,⟨⟨(R u65 Z232 65),Z5272,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1354 u92 92),(R u49 Z2531 49),Z3620⟩,⟨⟨(R Z455 u77 77),Z5467,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u49 (R u1 Z1675 1) 49),Z2734,Z3989⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u102 Z1969 102),(R u62 Z2965 62),Z4572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5193,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z7377 u44 44) u108 108),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3393⟩,⟨⟨(R Z294 u78 78),Z5330,(R Z294 u78 78),(R Z294 u78 78)⟩,(R Z1386 u31 31),(R u49 Z2588 49),Z3716⟩,⟨⟨Z512,Z5517,Z512,Z512⟩,(R u102 Z1756 102),(R u63 Z2789 63),Z4235⟩,⟨⟨Z931,Z5738,Z931,Z931⟩,(R u103 (R Z2027 u101 101) 103),(R u63 Z3006 63),Z4777⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5218,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,(R (R Z7605 u44 44) u108 108),Z1187,Z1187⟩,(R u109 (R u103 Z2410 103) 109),Z3489⟩,⟨⟨Z340,Z5398,Z340,Z340⟩,(R u28 Z1422 28),Z2651,Z3773⟩,⟨⟨Z555,Z5547,Z555,Z555⟩,Z1819,Z2843,Z4345⟩,⟨⟨Z983,(R (R Z6719 u24 24) u88 88),Z983,Z983⟩,(R u103 Z2062 103),(R Z3051 u127 127),Z4800⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5243,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1287 93),(R (R Z7673 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2509 113),Z3575⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5438,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z2673,Z3866⟩,⟨⟨(R u80 Z755 80),Z5603,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1854,(R u49 Z2902 49),Z4451⟩,⟨⟨(R Z1012 u24 24),(R (R Z6889 u24 24) u88 88),(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u109 Z2128 109),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z6976 u24 24) u88 88),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2171,(R u128 Z3308 128)⟩,⟨⟨(R u76 Z184 76),Z5252,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1307,(R (R Z7734 u44 44) u108 108),Z1307,Z1307⟩,(R u113 Z2514 113),Z3586⟩,⟨⟨Z392,Z5447,Z392,Z392⟩,(R u93 Z1580 93),Z2678,Z3877⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5633,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R Z1866 u108 108),(R u113 Z2933 113),Z4496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4856,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R (R Z7272 u44 44) u108 108),Z1091,Z1091⟩,Z2230,Z3331⟩,⟨⟨(R u14 Z258 14),Z5294,(R u14 Z258 14),(R u14 Z258 14)⟩,(R Z1359 u92 92),(R u113 Z2552 113),Z3647⟩,⟨⟨(R u14 Z477 14),Z5491,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u113 (R u65 Z1705 65) 113),(R u62 Z2752 62),Z4029⟩,⟨⟨Z904,Z5698,Z904,Z904⟩,(R u102 (R Z1975 u101 101) 102),Z2987,Z4677⟩⟩,⟨⟨⟨Z88,Z5198,Z88,Z88⟩,⟨(R Z1147 u88 88),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2356 109),Z3427⟩,⟨⟨Z314,Z5347,Z314,Z314⟩,Z1406,(R u113 Z2604 113),Z3741⟩,⟨⟨(R Z536 u12 12),Z5526,(R Z536 u12 12),(R Z536 u12 12)⟩,(R Z1788 u39 39),(R Z2810 u39 39),Z4270⟩,⟨⟨Z941,Z5769,Z941,Z941⟩,Z2049,(R u63 Z3018 63),Z4785⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5225,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R (R Z7652 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3512⟩,⟨⟨(R u103 Z345 103),Z5418,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u28 (R Z1434 u12 12) 28),Z2661,Z3817⟩,⟨⟨(R u76 Z593 76),Z5573,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1828,(R (R Z2865 u24 24) u64 64),Z4377⟩,⟨⟨Z989,Z6810,Z989,Z989⟩,(R u102 Z2068 102),(R u128 Z3079 128),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4838,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z7110 u24 24) u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R Z2183 u108 108),(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩,⟨⟨Z194,Z5261,Z194,Z194⟩,⟨(R u28 Z1323 28),(R (R Z7776 u44 44) u108 108),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u113 Z2519 113),Z3596⟩,⟨⟨(R u1 Z414 1),Z5454,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u93 Z1593 93),(R u49 Z2687 49),Z3881⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5643,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R Z1870 u108 108),Z2946,Z4529⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z7325 u44 44) u108 108),Z1114,Z1114⟩,Z2235,Z3341⟩,⟨⟨Z276,Z5300,Z276,Z276⟩,(R u28 Z1364 28),(R u113 Z2556 113),Z3661⟩,⟨⟨(R u76 Z489 76),Z5499,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u102 Z1749 102),(R u102 Z2770 102),Z4036⟩,⟨⟨Z921,Z5711,Z921,Z921⟩,(R u103 Z2020 103),(R Z2995 u126 126),Z4768⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5208,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R (R Z7546 u44 44) u108 108),Z1167,Z1167⟩,(R u45 Z2383 45),Z3456⟩,⟨⟨Z329,Z5358,Z329,Z329⟩,(R Z1410 u92 92),(R u113 Z2614 113),Z3761⟩,⟨⟨(R u76 Z545 76),Z5532,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u103 Z1797 103),Z2820,Z4296⟩,⟨⟨Z968,Z5838,Z968,Z968⟩,(R (R Z2053 u38 38) u39 39),Z3033,Z4789⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5231,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1199 u88 88),(R (R Z7662 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u128 (R u80 Z2477 80) 128),Z3531⟩,⟨⟨Z354,Z5425,Z354,Z354⟩,(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),Z2665,Z3826⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5587,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,Z1837,(R u128 Z2871 128),Z4404⟩,⟨⟨(R u28 Z997 28),(R (R Z6825 u24 24) u88 88),(R u28 Z997 28),(R u28 Z997 28)⟩,Z2083,(R (R Z3102 u92 92) u108 108),Z4814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4844,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R (R Z7152 u44 44) u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R Z2188 u108 108),Z3317⟩,⟨⟨(R u1 Z207 1),Z5265,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1350,(R (R Z7821 u44 44) u108 108),Z1350,Z1350⟩,(R u49 Z2526 49),Z3617⟩,⟨⟨(R u65 Z441 65),Z5460,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u128 (R u80 Z1642 80) 128),(R u113 Z2714 113),Z3885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5657,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u102 Z1966 102),(R u62 Z2958 62),Z4536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4891,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z7341 u24 24) u88 88),Z1128,Z1128⟩,(R Z2239 u108 108),Z3372⟩,⟨⟨(R u102 Z286 102),Z5322,(R u102 Z286 102),(R u102 Z286 102)⟩,Z1374,(R u49 Z2579 49),Z3689⟩,⟨⟨(R u76 Z501 76),Z5514,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1753,(R u102 Z2779 102),Z4210⟩,⟨⟨Z926,Z5733,Z926,Z926⟩,(R u103 (R Z2024 u101 101) 103),(R u63 Z3000 63),Z4772⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5215,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1173 u24 24) u31 31),(R (R Z7575 u24 24) u88 88),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,(R u45 Z2395 45),Z3464⟩,⟨⟨(R u103 Z333 103),Z5369,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u28 Z1417 28),Z2628,Z3767⟩,⟨⟨Z550,Z5538,Z550,Z550⟩,(R u103 Z1809 103),(R Z2835 u127 127),Z4326⟩,⟨⟨Z979,Z5853,Z979,Z979⟩,(R u103 (R u102 Z2059 102) 103),Z3045,Z4795⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5240,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1278,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),Z1278,Z1278⟩,(R u113 Z2506 113),Z3559⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5432,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u93 Z1489 93),Z2669,Z3854⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z5598,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,Z1847,(R u128 Z2883 128),Z4444⟩,⟨⟨(R u28 Z1004 28),(R (R Z6849 u44 44) u108 108),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 Z2116 109),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2209,Z3323⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z5273,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,(R Z1355 u92 92),(R u49 Z2532 49),Z3632⟩,⟨⟨Z459,Z5468,Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u62 Z2736 62),Z3993⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u102 (R Z1971 u101 101) 102),Z2975,Z4654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R Z7378 u44 44) u108 108),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2313 109),Z3395⟩,⟨⟨Z300,Z5335,Z300,Z300⟩,Z1400,(R u49 Z2590 49),Z3722⟩,⟨⟨Z525,Z5518,Z525,Z525⟩,(R u102 Z1757 102),(R u63 Z2792 63),Z4236⟩,⟨⟨Z932,Z5739,Z932,Z932⟩,(R u103 (R Z2029 u101 101) 103),(R u63 Z3011 63),Z4778⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5219,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R (R Z7612 u44 44) u108 108),Z1190,Z1190⟩,(R u109 (R u103 Z2419 103) 109),Z3498⟩,⟨⟨(R u103 Z341 103),Z5400,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u28 Z1424 28),Z2653,Z3774⟩,⟨⟨Z557,Z5567,Z557,Z557⟩,Z1821,Z2846,Z4349⟩,⟨⟨Z984,(R (R Z6736 u24 24) u88 88),Z984,Z984⟩,(R u103 Z2063 103),Z3052,Z4801⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5244,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1292 93),(R (R Z7674 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2510 113),Z3581⟩,⟨⟨Z380,Z5439,Z380,Z380⟩,(R u93 Z1527 93),Z2674,Z3868⟩,⟨⟨(R u80 Z756 80),Z5604,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1857,(R u49 Z2908 49),Z4452⟩,⟨⟨Z1018,(R (R Z6947 u24 24) u88 88),Z1018,Z1018⟩,Z2133,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z6978 u24 24) u88 88),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z2179,(R u128 Z3309 128)⟩,⟨⟨(R u76 Z185 76),Z5253,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1317,(R (R Z7741 u44 44) u108 108),Z1317,Z1317⟩,(R u113 Z2515 113),Z3589⟩,⟨⟨(R Z402 u88 88),Z5449,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u93 Z1581 93),Z2679,Z3878⟩,⟨⟨(R u80 Z811 80),Z5638,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1867,(R u113 Z2934 113),Z4516⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z7275 u44 44) u108 108),Z1095,Z1095⟩,Z2231,Z3335⟩,⟨⟨(R u14 Z261 14),Z5295,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1360,(R u113 Z2553 113),Z3649⟩,⟨⟨(R u14 Z478 14),Z5494,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1712,(R Z2757 u38 38),Z4031⟩,⟨⟨Z906,Z5699,Z906,Z906⟩,(R u103 Z2009 103),Z2988,Z4681⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5203,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z7506 u24 24) u88 88),Z1148,Z1148⟩,(R u109 (R u102 Z2357 102) 109),Z3451⟩,⟨⟨Z317,Z5348,Z317,Z317⟩,(R Z1407 u92 92),(R u113 Z2605 113),Z3756⟩,⟨⟨(R u76 Z541 76),Z5527,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1789,(R u103 Z2816 103),Z4276⟩,⟨⟨Z942,Z5770,Z942,Z942⟩,Z2050,Z3023,Z4786⟩⟩,⟨⟨⟨Z139,Z5228,Z139,Z139⟩,⟨(R Z1196 u88 88),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3521⟩,⟨⟨(R u103 Z346 103),Z5419,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u28 (R Z1437 u12 12) 28),Z2662,Z3820⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5574,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1830,(R (R Z2866 u24 24) u64 64),Z4397⟩,⟨⟨(R u28 Z991 28),(R (R Z6821 u24 24) u88 88),(R u28 Z991 28),(R u28 Z991 28)⟩,(R u102 Z2069 102),Z3080,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R Z2184 u108 108),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩,⟨⟨(R u1 Z195 1),Z5262,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z7779 u44 44) u108 108),Z1327,Z1327⟩,(R u113 Z2521 113),Z3613⟩,⟨⟨(R u1 Z420 1),Z5457,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1604 u127 127),(R u49 Z2688 49),Z3882⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5644,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R (R Z1894 u38 38) u39 39),(R u62 Z2947 62),Z4533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R Z2236 u108 108),Z3351⟩,⟨⟨(R u102 Z277 102),Z5303,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u28 Z1368 28),(R u113 Z2557 113),Z3665⟩,⟨⟨Z495,Z5500,Z495,Z495⟩,(R u102 Z1750 102),(R u102 Z2772 102),Z4193⟩,⟨⟨Z922,Z5712,Z922,Z922⟩,(R u103 Z2021 103),(R Z2997 u126 126),Z4769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5209,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z7570 u24 24) u88 88),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u63 (R u45 Z2385 45) 63),Z3458⟩,⟨⟨(R u103 Z330 103),Z5366,(R u103 Z330 103),(R u103 Z330 103)⟩,(R Z1411 u92 92),(R u113 Z2615 113),Z3762⟩,⟨⟨(R u76 Z546 76),Z5535,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u103 Z1798 103),(R u103 Z2823 103),Z4313⟩,⟨⟨Z969,Z5840,Z969,Z969⟩,(R (R Z2054 u38 38) u39 39),Z3034,Z4792⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5232,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1200,(R (R Z7663 u24 24) u88 88),Z1200,Z1200⟩,(R u128 (R u80 Z2481 80) 128),Z3536⟩,⟨⟨Z357,Z5426,Z357,Z357⟩,(R u93 Z1484 93),Z2666,Z3827⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5592,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,(R Z1839 u44 44),(R u128 Z2874 128),Z4422⟩,⟨⟨(R u28 Z998 28),(R (R Z6826 u24 24) u88 88),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u45 Z2084 45),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R (R Z7155 u44 44) u108 108),Z1065,Z1065⟩,Z2189,Z3319⟩,⟨⟨(R u65 Z221 65),Z5270,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R (R Z7830 u44 44) u108 108),Z1351,Z1351⟩,(R u49 Z2527 49),Z3618⟩,⟨⟨(R u65 Z447 65),Z5461,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u128 (R u80 Z1648 80) 128),(R u113 Z2720 113),Z3986⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5658,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u102 Z1967 102),(R u62 Z2959 62),Z4542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4894,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R (R Z7363 u44 44) u108 108),Z1139,Z1139⟩,(R Z2240 u108 108),Z3385⟩,⟨⟨(R u102 Z289 102),Z5327,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1375,(R u49 Z2586 49),Z3691⟩,⟨⟨Z505,Z5515,Z505,Z505⟩,Z1754,(R Z2782 u126 126),Z4211⟩,⟨⟨Z927,Z5734,Z927,Z927⟩,(R u103 (R Z2025 u101 101) 103),(R u63 Z3004 63),Z4773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1174 u31 31),(R (R Z7576 u24 24) u88 88),(R Z1174 u31 31),(R Z1174 u31 31)⟩,(R u63 (R u45 Z2398 45) 63),Z3465⟩,⟨⟨(R u103 Z335 103),Z5377,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u28 Z1418 28),Z2647,Z3769⟩,⟨⟨Z551,Z5539,Z551,Z551⟩,Z1815,Z2840,Z4341⟩,⟨⟨Z980,Z5854,Z980,Z980⟩,(R u103 (R u102 Z2060 102) 103),(R Z3046 u127 127),Z4796⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5241,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2507 113),Z3560⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5436,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u93 Z1490 93),Z2671,Z3855⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z5601,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,Z1848,(R Z2889 u88 88),Z4446⟩,⟨⟨Z1005,(R (R Z6856 u44 44) u108 108),Z1005,Z1005⟩,(R u109 Z2121 109),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4853,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2210 u44 44),Z3325⟩,⟨⟨Z247,Z5274,Z247,Z247⟩,(R Z1356 u92 92),(R u113 Z2549 113),Z3633⟩,⟨⟨(R u14 Z465 14),Z5488,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u49 (R u1 Z1679 1) 49),(R u62 Z2743 62),Z4006⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5688,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u102 (R Z1972 u101 101) 102),Z2976,Z4655⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5195,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R Z7380 u44 44) u108 108),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2314 109),Z3417⟩,⟨⟨Z302,Z5337,Z302,Z302⟩,Z1401,(R u49 Z2591 49),Z3733⟩,⟨⟨Z529,Z5521,Z529,Z529⟩,Z1762,(R u63 Z2796 63),Z4237⟩,⟨⟨Z933,Z5740,Z933,Z933⟩,Z2030,(R u63 Z3012 63),Z4779⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5222,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,(R (R Z7613 u44 44) u108 108),Z1191,Z1191⟩,(R u109 Z2421 109),Z3503⟩,⟨⟨(R u103 Z342 103),Z5403,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u28 Z1426 28),Z2654,Z3797⟩,⟨⟨Z558,Z5568,Z558,Z558⟩,Z1822,Z2852,Z4350⟩,⟨⟨Z985,(R (R Z6794 u24 24) u88 88),Z985,Z985⟩,(R u103 Z2064 103),(R u28 Z3056 28),Z4802⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5247,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1293 93),(R (R Z7676 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2511 113),Z3582⟩,⟨⟨(R u80 Z381 80),Z5440,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u93 Z1528 93),Z2675,Z3873⟩,⟨⟨(R Z776 u77 77),Z5605,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1860,(R u113 Z2921 113),Z4470⟩,⟨⟨Z1019,(R (R Z6959 u24 24) u88 88),Z1019,Z1019⟩,Z2146,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4834,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),(R (R Z7056 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2180,(R u128 Z3310 128)⟩,⟨⟨(R u76 Z187 76),Z5254,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 Z1321 28),(R (R Z7748 u44 44) u108 108),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u113 Z2516 113),Z3591⟩,⟨⟨Z406,Z5450,Z406,Z406⟩,(R u93 Z1590 93),Z2680,Z3879⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5639,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,(R Z1868 u108 108),(R u113 Z2939 113),Z4525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z7313 u44 44) u108 108),Z1102,Z1102⟩,Z2232,Z3337⟩,⟨⟨(R u14 Z264 14),Z5298,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u28 Z1362 28),(R u113 Z2554 113),Z3651⟩,⟨⟨(R Z483 u12 12),Z5495,(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1735 u38 38),(R u102 Z2763 102),Z4032⟩,⟨⟨Z907,Z5702,Z907,Z907⟩,(R u103 Z2010 103),Z2992,Z4693⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5204,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,(R (R Z7509 u24 24) u88 88),Z1160,Z1160⟩,(R u109 (R u102 Z2360 102) 109),Z3452⟩,⟨⟨(R Z323 u39 39),Z5349,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1408 u92 92),(R u113 Z2612 113),Z3758⟩,⟨⟨(R u76 Z542 76),Z5528,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1791 u39 39),Z2817,Z4288⟩,⟨⟨Z960,Z5774,Z960,Z960⟩,(R (R Z2051 u38 38) u39 39),Z3028,Z4787⟩⟩,⟨⟨⟨Z141,Z5229,Z141,Z141⟩,⟨(R Z1197 u88 88),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3524⟩,⟨⟨Z347,Z5420,Z347,Z347⟩,(R u28 (R Z1439 u12 12) 28),Z2663,Z3823⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5577,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1831,Z2867,Z4401⟩,⟨⟨Z992,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z992,Z992⟩,(R u102 Z2072 102),(R u128 Z3083 128),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z7112 u24 24) u88 88),Z1042,Z1042⟩,(R Z2185 u108 108),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨(R u1 Z200 1),Z5263,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z7797 u44 44) u108 108),Z1341,Z1341⟩,(R u49 Z2523 49),Z3614⟩,⟨⟨(R u65 Z434 65),Z5458,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1606,(R u49 Z2693 49),Z3883⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5653,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u102 Z1964 102),(R u62 Z2952 62),Z4534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4889,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z7337 u24 24) u88 88),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R Z2237 u108 108),Z3353⟩,⟨⟨(R u102 Z283 102),Z5304,(R u102 Z283 102),(R u102 Z283 102)⟩,(R u28 Z1369 28),(R u113 Z2558 113),Z3668⟩,⟨⟨(R u76 Z499 76),Z5509,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u102 Z1751 102),Z2773,Z4196⟩,⟨⟨Z923,Z5713,Z923,Z923⟩,(R u103 Z2022 103),(R Z2998 u126 126),Z4770⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5210,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u45 Z2386 45),Z3460⟩,⟨⟨Z331,Z5367,Z331,Z331⟩,(R u28 Z1414 28),(R u113 Z2616 113),Z3763⟩,⟨⟨(R u76 Z547 76),Z5536,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1799,(R u103 Z2829 103),Z4317⟩,⟨⟨Z970,Z5843,Z970,Z970⟩,(R u103 (R u102 Z2057 102) 103),Z3035,Z4793⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5236,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1254,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),Z1254,Z1254⟩,(R u49 Z2490 49),Z3540⟩,⟨⟨Z360,Z5427,Z360,Z360⟩,(R u93 Z1485 93),Z2667,Z3829⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5593,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,(R Z1844 u44 44),(R u128 Z2877 128),Z4425⟩,⟨⟨Z999,(R (R Z6827 u24 24) u88 88),Z999,Z999⟩,(R u109 Z2110 109),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4846,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R Z7208 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2205,Z3320⟩,⟨⟨(R u65 Z226 65),Z5271,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1353,(R u49 Z2530 49),Z3619⟩,⟨⟨(R u65 Z452 65),Z5466,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2731 u101 101) u125 125),Z3988⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5659,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u102 Z1968 102),(R u62 Z2964 62),Z4569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4895,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z7370 u44 44) u108 108),Z1140,Z1140⟩,Z2241,Z3392⟩,⟨⟨(R u102 Z292 102),Z5328,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1376,(R u49 Z2587 49),Z3692⟩,⟨⟨(R Z510 u78 78),Z5516,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u102 Z1755 102),Z2787,Z4216⟩,⟨⟨Z930,Z5735,Z930,Z930⟩,(R u103 (R Z2026 u101 101) 103),(R u63 Z3005 63),Z4774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5217,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,(R (R Z7598 u44 44) u108 108),Z1186,Z1186⟩,(R u109 Z2409 109),Z3467⟩,⟨⟨(R u103 Z336 103),Z5378,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u28 Z1420 28),Z2649,Z3771⟩,⟨⟨Z554,Z5546,Z554,Z554⟩,Z1818,Z2841,Z4344⟩,⟨⟨Z981,Z5863,Z981,Z981⟩,(R u103 Z2061 103),(R Z3047 u127 127),Z4799⟩⟩,⟨⟨⟨Z174,Z5242,Z174,Z174⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2508 113),Z3561⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5437,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u93 Z1493 93),Z2672,Z3861⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5602,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,Z1851,(R u49 Z2895 49),Z4450⟩,⟨⟨(R u28 Z1009 28),(R (R Z6863 u44 44) u108 108),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u109 Z2122 109),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R Z7235 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2212 u44 44),Z3326⟩,⟨⟨(R u14 Z249 14),Z5292,(R u14 Z249 14),(R u14 Z249 14)⟩,(R Z1357 u92 92),(R u113 Z2550 113),Z3637⟩,⟨⟨(R u14 Z466 14),Z5489,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u113 (R u65 Z1695 65) 113),(R u62 Z2745 62),Z4024⟩,⟨⟨Z883,Z5693,Z883,Z883⟩,(R u102 (R Z1973 u101 101) 102),Z2982,Z4656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R Z7489 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2318 109),Z3418⟩,⟨⟨Z305,Z5341,Z305,Z305⟩,Z1403,(R u113 Z2602 113),Z3735⟩,⟨⟨Z530,Z5522,Z530,Z530⟩,Z1765,(R u63 Z2802 63),Z4241⟩,⟨⟨Z934,Z5743,Z934,Z934⟩,Z2047,(R u63 Z3016 63),Z4780⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5223,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,(R (R Z7644 u24 24) u88 88),Z1192,Z1192⟩,(R u109 (R u103 Z2423 103) 109),Z3505⟩,⟨⟨Z343,Z5408,Z343,Z343⟩,(R u28 Z1428 28),Z2659,Z3799⟩,⟨⟨Z564,Z5569,Z564,Z564⟩,Z1824,(R (R Z2862 u24 24) u64 64),Z4351⟩,⟨⟨Z986,(R (R Z6799 u44 44) u108 108),Z986,Z986⟩,(R u103 Z2066 103),(R u28 Z3061 28),Z4806⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5248,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1299 93),(R (R Z7678 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2512 113),Z3583⟩,⟨⟨(R u80 Z384 80),Z5443,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u93 Z1531 93),Z2676,Z3874⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5612,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1863,(R u113 Z2927 113),Z4493⟩,⟨⟨Z1025,(R (R Z6974 u24 24) u88 88),Z1025,Z1025⟩,Z2156,(R u63 (R (R Z3237 u31 31) u61 61) 63),Z4828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22935 ok22935)
