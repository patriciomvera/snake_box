import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34257 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 6715398556030482104350) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 8855355988668131672116) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091627) (lf 1130538762775740532) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92368171745412) (lf 864783498371137576) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583834153) (lf 7084324435803647606824) (lf 7583834153) (lf 7583834153)) (node (lf 64327135043605) (lf 1080969471202066496) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 1071975467697684488) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 878307492533633076) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1080956278002286632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 1130494775062216712) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 140751985082388) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905424130181) (lf 963882483530252364) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292335) (lf 9297969756748374245422) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1130531060825522212) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 1044953873154637880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 9297969747952281223198) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 8707502788712033533960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 878300894926897196) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 8855220874082240544808) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 109959619182664) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800691) (lf 972859992279531532) (lf 8523800691) (lf 8523800691))) (node (node (lf 153933104447496) (lf 107214598209590) (lf 153933104447496) (lf 153933104447496)) (node (lf 466985) (lf 7896017206044386557996) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 738667307118845964) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 972885281718435862) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 138549404860500) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1130511270958104632) (lf 16040927463) (lf 16040927463)) (node (lf 3375433) (lf 140751985475652) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074183301) (lf 819741998096760862) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8855301933377975222302) (lf 7449468971) (lf 7449468971)) (node (lf 1958091) (lf 8855355989767643299894) (lf 1958091) (lf 1958091)) (node (lf 16040911023) (lf 1153003977105915912) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 1008913530458210348) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319140) (lf 8855256902879259574312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15034163414) (lf 963882478899740748) (lf 15034163414) (lf 15034163414)) (node (lf 1112522164304265398) (lf 6789068429939049660430) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 138003205963790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 9076626836764408348708) (lf 3473689) (lf 3473689))) (node (node (lf 2751782949) (lf 1135039060579942512) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 1080959575597416494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 138003206406212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539287) (lf 140753059381352) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208302727) (lf 1080950779504255006) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1080950779504394270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843401) (lf 1135007170112225334) (lf 1843401) (lf 1843401)) (node (lf 17248952553) (lf 972878683709046792) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 918829986595848227) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7896125290236420390952) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 8855446079352376918102) (lf 1810635) (lf 1810635)) (node (lf 68727329366109) (lf 1044953870336065550) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351843) (lf 1135014321366990912) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 8265105209906579554348) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1130538756333289492) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1153022670817132582) (lf 3326247) (lf 3326247))) (node (node (lf 7046897705) (lf 8855193846986918133790) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 8855256909476329340980) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 138004548747372) (lf 15906726059) (lf 15906726059)) (node (lf 3260771) (lf 1153055660998295662) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 783713202218582046) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 98964502904884) (lf 15638012041) (lf 15638012041)) (node (lf 130307900154029) (lf 6789032397843495747592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 109962438189190) (lf 918826693899681832) (lf 109962438189190) (lf 109962438189190)) (node (lf 1466419) (lf 7895981175048344272936) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 8855401031261475225664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 1153049057083326472) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532423) (lf 1008905279020490804) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 7084333445201925619756) (lf 3825655861) (lf 3825655861)) (node (lf 2072797) (lf 891787497707888648) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 1153055654958497812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6641602578041397330052) (lf 1008918479804039244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 819750795330633774) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130538757407031332) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 1108004267937939512) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7527091324072197799966) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052438445024641036) (lf 8855301946572114755638) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 864785690951942188) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 7084360464600666636328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 1008916276150272072) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 972878683977482252) (lf 8523800631) (lf 8523800631))) (node (node (lf 253979) (lf 1008906378532118582) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 810742499382820908) (lf 106115288703145) (lf 106115288703145)) (node (lf 193520556818524) (lf 1130512367516958732) (lf 193520556818524) (lf 193520556818524)) (node (lf 3416479) (lf 1098997066401480726) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 1008923977362178134) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130533261190987832) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 1044953874094161990) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 878307491057238046) (lf 1105927) (lf 1105927)) (node (lf 4228243471) (lf 8265042151815214858270) (lf 4228243471) (lf 4228243471)) (node (lf 1630351) (lf 1008906378532257846) (lf 1630351) (lf 1630351)) (node (lf 7584211053) (lf 972867688592605192) (lf 7584211053) (lf 7584211053))) (node (node (lf 122893) (lf 1135001672419401772) (lf 122893) (lf 122893)) (node (lf 1499191) (lf 7896071247040891846696) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 9298239989218691383372) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 6789077437138304417806) (lf 7852597305) (lf 7852597305))) (node (node (lf 12819095695) (lf 105558753960000) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558540946620442) (lf 900814489111822380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1130538755930636302) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 1153030367264423972) (lf 3408159) (lf 3408159))) (node (node (lf 3825541159) (lf 138549404876924) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504451858498) (lf 8855401021365870575662) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789159081) (lf 1130537660042870852) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539291) (lf 1108016364713328750) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 1135014319085289502) (lf 11208417415) (lf 11208417415)) (node (lf 4362461229) (lf 8855401012569777553438) (lf 4362461229) (lf 4362461229)) (node (lf 16174915785) (lf 8265042170506912530496) (lf 16174915785) (lf 16174915785)) (node (lf 7986896979) (lf 9076626821371245559816) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147925139) (lf 1008901980485435427) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 918826691416653864) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1080981566769725526) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 140751985033230) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 918844280247222339) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 882787994900324374) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 1071975469710950438) (lf 3277107) (lf 3277107))) (node (node (lf 92919941079177) (lf 6641602572536254922782) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 7527136372163099492404) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 17181925592) (lf 68726792478765) (lf 68726792478765)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 9297942726354516951070) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 963869284760207412) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091565) (lf 5460875831733246869512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 1134999473395925027) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 6641611585233067819048) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 9298167925027583557696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461493) (lf 9003083039456151584776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963857191810515078) (lf 98966986276916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655849) (lf 7895990184446622285868) (lf 3825655849) (lf 3825655849)) (node (lf 6510338079) (lf 1130531058946473992) (lf 6510338079) (lf 6510338079)) (node (lf 141304157569248) (lf 7305658333195195957270) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 8412526040113556504708) (lf 1135019269370642508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 9297978763947629002798) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 1153051259327840312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 878294296917508126) (lf 4630814725) (lf 4630814725)) (node (lf 95119165653132) (lf 8855256897381701435422) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980237) (lf 7896107283534492270646) (lf 13758980237) (lf 13758980237)) (node (lf 13503584177088541573166) (lf 8707529810309797806088) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 2080497675) (lf 94568939421740) (lf 2080497675) (lf 2080497675)) (node (lf 99517816152213) (lf 8264952085320225423400) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 963882476215369804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1153030365653811212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1810581) (lf 1080963973643788342) (lf 1810581) (lf 1810581)) (node (lf 105565532897448) (lf 7896026213243641315372) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305049) (lf 1130533258238197772) (lf 15101305049) (lf 15101305049)) (node (lf 3490059) (lf 1153052356557783062) (lf 3490059) (lf 3490059))) (node (node (lf 127005338427527) (lf 117660831432790) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 918829987132964910) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 1130538758749208632) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 140751985492038) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543626759) (lf 86867056287774) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 918821191039942686) (lf 96218744414351) (lf 96218744414351)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363565) (lf 1153011673687425032) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 107213927465004) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 864783495888109608) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 1135024762163740756) (lf 778323) (lf 778323)) (node (lf 2056315) (lf 972868788506902542) (lf 2056315) (lf 2056315))) (node (node (lf 1843359) (lf 1008911880586788928) (lf 1843359) (lf 1843359)) (node (lf 1466539) (lf 900814491930394668) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1130494775867523092) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 9076861023945032040484) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999399) (lf 6420223629252828135454) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 9298167915131978907694) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1049465172316979368) (lf 138003206422598) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440993) (lf 140753998905462) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 774711505823563816) (lf 1122313) (lf 1122313)) (node (lf 532527) (lf 9298167906335885885470) (lf 532527) (lf 532527)) (node (lf 1728595) (lf 918839882737614912) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 972886380290555912) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563219) (lf 1080959579020197934) (lf 2080563219) (lf 2080563219)) (node (lf 105015642742935) (lf 92367433138216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967398977738) (lf 1135030259856408672) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304224719069) (lf 1153056754067488782) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274378863047984037892) (lf 1080973869248479299) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 1080958477025542188) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1130531059885998102) (lf 7852564549) (lf 7852564549)) (node (lf 3473717) (lf 9076861025044543668262) (lf 3473717) (lf 3473717))) (node (node (lf 128104447402121) (lf 7527046288075924013086) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512069) (lf 8855301945472603127860) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349)) (lf 3195245)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 7527082316872943042590) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9298239976024551850036) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 7231763262812585050120) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 909820592747806859) (lf 92369916510248) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308920467) (lf 7527055300772736909352) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 1135012667670364224) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 972855594232954892) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1543675913) (lf 878307492667850806) (lf 1543675913) (lf 1543675913)) (node (lf 3825639465) (lf 783720901618548780) (lf 3825639465) (lf 3825639465)) (node (lf 15101321431) (lf 1130538755527983112) (lf 15101321431) (lf 15101321431)) (node (lf 141303352131776) (lf 972878684648570902) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88859811120685952419553314) (lf 123151745450051) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 972886384317087812) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 878297595452440606) (lf 13221568645) (lf 13221568645)) (node (lf 129753983254668) (lf 7527136360068471586846) (lf 129753983254668) (lf 129753983254668)) (node (lf 15906480269) (lf 900819989488533558) (lf 15906480269) (lf 15906480269)) (node (lf 16175194343) (lf 6124994647185017716744) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480971) (lf 963877534184423468) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025317) (lf 7084369471799921393704) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 112158642438220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 9076861010750892507148) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10551816850382935736334) (lf 100066497904694) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499755) (lf 7379562415175108132908) (lf 499755) (lf 499755)) (node (lf 17248821465) (lf 1130485979371716622) (lf 17248821465) (lf 17248821465)) (node (lf 3178773) (lf 972868789983297572) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 9298077843139431333934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258185) (lf 891820486613844036) (lf 7047258185) (lf 7047258185)) (node (lf 3539285) (lf 1153055658313941062) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764917767) (lf 1008895937332641822) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 9298077834343338311710) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 9298167919530025418806) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248952559) (lf 8560036922513145774088) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013723795) (lf 864786790262095907) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 8855337967672552390696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 123153758814292) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1153022669206519822) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 1080969471201927232) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 918828890439909420) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 138003206012948) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 1153056755543883812) (lf 3162407) (lf 3162407))) (node (node (lf 7046766629) (lf 7527028273677414498334) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 1135002772065714222) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 1130537660177088582) (lf 7449960491) (lf 7449960491)) (node (lf 3539297) (lf 9076870070726705397868) (lf 3539297) (lf 3539297)))) (node (node (node (lf 598025) (lf 810740302842593320) (lf 598025) (lf 598025)) (node (lf 532525) (lf 1134993975972691998) (lf 532525) (lf 532525)) (node (lf 102158438002440724053245970) (lf 9298077853035035983936) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 9076689871766028861448) (lf 2007157) (lf 2007157))) (node (node (lf 3691175943) (lf 95668451393582) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 963862687690440744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1130481580922486792) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606910172) (lf 1153022669609173012) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 95119098552453) (lf 109964250038344) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 7379508373079091216430) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 1130538756467507222) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 972885284000137272) (lf 3424567) (lf 3424567))) (node (node (lf 128105521160329) (lf 8855211861385427648542) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 9298059832039456702516) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 140754334613612) (lf 68726792233005) (lf 68726792233005)) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 7084333437505344225310) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 9298077846437966217268) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 140754334679156) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109960357789828) (lf 878307491728326696) (lf 109960357789828) (lf 109960357789828)) (node (lf 925737) (lf 7379472340983537303592) (lf 925737) (lf 925737)) (node (lf 12544308438262509879364) (lf 1135012667535818816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 1098997065461956616) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532435) (lf 918833290969448500) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 1134999473530830888) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 1130504670667014152) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529086) (lf 9003056024455457079316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499013) (lf 1008918473160097827) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 810743598894448686) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1130533259848810532) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1062968271664152632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 810734802801426462) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 864791189650931766) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 8781289765007005958152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835723) (lf 819749701120606252) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 9297942731852075089960) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 8265105225299742343240) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896951) (lf 8707538819708075819020) (lf 7986896951) (lf 7986896951))) (node (node (lf 153935386165268) (lf 963870381587218467) (lf 153935386165268) (lf 153935386165268)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818524) (lf 1130493675819008012) (lf 193520556818524) (lf 193520556818524)) (node (lf 3219847) (lf 972886381230080022) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 138546787287107) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 864786794422992942) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1130512370469748792) (lf 16577798375) (lf 16577798375)) (node (lf 3424585) (lf 9076861041537218084932) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 878301993499017246) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 9298023791147809767454) (lf 4228243495) (lf 4228243495)) (node (lf 1663119) (lf 9298077847537477845046) (lf 1663119) (lf 1663119)) (node (lf 1080995317913796782) (lf 6125057697579801018376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745353871) (lf 1080958479508570156) (lf 11745353871) (lf 11745353871)) (node (lf 1098979476296319124) (lf 819747499614322728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564376776) (lf 8855446073854818779212) (lf 14564376776) (lf 14564376776)) (node (lf 7986913385) (lf 972858892902105102) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546511) (lf 918839882200670272) (lf 10671546511) (lf 10671546511)) (node (lf 516123) (lf 8855301941074556616748) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 1130531059349127182) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 1153022670682914852) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174565) (lf 131952335110256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 1135002771931168814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608430249) (lf 1130531062973005892) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359067) (lf 1071986468182671468) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 1080971123556745246) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 1134993975838146590) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1974473) (lf 7527172407557188288576) (lf 1974473) (lf 1974473)) (node (lf 1153054011731837160) (lf 8560117987306438590472) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3556941829) (lf 918829992434565166) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 8265060171711282511912) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 9298167937122211463254) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 1071975468100337678) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 105564056043584) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 8855401020266358947884) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 140754333892628) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 1153029267886997542) (lf 3391789) (lf 3391789))) (node (node (lf 7046766601) (lf 9297915704756752678942) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 9297978767246163886132) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 138004682965102) (lf 16040943787) (lf 16040943787)) (node (lf 3309923) (lf 1153056760509939822) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 7895990176750040891422) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 8265105214304626065460) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091621) (lf 972854494452875272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109962438189188) (lf 1008898681950502947) (lf 109962438189188) (lf 109962438189188)) (node (lf 3691421747) (lf 8264916056523206393896) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509764628) (lf 9298122889031309770816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329300533) (lf 9003074032256896827400) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782210711) (lf 1008913530995081268) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 7379481350381815316524) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 141304224686305) (lf 972867689532129302) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8412526040113757855906) (lf 1080976073842098252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575929) (lf 7896026214343152943150) (lf 4362575929) (lf 4362575929)) (node (lf 9003074085041038983332) (lf 140754334023716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 140751985377336) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 819741999237611550) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124496039062568972) (lf 9298023804341949300790) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826572574767) (lf 6124985639985762959368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758734477) (lf 878307491996762156) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 7379508369780556333096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 9298239987019668127816) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 8707691942095406694412) (lf 7986798679) (lf 7986798679))) (node (node (lf 221203) (lf 1008913531129298998) (lf 221203) (lf 221203)) (node (lf 864792845495992488) (lf 7084369473998944649260) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 23623114846) (lf 138003205947404) (lf 23623114846) (lf 23623114846)) (node (lf 3449251) (lf 1108004265656238102) (lf 3449251) (lf 3449251))) (node (node (lf 127004935774343) (lf 1080981571400237142) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 8855337970971087274030) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1130534360702631992) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 1062968272603676742) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543577607) (lf 900827138461597726) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 8855337962174994251806) (lf 7449468943) (lf 7449468943)) (node (lf 1958111) (lf 1080963973643927606) (lf 1958111) (lf 1958111)) (node (lf 7584211049) (lf 8560027915313891016712) (lf 7584211049) (lf 7584211049))) (node (node (lf 122889) (lf 1135014320024813612) (lf 122889) (lf 122889)) (node (lf 31339772698647) (lf 8265006128515753967656) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 1080976069211586636) (lf 761939) (lf 761939)) (node (lf 206716105818168) (lf 972859992413749262) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14966579343) (lf 107215269298240) (lf 14966579343) (lf 14966579343)) (node (lf 1564851) (lf 8265042159511796252716) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 140754333843470) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1108004266595762212) (lf 3440927) (lf 3440927))) (node (node (lf 2751782921) (lf 138546921832515) (lf 2751782921) (lf 2751782921)) (node (lf 12027664485213765386246) (lf 9298122879135705120814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461640) (lf 1130538759554515012) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3318163) (lf 140753462034542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 89620801896478) (lf 13355901063) (lf 13355901063)) (node (lf 385069) (lf 9298122870339612098590) (lf 385069) (lf 385069)) (node (lf 16175079629) (lf 8855337980866691924032) (lf 16175079629) (lf 16175079629)) (node (lf 16577896691) (lf 1153022668803866632) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925125) (lf 1008901984982138926) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 1008898681950863400) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 1135024762298269782) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 9076861011850404134926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078338053) (lf 109964249694280) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 1130511268676403222) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 1108004266729979942) (lf 3375413) (lf 3375413))) (node (node (lf 128104447402149) (lf 6715389548831227346974) (lf 128104447402149) (lf 128104447402149)) (node (lf 1477220814650114056) (lf 864790090139303988) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 59930564993069) (lf 1130533264412213352) (lf 59930564993069) (lf 59930564993069)) (lf 3228009)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 783713205037154334) (lf 15772016811) (lf 15772016811)) (node (lf 12175328511995280900106) (lf 8855446060660679245876) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057627309) (lf 6051171642093026263048) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 1134999476013858856) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 6715398561528040243240) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 1008911878103760960) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 138554908754148) (lf 1153052355618258952) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 963870386419851410) (lf 107214464335924) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466999) (lf 8264925065921484406828) (lf 466999) (lf 466999)) (node (lf 8523604055) (lf 1130533257969762312) (lf 8523604055) (lf 8523604055)) (node (lf 141304157569216) (lf 972868789043773462) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1368103) (lf 112161125810252) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 819750798149206062) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 138003206160422) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1153052358839484472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 774708756708950046) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303844) (lf 9297978755151535980574) (lf 129753983303844) (lf 129753983303844)) (node (lf 130305886871693) (lf 8265042165009354391606) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541540398) (lf 8781316786604770230280) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 2080497671) (lf 94563637682220) (lf 2080497671) (lf 2080497671)) (node (lf 134702322573477) (lf 8855247895680004816936) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 1008918473160163404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 1098997065730392076) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1810573) (lf 1080971125167358006) (lf 1810573) (lf 1810573)) (node (lf 105565532881064) (lf 8264961094718503436332) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843421) (lf 1130534357749841932) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 1153055655092715542) (lf 3375377) (lf 3375377))) (node (node (lf 127005875298439) (lf 1080987063388209187) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 7896125293534955274286) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 140749836845083) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 9076861042636729712710) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 963857187447791646) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681615) (lf 9298122883533751631926) (lf 16040681615) (lf 16040681615)) (node (lf 16175194349) (lf 6789149491433807593480) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 900812290088566824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 117656200593492) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 1153012773601722382) (lf 1024123) (lf 1024123))) (node (node (lf 15101075615) (lf 1008911876090257472) (lf 15101075615) (lf 15101075615)) (node (lf 2056371) (lf 918828887621337132) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1130504671472320532) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1153051257985663012) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 6641584558137745408030) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 1008901982499110958) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110232232) (lf 1130531063107223622) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473761) (lf 9076861061328427384936) (lf 3473761) (lf 3473761)))) (node (node (node (lf 73735) (lf 878296496611885096) (lf 73735) (lf 73735)) (node (lf 925743) (lf 1008893186406088734) (lf 925743) (lf 925743)) (node (lf 5839167571) (lf 7896125303430559924288) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 1080971124630487086) (lf 3691175955) (lf 3691175955)) (node (lf 135802505322663) (lf 8265105207707556298792) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 1135039055949430896) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 972859992816402452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414891845003001860) (lf 1080973874818842696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1135001672554086444) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 1130533258909286422) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 1153051258119880742) (lf 3506485) (lf 3506485))) (node (node (lf 101716168319113) (lf 774706002963824670) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 9298023803242437673012) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 140754334580840) (lf 68726792429645) (lf 68726792429645)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 7896017198347805163550) (lf 3020251173) (lf 3020251173)) (node (lf 1925323) (lf 1080962875072053300) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 7305550239107557474312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 107213659029544) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 783718699776720936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 8265060189303468556360) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 1152999579327774732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825393685) (lf 900827140072210486) (lf 3825393685) (lf 3825393685)) (node (lf 3825639465) (lf 7084360466799689891884) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 140754333794312) (lf 1827031) (lf 1827031)) (node (lf 1157563658807279808) (lf 8560117995003019984918) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88859811084653856798556166) (lf 123158389325908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 1153030369411907652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 810734798842003486) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 864777995511398430) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 918834385179476022) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 6789077433839769534472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 1008900880973791267) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 7379517376979811090472) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 8265105227498765598796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 1153052355886694412) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10551960965571011592206) (lf 107214598553654) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499739) (lf 7527136367765052981292) (lf 499739) (lf 499739)) (node (lf 2105569) (lf 1130494775464869902) (lf 2105569) (lf 2105569)) (node (lf 3375385) (lf 8560036937906308562980) (lf 3375385) (lf 3375385))) (node (node (lf 8486322021408760414342) (lf 123156242088032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649893058) (lf 918829989951537198) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161865) (lf 1130512371275055172) (lf 7584161865) (lf 7584161865)) (node (lf 3359063) (lf 1062977069904658536) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 1008893184392585246) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 918821193858514974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679561) (lf 1008906380545622070) (lf 1679561) (lf 1679561)) (node (lf 141303419347177) (lf 9002758780282980319240) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 9298059825442386935848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 1135039055815114836) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 1153029266276384782) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 963864884029325356) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 972878685722312742) (lf 3211559) (lf 3211559))) (node (node (lf 31338833158153) (lf 756691604454309918) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 7084369478396991160372) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133265261412394) (lf 1130538759688732742) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162467) (lf 1153052362329145452) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4899282953) (lf 878300894658461736) (lf 4899282953) (lf 4899282953)) (node (lf 7583834157) (lf 6420241649148895789096) (lf 7583834157) (lf 7583834157)) (node (lf 16309215443) (lf 918839885556187200) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 1153030365385375752) (lf 8389566579) (lf 8389566579))) (node (node (lf 5838659591) (lf 107214061682734) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 8855446054063609479208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 1130484879457419272) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 9002893894868871446548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 112155823800387) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 7896017207143898185774) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 1130494776941264932) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 1153029269094957112) (lf 3359035) (lf 3359035))) (node (node (lf 828755251310133384) (lf 9297933719155262193694) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906183) (lf 900818889976905780) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 1130537662861443182) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244399))))) (node (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1044936279962452104) (lf 7379481342685233922078) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638143177) (lf 918833288486420532) (lf 15638143177) (lf 15638143177)) (node (lf 139104127639757) (lf 140754334695542) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900812293645844612) (lf 900812289282998307) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 925761) (lf 7527046293573482151976) (lf 925761) (lf 925761)) (node (lf 12544200348022960848916) (lf 105561572671552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566517) (lf 1108004264716713992) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145171) (lf 98966985932852) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 6641611587432091074604) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 882780298318929928) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 9076861015148939018260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 1008918477656555596) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 7084369475098456277038) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 1130534359360454692) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 1071975470918910008) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 7084369466302363254814) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7896071254737473241142) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 9002650693891923230728) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 878301994438541356) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864341) (lf 783718702595293224) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 8855446071655795523656) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800679) (lf 1153011673955860492) (lf 8523800679) (lf 8523800679))) (node (node (lf 153935386165256) (lf 963877534855512118) (lf 153935386165256) (lf 153935386165256)) (node (lf 101717107974313) (lf 8855247897879028072492) (lf 101717107974313) (lf 101717107974313)) (node (lf 193520556818524) (lf 1130494775330652172) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293443) (lf 1153030366324899862) (lf 3293443) (lf 3293443))) (node (node (lf 127005338443943) (lf 8456405059) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 900815588623450158) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 138003206307896) (lf 15638257863) (lf 15638257863)) (node (lf 3457353) (lf 1153051260133146692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 864780749256523806) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 864777998329970718) (lf 3154436111) (lf 3154436111)) (node (lf 1827015) (lf 918834387998048310) (lf 1827015) (lf 1827015)) (node (lf 1974385) (lf 6789140484234552836104) (lf 1974385) (lf 1974385))) (node (node (lf 783713206178758790) (lf 1080971124496269356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098977826827436180) (lf 7379562412976084877352) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687688) (lf 9298167931624653324364) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913337) (lf 9002677718788222386190) (lf 7986913337) (lf 7986913337))) (node (node (lf 12819095703) (lf 918841539252813888) (lf 12819095703) (lf 12819095703)) (node (lf 1007679) (lf 9298023798844391161900) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 972886382169604132) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 131949851967555) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 95665968021550) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1130533261996294212) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391835) (lf 1108015265201700972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134610055) (lf 1134996726899245086) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 86869874999326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974497) (lf 900825484228100160) (lf 1974497) (lf 1974497)) (node (lf 1990771) (lf 8707691939896383438856) (lf 1990771) (lf 1990771))) (node (node (lf 5704687637) (lf 963865983540641827) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 8855355982071061905448) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1008923972731666518) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 1098997065864609806) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 105561572532288) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9298122878036193493036) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1130494776001740822) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 972886382303821862) (lf 3457325) (lf 3457325))) (node (node (lf 57728185999369) (lf 756691607272882206) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 819754096684089396) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 138005085618292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 8264925058224903012382) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 8855401024664405458996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 8707493781512778776584) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 1008898681950724136) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 8855211866882985787432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 963875881829974080) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 9076861008551869251592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 1080962877555081268) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 7527055302971760164908) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 118756382826504) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686273) (lf 9076536757075279380502) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8412490009117514285188) (lf 1135019267223158860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 8264961095818015064110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1153049060304551992) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 7896026205547059920926) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 864791192469504054) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438324271) (lf 7305577260705321746440) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 900827139401121836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 810740297540993064) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1080973870188331080) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 9076626823570268815372) (lf 7986667575) (lf 7986667575))) (node (node (lf 221195) (lf 1080963973643681827) (lf 221195) (lf 221195)) (node (lf 105565532897460) (lf 7379517379178834346028) (lf 105565532897460) (lf 105565532897460)) (node (lf 23623114844) (lf 1044912086343442444) (lf 23623114844) (lf 23623114844)) (node (lf 3547567) (lf 140751985098774) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 55530505183301) (lf 9298059828740921819182) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 1071975471858434118) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 918823944785068062) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 9298059819944828796958) (lf 61026049810471) (lf 61026049810471)) (node (lf 1826959) (lf 100064014532662) (lf 1826959) (lf 1826959)) (node (lf 7584194665) (lf 8781388844198808289288) (lf 7584194665) (lf 7584194665))) (node (node (lf 106505) (lf 94568939765804) (lf 106505) (lf 106505)) (node (lf 65424767508519) (lf 8855301938875533361192) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 1135019264740130892) (lf 761931) (lf 761931)) (node (lf 206716105719864) (lf 1153003977508569102) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 999903581552427150) (lf 963875879145463872) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564843) (lf 8855337969871575646252) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 1130485979774369812) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 140751985213476) (lf 3473695) (lf 3473695))) (node (node (lf 7046766631) (lf 138551552360572) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 963865986225324078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461608) (lf 140754334285892) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375457) (lf 1108019663248212084) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 86869874860062) (lf 13356032135) (lf 13356032135)) (node (lf 7583686701) (lf 963857190132301854) (lf 7583686701) (lf 7583686701)) (node (lf 16175079625) (lf 9298059838636526469184) (lf 16175079625) (lf 16175079625)) (node (lf 16443662547) (lf 972885280778911752) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966046916740) (lf 1008901980485607470) (lf 98966046916740) (lf 98966046916740)) (node (lf 135801968418983) (lf 1080956277062533160) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 1153051256509267982) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 963880284506996808) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 1008900882987483180) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1130512368188047382) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 140751985229862) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335497) (lf 7084324430306089467934) (lf 101716168335497) (lf 101716168335497)) (node (lf 1477237857281687560) (lf 7896071253637961613364) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68727060930637) (lf 1130534363923857512) (lf 68727060930637) (lf 68727060930637)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 6715425577628246376478) (lf 15771984011) (lf 15771984011)) (node (lf 1679563) (lf 9298167918430513791028) (lf 1679563) (lf 1679563)) (node (lf 139104127590605) (lf 6124958618387998687240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 1135014319756378152) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 7084333443002902364200) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 9298239982621621616704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980596) (lf 1153055654153191432) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 864791188308672547) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 8855220876281263800364) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 1130534357481406472) (lf 6376054815) (lf 6376054815)) (node (lf 141304157438144) (lf 9076545764274534137878) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30239724216359) (lf 112163273293900) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 7379562416274619760686) (lf 17248559289) (lf 17248559289)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231)) (node (lf 3293509) (lf 1153055657374416952) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 10000343173) (lf 10000343173)) (node (lf 129753983303820) (lf 819742002056183838) (lf 129753983303820) (lf 129753983303820)) (node (lf 15906480325) (lf 8855337975369133785142) (lf 15906480325) (lf 15906480325)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154370575) (lf 107213927120940) (lf 3154370575) (lf 3154370575)) (node (lf 134702322573461) (lf 9297969753449839362088) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1080976068271833164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 1108004264985149452) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14765162636) (lf 1135007172595253302) (lf 14765162636) (lf 14765162636)) (node (lf 516157) (lf 8855256905078282829868) (lf 516157) (lf 516157)) (node (lf 17248821465) (lf 1130537656284774412) (lf 17248821465) (lf 17248821465)) (node (lf 3457297) (lf 1153056754604359702) (lf 3457297) (lf 3457297))) (node (node (lf 6715398561535624495238) (lf 1080987068958376032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 140754334187576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 1153051260267364422) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764852231) (lf 963877533244899358) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 8265060166213724373022) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 963870384271835190) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 7305658325498614562824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 878300895061114926) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 7896107275837910876200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007711) (lf 1080987063388209236) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 972878684111699982) (lf 1040507) (lf 1040507))) (node (node (lf 1843393) (lf 1008913531800387648) (lf 1843393) (lf 1843393)) (node (lf 2056363) (lf 8265060173910305767468) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 882786895388696596) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1153052357497307172) (lf 3195173) (lf 3195173))) (node (node (lf 3825541157) (lf 6715371534432717832222) (lf 3825541157) (lf 3825541157)) (node (lf 15503794375) (lf 9298239972726016966702) (lf 15503794375) (lf 15503794375)) (node (lf 1080992018976014504) (lf 1130533262130511942) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490145) (lf 1153051262549065832) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73733) (lf 783718705078321192) (lf 73733) (lf 73733)) (node (lf 4362444841) (lf 9298239963929923944478) (lf 4362444841) (lf 4362444841)) (node (lf 7718215763) (lf 8265060184905422045248) (lf 7718215763) (lf 7718215763)) (node (lf 16309182643) (lf 8781541966586139164680) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691241495) (lf 1135002774548742190) (lf 3691241495) (lf 3691241495)) (node (lf 135801968320663) (lf 8855401018067335692328) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 138004279394331) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975724) (lf 1153003977911222292) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414894044026257412) (lf 1135017070347386952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 6715425586424339398702) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1130534358420930582) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 1153052357631524902) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160357) (lf 7895981169550786134046) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 864790092957876276) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 1130534364192292972) (lf 68726792429613) (lf 68726792429613)) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 7315234859) (lf 8264952079822667284510) (lf 7315234859) (lf 7315234859)) (node (lf 1663115) (lf 1135006070600597556) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 972855593964519432) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 783720904101576748) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 7895990182247599030312) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1080973869248577608) (lf 122610110881943) (lf 122610110881943)) (node (lf 138554908639412) (lf 972858892767887372) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3825393673) (lf 918834384642424867) (lf 3825393673) (lf 3825393673)) (node (lf 466997) (lf 7379508371979579588652) (lf 466997) (lf 466997)) (node (lf 14967038111) (lf 1130484879725854732) (lf 14967038111) (lf 14967038111)) (node (lf 3162371) (lf 9076626829067826954262) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 131948912214083) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631)) (node (lf 3293511) (lf 1044953873959944260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 878300893987373086) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 7896071241543333707806) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 7896125297933001785398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 7305586267904576503816) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911367) (lf 1008900885470511148) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 7896026211044618059816) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 8855401037858544992332) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 1153055654421626892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399830) (lf 900825483422752832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007677) (lf 864785692092792876) (lf 1007677) (lf 1007677)) (node (lf 876645) (lf 1130504671069667342) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1153012775078117412) (lf 3408153) (lf 3408153))) (node (node (lf 8486322024707295297670) (lf 123153758814275) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 963865983540953134) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047028777) (lf 118760409694235) (lf 7047028777) (lf 7047028777)) (node (lf 3424599) (lf 1071984269159415912) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 1008913529518686238) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 963857187447930910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843405) (lf 9298239977124063477814) (lf 1843405) (lf 1843405)) (node (lf 16175177961) (lf 1153012773199069192) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161436819) (lf 878307492130979886) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 900812292907139112) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 131949851967572) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 972886380693209102) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 1135012670153392192) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 1008900880974118956) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 1130533258775068692) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 8560118003799113007142) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999397) (lf 7895963155152276619294) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 7379517383576880857140) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 140754334302278) (lf 16040960235) (lf 16040960235)) (node (lf 3195235) (lf 1153055660864077932) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110512261111943) (lf 819747502097350696) (lf 110512261111943) (lf 110512261111943)) (node (lf 925741) (lf 6641602578033813061672) (lf 925741) (lf 925741)) (node (lf 14430134419) (lf 963875879145603136) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 1044953869933412360) (lf 7852679253) (lf 7852679253))) (node (node (lf 5838921751) (lf 878301994975412276) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 9298167911833444024360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 1130485978969063432) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227999) (lf 9002902902068126203924) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99517145063557) (lf 112163272949836) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1130504672546062372) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 972886383511781432) (lf 3391803) (lf 3391803))) (node (node (lf 1044936279962468516) (lf 774706005782396958) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 918833285667848244) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623630434348) (lf 1130538762373087342) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7527055295275178770462) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 1008905279020630068) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639725) (lf 5239505895649074839560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 900827139132686376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124835161132335144) (lf 774711500521963560) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12544308438262509879316) (lf 8265105220901695832128) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564533) (lf 140751984984072) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488007) (lf 1008905283517022260) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 6715398563727063498796) (lf 3825655861) (lf 3825655861)) (node (lf 1810637) (lf 1130511267736879112) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 1153052356423565332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565637) (lf 1008918473160097859) (lf 125905692565637) (lf 125905692565637)) (node (lf 864796144030826654) (lf 7379517380278345973806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547813) (lf 1130537657895387172) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 1098997068683182136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 7379517371482252951582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153092) (lf 8265006136212335362102) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007367613317292) (lf 1152999579059339272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 864785697394393132) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 6715425583125804515368) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 9298167929425630068808) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 1153012773467504652) (lf 8523800663) (lf 8523800663))) (node (node (lf 153935386148872) (lf 1008906383028650038) (lf 153935386148872) (lf 153935386148872)) (node (lf 106115288719529) (lf 9297969755648862617644) (lf 106115288719529) (lf 106115288719529)) (node (lf 193520556818524) (lf 1130504670935449612) (lf 193520556818524) (lf 193520556818524)) (node (lf 3350935) (lf 1062968269382451222) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 13087260756) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1130531062167699512) (lf 15638257831) (lf 15638257831)) (node (lf 3244363) (lf 1153052359644790852) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 864777994370547742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 900806792530427934) (lf 7449468967) (lf 7449468967)) (node (lf 1958087) (lf 963870381587464246) (lf 1958087) (lf 1958087)) (node (lf 62129856946281) (lf 7305649318299359805448) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1006739465) (lf 1135001675037114412) (lf 1006739465) (lf 1006739465)) (node (lf 1098979476296204436) (lf 864783493069537320) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15034163400) (lf 1008918475173527628) (lf 15034163400) (lf 15034163400)) (node (lf 7986815033) (lf 6124994650483552600078) (lf 7986815033) (lf 7986815033))) (node (node (lf 14966579351) (lf 105564055699520) (lf 14966579351) (lf 14966579351)) (node (lf 417835) (lf 864785694911365164) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 1130537656418992142) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 9002902910864219226148) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241189) (lf 131954482593904) (lf 57727112241189) (lf 57727112241189)) (node (lf 56630687899719) (lf 8265105211006091182126) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474212521) (lf 1130534361507938372) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440987) (lf 140753327816812) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 1134993975838007326) (lf 11208351879) (lf 11208351879)) (node (lf 3154485289) (lf 8265105202209998159902) (lf 3154485289) (lf 3154485289)) (node (lf 15101173961) (lf 7896107289032050409536) (lf 15101173961) (lf 15101173961)) (node (lf 7986913395) (lf 8781478916191355863048) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 963877534318641198) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 9298077839840896450600) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 9298239994716249522262) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 1108004265119367182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 107215269642304) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 963864886713696300) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1130504671606538262) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 1153030367398641702) (lf 3244337) (lf 3244337))) (node (node (lf 101716168335525) (lf 6420241643651337650206) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 138005219836022) (lf 1941613) (lf 1941613)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 8855220868584682405918) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 9298122882434240004148) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 1152998479547695112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 80396297311661228071944203) (lf 1008913530189774888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 774711503340535848) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 8855446067257749012544) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1153051256106614792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 1135006073083625524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655849) (lf 783720898799976492) (lf 3825655849) (lf 3825655849)) (node (lf 8523620447) (lf 138003205914632) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 6789149499130388987926) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526037914533249156) (lf 1135019264605519939) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 8855256906177794457646) (lf 12953575609) (lf 12953575609)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 756694358199435294) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 8264961087021922041886) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601103884) (lf 900819986669961270) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503521126143666995246) (lf 972858892499451912) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 7896017203845363302440) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 1135017065716875336) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 1153022669072302092) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220749) (lf 1080963977066709046) (lf 1220749) (lf 1220749)) (node (lf 101717040857256) (lf 7527091331768779194412) (lf 101717040857256) (lf 101717040857256)) (node (lf 1843423) (lf 1130531059214909452) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 9076861016248450646038) (lf 3383707) (lf 3383707))) (node (node (lf 127005875364007) (lf 117656200593475) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181701) (lf 900815591442022446) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577781959) (lf 1107986671322202139) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 1108004268877463622) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764803079) (lf 918841536971112478) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 900806795349000222) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 8265105215404137693238) (lf 1958031) (lf 1958031)) (node (lf 132507192107241) (lf 9002749773083725561864) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 149534520999944) (lf 94566456254508) (lf 149534520999944) (lf 149534520999944)) (node (lf 65424767508503) (lf 9298023796645367906344) (lf 65424767508503) (lf 65424767508503)) (node (lf 761883) (lf 1008923970718318676) (lf 761883) (lf 761883)) (node (lf 206715971502136) (lf 1153011674090078222) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1581215) (lf 963877535526600768) (lf 1581215) (lf 1581215)) (node (lf 2056383) (lf 9298059827641410191404) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1130493676355878932) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1153049058962374692) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174537) (lf 6346436652957855711262) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 118760543928347) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408225) (lf 140753864687732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7305658333200028598407) (lf 107212987940894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385065) (lf 8855446048566051340318) (lf 385065) (lf 385065)) (node (lf 131956429390024) (lf 900825487046672448) (lf 131956429390024) (lf 131956429390024)) (node (lf 16443662515) (lf 1153029265873731592) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 1134999473396285480) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1080987064327864416) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153052356020912142) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044227608610) (lf 1008916280780783688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 9298239971626505338924) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 138003206029334) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 1153049059096592422) (lf 3424565) (lf 3424565))) (node (node (lf 128105521160359) (lf 7379472335485979164702) (lf 128105521160359) (lf 128105521160359)) (node (lf 1477237857281671176) (lf 8265006135112823734324) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727060930605) (lf 1130537662458789992) (lf 68727060930605) (lf 68727060930605)) (lf 3506539)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 7379508364282998194206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 1008905281033994292) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 6789041405042750504968) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 92367432777763) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 7379481348182792060968) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 1080969472141819968) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908754100) (lf 1153056753664835592) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 963870386419851398) (lf 864791194952532022) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543157) (lf 9297942734051098345516) (lf 4362543157) (lf 4362543157)) (node (lf 8523603999) (lf 1130537656016338952) (lf 8523603999) (lf 8523603999)) (node (lf 1157563658807279808) (lf 1153012774138593302) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88858040197222780681601030) (lf 117653516222531) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922744) (lf 7527136368864564609070) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 1130533259983028262) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 1153056756886061112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 7379562407478526738462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758931085) (lf 9298059833138968330294) (lf 13758931085) (lf 13758931085)) (node (lf 132507192090799) (lf 1153002877594271752) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 963864884029186092) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 810740300359565352) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1135019264605585484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 140751985016844) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302559) (lf 1135014320695902262) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 819749698637578284) (lf 499763) (lf 499763)) (node (lf 1843417) (lf 1130484879860072462) (lf 1843417) (lf 1843417)) (node (lf 3522833) (lf 6789149506826970382372) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707362447522) (lf 1135030262339436640) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 8855355985369596788782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 891820483057057819) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 1153052359779008582) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617434119) (lf 1008893184392323102) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 8855355976573503766558) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040648847) (lf 8855446061760190873654) (lf 16040648847) (lf 16040648847)) (node (lf 16175194345) (lf 972868788104249352) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8265042157312772997160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 1135030259721961556) (lf 778267) (lf 778267)) (node (lf 1007723) (lf 9076626824669780443150) (lf 1007723) (lf 1007723))) (node (node (lf 15033958558) (lf 1080969474624847936) (lf 15033958558) (lf 15033958558)) (node (lf 137451705614506) (lf 8855355984270085161004) (lf 137451705614506) (lf 137451705614506)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1153055656032239652) (lf 3326245) (lf 3326245))) (node (node (lf 2751766537) (lf 7379454321087469649950) (lf 2751766537) (lf 2751766537)) (node (lf 13490512007) (lf 1080959576537169966) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 1130534361642156102) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 1153055660595642472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335881) (lf 878297596123529256) (lf 335881) (lf 335881)) (node (lf 368681) (lf 1080950780444147742) (lf 368681) (lf 368681)) (node (lf 5704933395) (lf 8855355995265201438784) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 9298122875837170237480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1130480481410842632) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975708) (lf 972878684514353172) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517413531813) (lf 109959619084355) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 7084360467899201519662) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 1153055656166457382) (lf 3408183) (lf 3408183))) (node (node (lf 128104447385737) (lf 8264916051025648255006) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270279) (lf 8265042163909842763828) (lf 14564270279) (lf 14564270279)) (node (lf 59930162339885) (lf 1130537662727225452) (lf 59930162339885) (lf 59930162339885)) (lf 3162479)))) (node (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 8855247890182446678046) (lf 3020201997) (lf 3020201997)) (node (lf 15772246155) (lf 7379562420672666271798) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 8559928836122088685576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 810742501865848876) (lf 11610988683) (lf 11610988683)) (node (lf 29140480991253) (lf 8264925063722461151272) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 1135017065582329928) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 8707529812508821061644) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 918834390481076278) (lf 3825377289) (lf 3825377289)) (node (lf 532537) (lf 7527082324569524437036) (lf 532537) (lf 532537)) (node (lf 1826975) (lf 1130485979237498892) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 1153022669743390742) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952352403462) (lf 131954482479188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 140754334040102) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 1108004268743245892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 819744752982736926) (lf 13221601413) (lf 13221601413)) (node (lf 3154468879) (lf 8265006123018195828766) (lf 3154468879) (lf 3154468879)) (node (lf 1663175) (lf 8265060179407863906358) (lf 1663175) (lf 1663175)) (node (lf 16040943791) (lf 972859992011096072) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 1008900880973979692) (lf 10671480967) (lf 10671480967)) (node (lf 828761849185206420) (lf 8264961092519480180776) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123159866687688) (lf 9298122895628379537484) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805122822326) (lf 1153056753933271052) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10551960982613777399822) (lf 900827140743299136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516147) (lf 7896071249239915102252) (lf 516147) (lf 516147)) (node (lf 876647) (lf 1130512367651176462) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 123158389571680) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1008901980485746734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 118760410144836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490135) (lf 1099005866923688040) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134560903) (lf 1080953531370700830) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 1008893184392724510) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1974477) (lf 1080963974583681078) (lf 1974477) (lf 1974477)) (node (lf 17248952557) (lf 7305739390291907379208) (lf 17248952557) (lf 17248952557))) (node (node (lf 945853788350218387) (lf 900827139535339566) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957927) (lf 918826688598081576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 138546921832532) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1153030365788028942) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 1135012667535679552) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 94566456393772) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1130537656821645332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 9076626837863919976486) (lf 3309863) (lf 3309863))) (node (node (lf 3825541129) (lf 8264898036627138740254) (lf 3825541129) (lf 3825541129)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 138004280311912) (lf 15906726091) (lf 15906726091)) (node (lf 3228003) (lf 1153056760375722092) (lf 3228003) (lf 3228003)))) (node (node (node (lf 110512261111941) (lf 878301994170105896) (lf 110512261111941) (lf 110512261111941)) (node (lf 532521) (lf 6715389554328785485864) (lf 532521) (lf 532521)) (node (lf 1089988771729391762) (lf 1008911876090396736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679221) (lf 1062968268442927112) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 864790095440904244) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 1008898683964227624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 1130493675550572552) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 1153030366190682132) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125906229469349) (lf 963882476215304259) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 8855247898978539700270) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 138003206144036) (lf 16443613413) (lf 16443613413)) (node (lf 3506491) (lf 1153030368606601272) (lf 3506491) (lf 3506491))) (node (node (lf 1044928033423917192) (lf 6641611579735509680158) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564270277) (lf 8265060178308352278580) (lf 14564270277) (lf 14564270277)) (node (lf 110016824881924623227781164) (lf 140754334629998) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p34257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45163e787b190321ec28a1d07d09e2036c23f511f82b6093c0cd43b787320eda0cec15b033944560ad8593223d43fe0ad9115049e43fa85ec06902c60bd485e51058afe44128a0c59107991a760b1869ca27f02ec00f50ed82b643b289ec39506651a76172869ca277159c2c791398c9616fa394c7290f6144de2c890f0a21316c48845135845a0d5a255c64d0b7d129625584a487f701ac1fd445588aa13c2409c3a300d612bc1ef47dd8c5e15043fc88130fb941be287906e8fe3204c3f847fb90061fea2fdc2230ada10942fd51338c5e1ffe3b087830ffd44c60a181108ef720943bd8348a25f19ac35b512d85964402895c1630d3944a601a8082a1fb016c87e90aa87830e841e05127806a0202892c5a30b99443627584e709611e4e3c9881300b64432891c033010144860198082a23f0b2c0ce511d89d612c288dc25704a2446616f8356a157056c85545fb8bae17ea86dc6730d710fee2d283a307f6436a88bc39b05a2439488090f5a1ea1e72252c4a509e143f687e8760a22b165c1e6508da11a1d82889c04f07990bce337835685db0bb41798356a223204c3ee85408377058c0dd510f85761a62886c79b214d42ae2ce90aaa2171774310510985ce06ea883c399004e0eda875d0eb0c39441633586ef0d25440e1098356a203056c2cf819ca0cb169c83246bd8592123435e50ff8f3a43d40cd50fd8f061e7c85350fb8a72131a87cd0250f3543de15d80eca1eb1f2c3af50f38b52403424ec5550c85126624e849909e143c61e690ef8f321f9a876c247033543ae2aa8692a11b1e0c3cf83cc87970e6c1e544b987460fd484644b7896e139425c50e9898e0f4c260508f8b0a423a3edc3a10fb5439e16890d4a1cb166c24783cea1c7017c04342ff8b5e018c1ef42fd85fa0d2c17f50e18066430286fc6930526189a86ac15b21a9437601b8063010d436e25083dea1b3001c001810ea1af000c08850d58b26015c0ce440b83f2102c04450238a360f4c258469d80da408a08bc033010200340564113822e003c089469782c200f40c446278d3a151c34b46238c4e151431150d3903a1d964008764a1a31a143448c82a19f16240c850cd8cd6161434a41bd87060e140de50cb87020bda864c0d30221431e2a185450c85431606980eca187024406250c1812202b235fc6d90e291aee35d854f0d7d42fe0b190bd8b6206f285dc37d20611e0641683490f1e1e0285cc2d7216f20a43bcc80b0ef142d61d08547078542ce1d08589078542c635c86b705ea12ca857c2e9096542b60b2820d003d42ae166819ca15300442af50a78b3e0f361cd83cc9f9b3f343648f88a14b0e6c02d83cea147013402d8e76a1430a3c1ab509f8d8a3e0284ec1630b5a157a84dc05d20f51d9e4018766a13316fc0cd90978eb21f9a84ac20b04b5357e6d682a11abd424e241909190361ece40587b2a11f0e84200908d80720f02845c55f0db619c427850898b421732843c313063e307a394c7290f9e149a842c81b10131b2c395c72b1011420e27c86e4876b0e641da43c987360f223ccc8110f3105c60ac81708dcf1b4c373508180be020a372c6d30dc941fe36983610dcd41f636d866d09e141ee1058097018941e6094837101ea04f283bc6d50d4e1c02266c3630bf21baa217c7d50fae1e2a215c42b099a10ba83ac4950f7a1d2a37cc5050df141ce36c86f70df219ac2bf855e8117058401b8587057207cc0c740898116000c044472380860ef2390c0010e461c82218c095086202b2838c4a909e141be294870720db208c3e6506b8fa21cfe405873ea0d315ec1dd50678afa07ac2e7506582c60b940f781baa0c715a40b8504587464112823c2f5208d418604b82510189417e14b8356a0bb0a3c17c505982864164062505b808603b282cc0150221415e7738ee19dc21b1c76a50538742414a82ac5510a86414e1e1845b0781414610582308fef20443fb504f887e111425384f0a09b3514278504b8b1201141df47958f961e52824c143021e0054062475590261d52823c66b0d79411625083f707bd407606a83568eaf010415e80ec8e4f1c9c3ab4747a03a1d1a820c449208140d681a8746a08718a4130472f8e8e1cbc3e68528a083111c130503f8b6206ea81ec163037940ee06c810ea073034c08750378186098281ac8250f9940ce061903184160982817d01f0a5140b60b185b3037940ae0a88a568fe7200c3f950298cd61a4a813c6d90df140964098792a04716cc0dd50218f9a1eee41287ba8ec720643b1501f902e1f3a80ec82510291efe3eb87be8f7b1cac3de501b8a0a10f280cc79310261fa280bc36d06ee2e5280ac68506c21ba23b7c76f1016206a809c20b04b940462d185caa01f082c30c817b046517562a186b88ba7174c2a185d4a01b16a435c500b860240261a88264a00f05940b38356a00b082c11a50038db2186c37d4fef86ce3fba800cff107193ffe0bb8230969f0d741ad8b4e8edb20643b64ffd874a0e9c2784ffb88e6121a7fcc47309293fde1568ff29feb0a3c7f9c20b06ad3fc640b87869fdf0a2c16b47db8b0a0f023c6c7530eb320443ac472d8e5a1e3238fc71f0fb615027f6c37d0e253fae069801e902f206440b4fe98f0a3f9e41287469fcb20ac3a7c7d70e9d208e41288228a5b15043f388110fb514ae29684c90a55) (ReplayFast.packedGroup 6 0x20aa8e6c81b0e561b3a8e5c81d0f5610b28e4c231041e18728e3c57f0d2a155430e51c5808206228e1c0ef0d3e0bea8e0c1a104b53c462be818a9c7b1cd43a64e3987024464132404b809638f402d80591c7138f60258e5500ae38f2025c04b009a013c78851bf8aea00a28dec037031946ee0ea80289fd701947f551b98b3e066a8c2d0a10d313a360339184886f3a342278436a36f1f2413e85be8b9f195c2e74571890215c28b1c48d0592458a8dac58907fe1f828d9c5550d3146c601e818c9f1f01047c751af86ae452e337829aa27301a417281ba9fbf01042c382bd031d3bae01f83bc9d1b3f7c7758e8c9fb315a40144fd3842e0d5a7e2c5e3042d3ece2aa85450d313e8e06982b701d93ae62c48fa28d3b079c34e44379fbe3a3421b80cd1d713c162c48f049f470ffc782c0450781126e21f84978936125c2784437a35e3f4c7ef8e8d1e0a0f841f48fa3007e10da782cfdf1d1a3bac7d98fdf1d1a013c7ec91af1fa6163c7828fc5007e3e8c2b3914b235e3f4c3258fd89dd7032c7754fc5a2723e8c7e283ff086d44e68d78fd30ace3f7c746804f1fb2163c78290f1227146be8d784051f891f6e02187da8fc300fc3f0445588a21152876c59921d946be7e291ab8a6e131a7c7c1f50afa18ce15b818e8c630a8c7c7453f8c6214fc3194f8f8ae605ca7b8c3e507993d4620b85e49e5f0a3c17d4f05a35646bc7e98fdf1d1a072c0ef81d71ee23e3c7a8906500823c14797508da11a067a8d7cfdf03c63a328d6c5b3037146ae7ef8e8d2356075c7a851ab9fbe3a348d68f8f2356072c7b851ad9fbe077c74651ab837e3f7c74681e31fa615f4832818f1e5e0adc782c1191e0946a60309122886f10dc1de51a7891a469629b84c49fbf3f7c7e285352347101c26340298052087c0b851a1891a0f428cfc057059606728cec0612251466e2c3818ea333137425a51978eaa1fa42df519580b6167c8765193a2ce1d4a8c8c05d224143e62d090f8a31f00dc04150efa1de0f3a8c6c4070111462e01b80809f6711247d951898b26074c0cd51878b3e016c123879ea30b09648c1c5ad2079411e2d89046a30308b42f09172a2ff0dec1cb517d8a4e1cc43e7517b88760f0a8bcc2130abd06f60de9174a2ef092c31751758a3e05328b9c093042d45c61ca916f8a42055a8b6c5a10aee193c2e6516b80be0202379c5010de5445602b9114a2d319ac8a651678f32429a8b2c13309e115c62b883b6a2c7067487a83cea2c303f41e7515f8a3e0e0c0a6515d848a066a8adc0390af60efa8acc1fd0111450e07b83d0a25b00e488bc063010543fe14880de974f2e1c07f8ba6a1f319542e550e583e242d60308084a167168c8974f37852a037a412c8251e7e073479b50b1a1f20f3a84fc4190131402e1c0900aa13341642b3802f0fd240941db50779fce04f2831c053048a164c0cd50598ace16fa824d0a7202b43d48804f3b80aa3cea3cfc79f214d3fbe20e801e9e77429c2cf82450f3f1e7c3b0819a904b07840e48f3a903316cc1ef48119ffa450a405c5b12161200e2c990988957158c25548018b2e43fa3fec00721691fbe02290b28fcb019482447e380ca41623f0c3a122b117ee32485fa8fbf016c88b47d7873643923eac05b22591f2e361909e8f93056483144cd8da613323e3c51320ed04e60948138827f04a409f46ed8da61bb20b7c15902dd05d60ac817482e705640b943b987320ee23e2c3051fdd05060948140827b04a409e413b825204ea0cfc15b033d065e0ad8196879f0e6c1e7419b82b6066a0ccc15b03311c0e36a87028e131b5438447058daa1c12380c6d50e011e3e36990148dd31b4c37443d187360f42375c6d30dd51c1e36a87068ea31e3c3a847458f1e1d1239bc78f0e6d023e3eb808e8f871f5c3ea47b78fae1eda3a1c7d70e851c963e587248f3b1f2c3ce47ab90021eaa3d2c8010f491cd640087348f47202c3d1473190321cc238ec8190e391ea640c87a88ed320943b44775904a1dd223cc7fd08f10a363fe828c8827200c2094001902200022edc7ef0bb515063f285408f5b1f8c2a047a78fc215023bfc7df0a81136e3e484da8efb1f1c26d47698f86136a398c7c509b511e63d6847888271e9c20943498efe0d2238ec77d06910a363b4828c811f1cc404740018e3a0002392c7250001440602d9100837b058c0de50cf82c2433a853c05b214d1be636c86f88e470e843915069874241a2822c06b2089419e2d39066a0c3019c83046778db619da10bc165042d06e60b181b8836f058c0db419182c206420c7c161031d062e0b0818a831b05840c641b582c606d21dec3a107790f0e1d083c28bcb1b742f246f78db21bda37ac6d90de91bce36c86f287bf0e8c1ef429b82ce0a6a23fc3a708fd06260b081888df71b6437d43bf87420efa1ddc3a107750bd603482f4902716bc409506580d24192816c06d2059412e1d0904aa00714148015159886e0efa8abc351069a0be284cc1cd21310bfe1fe83a3093e0bfa8aac13702ad3fd61c08ff4a2131234260478380c207b488447618f061d82255c1e1095544560e89114a2a70e140ab5151806a42028a7c05d010545362d486b6a133056c123864b2131425e84b85bea07f164484642f582c60bd481f514ba1e216fa8a4c4eb0975451e0b182e70b6206da884c1632211)) (q (ReplayFast.packedGroup 6 0x9c454f46718ce2157a9a5c06103694d262f386eb09fa13fc65953478156330a9a2c097042d4d0e142827916d14d06119933f855a0d5a99ec12f05894cee13f828515f54ce61b39000a66f1cb41c653358a2a04fa999c36b027d4cc60558234a65f02d4976532b81564012994c38306ad4c8e6788c9306ba26fc4dd9323265633bc994878704fe09c413c8aff17a62db4301860d26020d94996c31f07194ca6649835d26514cae1428c92a653205c8ef8cd8a49b17b4926532782fe0812992c21123814c8e649932184fe09c413c8aff17a62db40bb9314a63f0a14677531d86a208da98dc12f057d4c6631a86390abd4c5e0c29315841608ca989c6370c76157a837c6d520dd4ade2c992b6a51f0d7494752d789ea121a919c35f246549de2c29276a43b0ddc90e52938a1a3fe22b9c57325ad3dc60278f70a2bb1454949513180ca44c236bc05322b911e61cf84788bb71b5c2ed408f825a023a146c15f0519104e1ce8412a60f145c98351d786e6475a95dc06325754b1e2d492c6a373016c8dc418b8b0e062a911c4fd244515c60178570a473017c864506386c648e2823c4a3208d3f360e690628faf01643eb4f879f9a1b0c3638f86a60b147c98252e38b064b8a970c2b525c14b7e2c292dea2b7142437b44038806456a40cc06d1031433e02290cea6231b6437d86150c0a13c423d855ea61f0de47f388230a2e4c1c09e869f01de12d2986c1a520254c2e29d846ea613092c92a530786f21c12865c1a12195475e28991d68a5b17c429652778776141c93b5305870a030c0a653038a1e149a980d2fd0abe1b6c1498ff2a5ff0a4404852fd834a18ec80952fb9a5613c297cc10b22bd41d683a813ca5ef145407b813ca5eb149c8368704a3830e048e052f386a247d60bb823281230974130809123e94bc61ae91dea5df1a1415452ed81ea04e2975c067217d4ba615f92e781d242b2972c17704094b8e01e822f03210b6e2bf92a485b30b6c19f82d8a5c303548a55189809a462295dc3f925754b7e02183c2a5bb127c35d50eb8afe43aa96dc6ef25b314d438852d7854e05ca84bd09703354b5617d902c8f3f016c3cf480180b62002969c0310aea05c2968c3d70b9542a600990a8a59f068c12d52cd845e07ea3cfc59f0f3d45ee2c0803f22f54b2e21092c98ace0ed2963c5dd0ca2190a961c3f125854b1681786eaa58710d482552c1807a4b02956c57725594b062c1822f03194afe0798720a57b1e340b852bb8066021295cc517027d4ade2b181d30b7d4ad67f4838ca35b01b48d652b38a2e48447f29078a5631dec3e652af8b3e0f42956c65b0b994aae31e825ca553115c12e51ef8a2e47ba942c0412509444e3cc91129007016c4014fd983b23f62953c04f079d4a962ee909ca5470e841d1840ca543060c11843bf8b020ffc21a83bea53f1d7c3ce83d0954f0b3455347f5884a0fa41da47958fea1e541da529d8a2249ca94dc5a703714a6624f82faa26744cc0cd5297874611628cbc36b07191f260ec91970f914a5602d83e310054a4e07b813a83170ae40c55291874e0e8c259528f89f24004375528d86ce0b4c1c687790f114a2e0b2816304b54a260818109003d4a1e26384b6a50b0af4934528384220982940c60b0c02157a93fc68f0d22157a93ec50f23a217de83685268a5b17dc2f5852ca4f714342878c8ca4f3153c2a18698a3a30dcc8e85035a06a14aa39bc7370fb149de2c287db078249d6053813489cf13ac27384b4a4e71cbc09f527190463f9c1bc9255027e18a40578458a293146c8a48458a4df068412f452d8a5a16fa936c509204d49ae0d081faa4d3161c0c842638a360f7422c425f84c60d3412f44cd89ee40bc266526783420bf2932d07d08fd2f7618b830d17b9498e0d091f7a2ae09728edc70523b60c5c8fb5261813610b292fc37d04b949762d881b6a4b713e43c7525988fa037a92bc06703691ece3d9881aa4ab0de428b8706a4a7107404c52518b0606328d9c57f23661882927c0d501d912762a7849ca49b13fc37547818daa1aa414587810e09492e0d181ad065d492636591db0e0942de85b870882831c247f28140a48f02bc82152458b06062a921c71d0eee0b4a920c8291036474c26486eaa47f18ac381523d89ea148a91dc5870b061bea8e8c50f23a148e62fc923789fe1bb291ac4ff099948ce1a3821b055148c60d1801ea45f1a0c365510b8afe442a3d9c7b3090d48b60d690caa4571c943d652298c4e3f3a913c60d0c06157a900c513240148961b68704a4470d8434686e8a4431efc24a480d8f86203290fc177057d48763158706a4373fc437452198b020f0290bc69f242b03bc17e5213834e0bda908c51723a5473e27e86cb239e1ba23b7c3610ede1ba2907c3710a2a03fc3568141241b0b5c905c7790e9548162809204a41316b40db52078e5a203a902c70b23e5480e40b86e8a4031a9c38251ff846247f62c1818ea3f71bbc11951f982ee0b028fbc6890d9547d6033801ea3e7184481351f186ee0de450251ef86f21c148f6cfe5027d47ae83e8698a3d3179c11a476f8ede0aaa8f3c8170f1d479616283510465478e3148b8f015e42ea8f0c34d0465477e27e86830dd1477636591db8e5620a28ecc37d04c1475e3588704a3ab03f416b51d386e647463548704a39f1cac40d47bf8f7e) (q (ReplayFast.packedGroup 6 0x196c2a7855b27bd514e9fb816706a20a449798fff0aee196c055809f0c3a155c2a693df803e01f42e54f0f80be043a256cf0f051e0be417b93e127be2a7c0a780770642340c2ff84ad1c1201940648e16a7bf3c3c14782f9029e4e2e1379452895b0a3c9d9941f200e0d5c9ef86b30d6a041425690ad0a924e2a9efc11121924f7c16181852051514e34f93c513be47bc57f4f0f872e3c3c0a79459153e2e345068283179e2f4c18886a923de032c7298661039a398a78dd07b218608d2787d4530112514402f805d28b62a7c5c68a0d061e03d478781cd08123c6aa2dc26f157e4f144ef80f506263b22a2cc26f28af2afc9e289df15fe515635491eea8a751449f7c05f27dd514689391230102060c15f944f86a208c29fbc177006a00cc9fb41c7838e3972a26c1850af20b02a25cdb51be607746c5544986ae13bc04c54478b62019c0dc40c7818e3abaa22c05d28820202a21c5a30d71510600280c4a87b50f45c6543f8a2e0de478f813d059a1d3c415930681ff14541bc91d701fe4efaa1ecc57145e316c9ffc37527fd50ee1bb9200a87301dc68d54378a8e1732a1ac30f1ec14f8602f93e10101076e7b08e5d03b63cf2a19c2fb0b6206e4a18c06722e94f860c193e0a85f06d492b942780d245d2a0fc18301d60afaa0ccf8b1e5a04747435417814a5062a0ac07918d1503602f8114a41732cc6489415071e505c6598c91282a0c8c62c8303281a29c407a837119e250a49f686a90326482a950d2a101015076061825aa82f32cc64894150652507aa0ad41515fa26e44db8cb31922509c1bd8397282e50740d78ff50db61b742af93170e21505e6598c91284e0dec147941714e20be4a18942f17a150c634f820b04b602bc8f78cf0a85f50541378afca85b019483d542ba4aa20ac3a793eca853082c12d9013015e18a49a492b8a84f32cc6489415282e29c4a0f837d072e082c62c8cf10e221aa48f780af0c7a0982a12d3ff19d91cf67fd87b10e79508e0038114a84306bc12e541799663244a0a94172842507a950d1232541508610585fd0e21507e57e941d84de2f42a0bc37f072d50566598c91282a0dec1cb871119e205dca0a828f057e32cc648837b281a29c44dc89b70c9e2f4405a91ef0d3e0bec17c93df00d206a407590ad28155056a068a711966324462c94172829506e36d9370a83304bc04f9373057d505e67887110d5247bc05780b517a20df431e9030a7373ffc04f939aa82b05dc6598c91072e504e1a5834d28230afca07c12f1ffd5036659814f1921502e11983570db6489aa04c20503fa018485f518380c2460a9ffc62b26ae4d267f29254a427041c909532d8eea1cea659c38927fe32cc1428cec9967502c1b68cb306ba5024996817704164d22a05d3ff263d50269ff933aa80f144c90e5405a6d202ac15b8230a80743648b55401841617f298bc60d262d4ffe65993fd84164fee2fe8156a69308c411980ab269117f61c285fca7f302941184cb3996609c45e853e9a3860492991c0f505ad32ce991836d06ba32cc996c8210e5a4cb2659d34d06ba32cc9f453f79ffe4fd61a882bea7e701e40934cb3864a0a3c8fc86790dd21b9c27f84fd0bce32cc9f8c0ab27a54fa618f935b06ba0e343c3881704e24fa29f7c05d22e94fb628b9078a7d701a48a453e9a5e22efa9f3d25d205a06d403484b6a7cb01dc03c8ad6838f39440e38e888c9f0e041058177064a068411990130c9e07f29f1c36706160e329f0c035057d4f7e14880d3057d4f761ae86e8a7b727dc9ab8b12a06f082c30886fb057208ca2ffd39706ad17f631e90368a7b17fc29e85fca47f1aa491f53d98c224bca9d3d3a70e054f5e98993d5834a0972063c0c71cd54f4e0bb8238a7a31bec93f93cf84264dd2378c6f11ffa49fa9e6cffd20e54f2e0be82bea79305f416353c78dde0b1a37cc60f0df14f1654f80b513bd20b699b882ca7634ec459953c3875610aa97fc34b06a24bfa9e0d307277f3f9409e53bda60e470c09e53bb89be13ac21e53b982ce4dca9dbcafb249a2b8a923d255248e4ae29dac34b057d4ece36e820f06ad4ec690889f6a6af145c9ab53af80ba02129c4d389179d4da60559368a70b02fc9c253ad80ba07ea9d5c20704654ea6144877aa74f0d1c12682d4a74b0dd409f53a3902e1baa89fc0c1227d4e861488ff2816f02f405b539f98fe473e34191cea4eb03ac93a5335816a0dd499a467b8cf644429ced0c3000643029cdc0a5003d4e6634982c0a7171a4c9c5539784524c6a9cac69305854e4e07480eb003d4e461b5831f256a4bda9c7c5dd04654e361a882b104614e2e16082c3030a04c47fe855ea71302d4537538788fe13c29c2c0b9003d4e0e1428271179d4e061a89178a6ff0d4416040b7816e007a94bc3a5252d4df662780f7145d4dee27e86eaa6f30b04161804103194dde1858b32a6eb106c2f253738522007a9b8cff3200e0a4c2af536f968209ac5ce536da3be31fa9b5c27715954da62838134a6cf1cfc0925365834602f412f536184ba4d841304417882e106410b5179a00e45e41ab536384e209e4589535b86d24d6a9b0c06703754d7e13f827915154d761378acaa417482c16c535b86ce2e329acc29306ad4d5e05a813ea6ab0a4c162531da63a0b129a9d2b520f14d467fe90aca69f005408a534d84fe) (ReplayFast.packedGroup 6 0x1aa4189837328164f04314870310521de416b93c581de4c129e0c37d072e1b649d0820b21764d842a893c4a77f4db41be82db072e1c349df86d91fe60a4c0b393a1041614249ef93c10b5a06ec00993e10466185c95253e18526061415992a50df54f7e0c193f8a77f082c12d80c3277d4f1605b8183046208cc09793c6a783082c1be90bb26c2154489f53bfa8de5074a14536d85b64db49df870d28a22a7a9dfd36d05b62a7c936861128a14e6e2d68642a6db0b6c9b683970e1a42129b6c2db072649b43089084a6cf145c1bc828f05f23afc9a5c69f01de4f02905c5a3286e1ae2842c26f28b912b62318ba885b70b6c256837d22a540ce04f80989d2f077c0f181cb1eb932ce9b3874a895b32cc74b8c9305b60d341a5920b20660e0c61384ad060644140bb8fff046604bca0285e70d520b1463a867909fe421437244ad9d2e32cc16d834d069612b4882503382ae3a5e16d838f05b60d341a584ad05b60dec74b9257036a4d2c034837b06fe40cc1c9936d278a277c07a8ecca6db09bc5069461153d3a5e16d834d069612b416d837b1d2e40ce5c6826f157d3fde9138f17a6ea157a74bc2db06fe0e4c1bd8e9705b60e4ca1a82db07260dfc1a58195141a0c3c03b80f51e3e4f847354e97a78a277c57f91ef01ea3a5c3f28ed3059a3b6274bd43f1e2d12b60bb941085b70b6c7fb815685b74db474b8cb31fee25444aa84ad041640cc2d6947328364c142a38185227201a4119823127360b6c99e5033a06612b29b6cff702ae3fdc6598e9712a22554256936d051e06bc0d08ff528e22b2c35f8185289a512a9b6cff71966324c61383731d2e064c256820b241650bc13086290d521c0c4138829102e1de49b6833706260b5274bccb31fee12b474b8a3f283a324a950c3790a2e4efc92a516d85261ae27fbc4ad1fee4f7c1948323029e51e48b681b10b4e515c1058329254201dca3b516d86520c8c8b654738dba51ca8b6c1bb0026082c9b080610c7e515ca0d8185046645b403b8e8903b23942a3cc39527bd51de68d8e891fe607641568e50a8e717749a053df9fee058c256820b029e4f7c0bb81a11ffe068ca0b94699256217495989bea7bf12b41cb8ff702c64f7ca3981af1fea1c4498b946928e151d63538c4ea8e712b40a78ff727be0e5c0b1820b0e22515c31e90bb26c215442d3807706424e2c73193a103b244fc0c18e44a8e33fd436d86dd0abd51be1418a6ea8db4fb44ef546b825e08c2a0dd41b213951a644780770642340aa18c069260950be06184ac9fef3a5ca178329064650c4256820b04b6030410592a11fee515ea058afea8630e54a17c4ad072e404c31e8710a8530a0c677541d86f250a27fbc07728be346c7fb52e79cba07347444ebf851e0bda74bc4ad04165072256c4ad25ce50bc0ab8cb3095a4b9ca178b9d12aa515c19281ed03de309c64987150d5209cc64794692862058c81e90bf273616b47028e970cc60d5c066822d1d7d51a685e81431de2032c74b5457a20a50be1948323285e515ca2cd4671719515ea2b826f15fd515e137940b93be4acc55f53ef80f20492973d2e728ae055a973ccb328ae2e741378cb328ae2e74256830315960c94613945925ce324c1b781770d5209cc64793ef28154b9e659945728b212b45ce8c9315960c94613836f02ee0c0c3548273191e4b9ca05c1ff0b6e172463486cd0e5601e44148e5d048e1c0a973cc8f15960c9461386a912aa25449cd817728164b9c9b48c7508c631a4041803918fe131c1d58fa0a5cf00d4973540b86ae502c6cf8e050b52091c6ff5459a8ae1c529cdc35105224e6aa2bc4ad0646515ca2c84ad28ae053c1379467941a4acc5e95465a0f60d5aa2bc3290646053ca2b545f9cba0704728545984de2e32a19c73f0245509e71382451cb94fde1158356a6bb346c0658d4aa5d3208c8eb44ad996612b44aa895126ba44140bb93f7051e069c15f80eb25d14fde2568157196612b49ae910502ee4fdca13535d895a4d740bb81fb02ae4fde9fb8cb312a225549f792e982ee4ba29aeccb3095a44169ae8b9c9fdf4e148ba44ada4160e5c2568fef02ee053ca19828f034e47e415f8679283e04bc09880e91ffe08e41aa90ad0bce4414477885d1ffa266c17d80b50a1613f4077813b0e8e1b92a19c177072e50cc1029459057e04bc11c865b0e2151660bb9433040a0d449798fff0cb602ac09790eb058d50ce0bb816300c24fdc81e855125d3505c7ff835125d1509e10285a7284e40f27f7c4ad072e50cc9ef9459051e3fbc2d3944d28bd3fbea1984ad27be51641478fef153e01dc9c585ff06ae41841908e17019238229c5cd0303c234427f7d3df28b20a3c7f7806927160bea7f7c39727be5164147941f037216c417d826f1fdd518e26e84e108b13fbe07781b90b5a15448d68163278a277c1ba81390e9e20aca318aff28762bcc28d81051fde1162a31c9df1e36197c57d93ff15fd51660da806928b22a7c5c68a0d28c301dc18780f51c75517e33085cca8bb0a0c5e7542780ce509aa19c4ad285e0a3ca1984ad285e0a3c8d680690286051c08081b90a9e15442a185ad28a60d5c85681832731516e20a8458a8a713bc22c545184e609bc57d53df80c25142256c397095a05dc0fd81fd27ee05dca2991f9057e15e409780e91ffe08e43498165041a)))) (q (q (ReplayFast.packedGroup 6 0x98412e94b300ce40eca2b8419275a437c2bf8eab1d3e046c75153ad812200cc10285c50d2510661a8826104ba019c148816728d2179c2fc947b0a0e49d47a892ff0831434e0a7946905b652b4046837d29724dec86980e9025e4a149d694bd297e15742a58692a97f440c00f821106ae52bc2bf8d31043e360aa5ec5f908be51ea20cc01f04221064a5794bb8b0a10f29d6c1a3275a097aa5cc2db029e52dea56945784ee515aa5ac2bf292a0632a58d2b31255434e0a782db295a52cc15f816902c25254046837d220619e41b194af2962081c37390d3044d52ce04d809d026a141ca3d54b1811a0df48819495057e0584a57821126f60b6c0a794ad0bf251ec283813508be02b2a57d35904ba06942af54ad93ee2ccc9598b6ca46344fc12d9253246150ae62b8cef285629baa55c5830c3d4f26a5583510522098489f80eb279152ae9bd910305860b04074817f227e157ca54c1a504bd440e36e9102a94f094c17c54a58c7e19042af54a3a86e097aa50c1070202007aa4fc0c3260a5276a19806904b5526e12f9283035a007aa4cc1a126cd4f669ec8c58a6b31b6c9ac548b807600f4163545fa8be2a2c13e8afaa8bf09dc1418b68a867098412d85ad03754f6e3418b5c9f8b025c7e245f380ee2a2a046c2db0be6023293ac50724e912b689391230269023604682db095a055a9d8d3b1162512b619484aca3ab19ac2ea86928f7f1ab48ea44918f7e12429e5c47d09e14dee07593caa6ef4ddc5a0408da6f650cc16d808d28be1c349ed54898a36516aa19c08d28be1c345e782db04fa2c4aa09d4330e954fc609793bd8586525483e8692a6f70b6c9b151b18cf203847fd4985930a262400f4ee18a261ac48eb847301fa488245fd49523620afa046c2db011a17ce0a79362811b0b6c04693f104d617ca45dd36d282517ce16d808d27e2517c38b8bd1141a2f4c5e783630bde17cc147837b012a2efc40a937a8be702345e782db27e22f442f78363291217ca046c08d02ad17ce5068bd327da2e3223bc8150dd1025628b837901290ece40a91de811b0b6ca4c947d011a522c5b5408d88be0a3c16d84ad011a09ac5068bd3176a0de428b9235102a02567f388232779023614782db118222fc45d88bd162627dc5b68b5526da02d49ab936723de13fc3a4874b0e9e069c34f86a10d4a1a9c3d888170e7e20ac17d8b6124aa03bc08286290c5a02545ae86830dca17cc3d68ee101c203ac2458121090e007c1d9807308ee02343924ee1826a0afc27181eb06ae418423184c71dc1025628d812f273a0afc01e81eb015a3b8404a84a108b151f6a3e9458a7634db49d8549986ca0dec9d8949784d65162a4ac2bf0b0e0b0aa2fc2db28be4d8aa49c69f097552460a38810a91f118c263539f86261aa49cf536fa4a6007a909c38324254ca61479328a6c74d8c9b7548d9fce4572a45c26b17a152263a488170dd613f45df53f1a7e22c4a1a4c74f0691521e160858326f152161b191dea9070eac24184d9084d52060fe820500c240f220bc41706ad51fe9ab932f18b5517ea2f814f072e0dec16d947da6da09ac9d8547b998e30fc9598a54a8bf0e5c0a7945ea8f30b041ab817f0bc21882a3bc5050c1e1beaa39d20110561d3c97b54718b92080aa37c065021d51ae1908077024d4e9e1b788230eea4e9c3bd546180ba0202a2fc37b28b1517636a86d319e151560388120a89b1474085814ca89716bc35c543f86de0ddc62d54378b621ae2a12c749102e1b9aa09ccf1284a29c29f8cb6d13ee4ffc5b453db84e609ac5b453d999e2515453853b196da4f6c7f293b0a6db0dd41bb8a72895b12b4135826f151512b654f827716250b6e16d936d0a1212b48ad86fb0bff184438c44ada82605dc9b682db095a4c5437785ff22a644d22ffc2db282605dc25693150c36181c308820b04621b64348868f26da4f640ab8385200e17fc14289b4a7b325544a8855f034a07f42e1846e895b0b6ca0984ad0c364fc2256c4ad270612b49b6935b973a09cc647532189a21ec424344ad85b619e4a09861127b250fc181832526b609c49908bb5177e50dc5c684fb100a201c35488230f621c142688483075612b29ecd41302ee0b6c308823302ca0d349e9809f014a4f6433c936d12aa2e74649943f06060c9415d8c270d52055c3658805104650ec643928924b23fbaa1fd41302ee0b6c308823327a64f649cb541b885a1364243507588e6145483a533ba6762b2c1418c8ea6a3051c083810126a1504ea0d936d05b61b64a098ff5066150de5c6934d17a550d602e806104b5506ea09936d05b61b64a1a81571fe6401c284941b056a0acc09a85ff0a3e3ff22ffc6d90a1217fc303820b27be4e8405b941724fe06c412d5435a8264db48a945ffa85217fca17c351056608caa14c239057a04d2a0dc5090db21beca0d8351285251ac16354298562503aa0dc35704560b02a09d36d22094d3635486caa20b4d348825411857a503e1178134a6db0b6c9b6832928220e5c0bb94130dde4dfca0782c6a8274db4194817725e608cc9cb8238a82305dc1949412a8171c3430891e1a3c20e5a9b6d36d072a0b6c9b69405871e44d636c850922b649b415d82af226a04d2156c2ad27ed4f8638693c18c2249b29dfc07728bd4db616d86d926da0df47f990071fea0a249df8aff157e) (ReplayFast.packedGroup 6 0x522e2be818ea8f33f9c411809506a2491aa3ac1690551515e2be82388e8f1d1c3c7545186ce0e32923c379248d50c62a18694a85720543c7542384164d9e1c2949ea5a3081c3bd522d86fa0e5a751c08d182e4ffc60949b5846a08cc408c03d2335177ea289085153d0b6e0ec81d71cc50ace159947518b50ace35486ad19c9094e9f68cee811b0b6c129808d2405052ea599423015902364da85df05661b64046825302ae0e14803850905b62044a3b86fb0c161804328936502963a8c09a80eb01d248b42ad85f29d4704bc751414b870a0d441488261295e002c0a54ea386ae0b14108817d0159204612982b3011a26d436c81570a121a3c34885f28bbf0b6c04682b304a6055c4da8ea30db20e14803915b24da1424347869101864c1428f8ffd294a529c31085df1022454e22c83d308dd3a8e8ad86910d1e49b437c91ed0db20e14803850925024c4c0d285c122a6097c09a90e1218205f40ff45f38a3e3ff42f949b584a650c2402c5df08b117ce1c285fd289206949c0425385b617cc129832928bd094e046837d05661b6480385f3136a0a3c1ab82110a12053c75181a126f64b449b38805026a03a400f825321a52016147812f058619e413e8804a6cf29bc9b38ceea5a321749b389bea463521c37d49b5811a0df415986d9200e17cc16d8ea30a12053ca56942b06a20a44968813501d609f44da9230a5a351e4a15829105260acc28494b7029e3a8c046837d0db2401c2f9812f29160b1c0bf83510512515c12d8261034607a4a52903b00324b444df5479a8560a441a882b30a123a8c046837d0db2401ca5e9479026a03ac9185479856652f4a15829105260d44a5b8ea3011a0df436c9007025e522c04882c702fe5292a15c2b30a1252dc37d82db029e52b4751808d06fa1b6480385f306ae0b0c9bd9479042203a413e89b518ae29bc677942b003e03fc3148ce1082a44fc13154b78cf20b6c0a794ad0be652dc13e8c5714de33bc35493ed0d961cac3a554b785b652daa5ec313125552e601a81fa8297052c7fe80b6a96f52dc13e8313166552de1898c569d4717cc75148bf825e22faa2bc0af227e2174495920f28ad52ce00680030159529e982851f082a116427884a710214b46968885d125603fca2b52d1803e44fc0d1806f04be080c2d592d0a7a31bec348868f294a09740d293d0a8db105422d83c120354f9628b837902794ae61bc92b88be702341be82b30e1a0e5c1948323029e0c0c16d85f304ee2afc4ef8aff01ea51b43a5873f024a118c9f245f393ee2db459985f327da03d4659549ba96a00dc15f5499a1b24202a34c38d1fd24fb2a2bc9a90a363ff29fdc1d11cb94f26077813aa67b0844050909e9d3f026c9e442b385b60acc74f8323064a4fea74fce9f267a0b6c901807928ae09e42318b4aa8af480c2319414a67b3a7c38a933ca893030c90d533d85663a7c1988157011a0b6c90180c308be17f431e825f06a2084c0f681ef03ce389c33180c90c4a383c2bf933ca8630b6c9fdd35f26d74dac5a053db81fa03d453353c981c204d274fc2b3029e3a7a9d6c629015e097a9cfcc5719de4acc537521b8c7a097a74fc3291d3d437e39f874a85670acc90d90dea45b007c05b82112891486e147808d05b648b413c935f02ae230445e90cb26f6486a916c28f168225544a882771596432c9bd81572437484c0a18101264a007a86fd0df05660b6c901d343168209f464750dfa1be0d4415993fb0119437e15982db21be2dac13c8c90a1bf023431e82b321be023416d920302ae48b42ad85490aa2486c460520385660b6c33c920304f20d8c613939f19254dde4168706a45b0b040b082c301d203ac04680b72506097ca18801ea437486c881855f04f2254290dc27912a9454e9b780eb22a5480e5a0937716662d741b3835d09fa486c1c651ed92aa09e4460515381d202dc941825f0362007a86fc2b322a602321d9d2030e910ace1d9808d06fa0acc0a78a7105b62dac6789367034209dc57e4fe58422494a1d9c08d06fa0acc1cb90df0e220a3c1608161058603a4075808d06fa0e5c0a782db1fca47b4916865507660684865817f05f2080c98986b324710ece1b183b2a45b0a3c16081611d5547b616d93db1009437e046837d072e1c44046837d0566437c8f68397029e19543498679100a02342c3922d034207f2916c363051e0ece13b83b2a3db0a3c33594a726b10ece57591ed0765437e046837d26de48b486f536f82ca058c12e522d8ab6152434950df811a0acc1be814f0cf220141b1828f011a0b6c86f80eb26f60afc01e813509e61ba440a827723db2bfc04a89dea1bf0a3c75580e9292a52d434981a10cd60be2402c28f011a0b6c4fb8b6d26ce02540d0873b100a2a2c2f9832127d21b2a129c27d011a0b6c4fb8b6d26ce44fc0d6825326dd434e0d6922d00ca097a7f2c28f0a9221744df949926f13aae89f949a8567053c1598c5914e20dc467885170d524fb47f28704856702341be839705661c42751c2db28bd0ace04682b30c7a053ca3482db295a02341be8ea302ce0a4c9e494569d47053ca34808d06fa440c16182c101d603a40b08e9f02fe52bc108801f034644fc12f4e9f85b652da159c08d0c7a0aca20cd25506f2145c8f642b3829e51a416d94ad011a0df4869816706a20a4c14882b50566)) (q (ReplayFast.packedGroup 6 0x234154950b29aa02340a7837d245a0c0c23b88090dda082c91f8db3051603d4a64876b102a3a8c6788cc706c21a142f394749d4703d414593ed0e961de416981930c7a404a6d9cc5b25de542440a480986e20de462d46ed811a53540a7837d245a0c0c23b945d1012179c6d98e8d16da33c41af8685284a03d4145812920f204e426480af0dda535c40a4db38bce316c62c8db30d0a18f440a8fe72a124ae410980af04be117c0f686250afe032c74a480982520c0ca2e8809051603d47468b6d06be3a8c2e48ca900f2049439d92d129913a8e31e86629d1b4fb43a587790d524832404cb330c7a198c2e481f903ea3f1472882211d1d11de50e8a7314e23a8c40489f70bf2117c52a42a9a8ba053ca6a808d287e11dc18194592a160aa42f38809025251fc3a4874b102e1de46d9920d05163a349d886131d813a36104835f0e3920265398a71145e0d8434292410d522022154c08d29aa053c23b94592a160c0ca1f949727620aa42e481ef03f207d41198239040e02ac746812928fe1d243a588170ef24bbc145920d0d5233c436983610e394bbe62c8c3f246f13fc3c74e8da646292403c82471cb90aa6046950b0cc618a4991812928fe1d243b68e8d19e2316c36983610d0a0a2c38e93ab05513a369a4947e88ef5354a1f808d029e0e5c1a694592a160c74a4b93b1247e3a342f3847728fe1d243a588170ef236cc9068ec18d52331e6788cc706c21a1491b4db398b20d8434286e688ef29cc5388a2f14aa0d84342828b09fe36cc9d384769d1b0e5c1a694d5029e525c9d8808d28b2542c18e943f046a08cc04d812f02d23a342e481f71d8251fc3a4874b0eda1de49ad828b241a1aa4678836125dd4e7e03c80cea6b73f147354ec1949201e47354e8d811a542ca1f86630c524c8c05a947f0e9a1cd4067807104063a342d6903d1d8201a408c8ec8a64729cc5388a2f0d0a1aa48ee8702a47f184c998520d85160c1c9915203801e03b27e2c07918651bb61b086ec86930aac0728a5e84a7150c2c19480848309047e2815724da456c36c808d0692181ca6a82530afe0df410590072a1a0d5c337855f034a52948094253811a53bca73831d287a0234129827328cd0d268ad8679011a53541a4837d072e0c0c9018b6d182e29cc62d835f051603d466c80e5024652dc1555203811a094c13e94ac84a7304c5378c5704a60a2c1bc86a901ea48321a4d4d522b619e49ad943d287e0d249019467063a1aa491f538986f251ca8a9c51b22a54d6e5b6827d19dd4d2e002801501d90d260468c1318ae0a2c1a45203811a53b21a4c6d5011a2da45e79389182629bc1af820926da4ae409483489f8b09048ad808d029e324c9018fc5184e545c354935b070a082c9ea832d1f2d3f16120814f24060234936915b0afe1b641c1935b04160d5c14b86989177029409a42419f8a09040ab42dd870206841bc851721964d2c17c4241811a54e4a6a824119e222ec60a8a7118b22f4428b828b06fa50749ec8193015e1aa407a90bb0c520b72120d4d5011a09041be8397273e542c181820b28f629cc62d8685051603d4a649502a8f70d84181820b1d465074a8481e7102a08c492680ab28f53a8e51786850d520dcc145950323ba541a120d4d51d4650f4120828b060e54141398bbe84833a8ca6a943d05160d84a1f86d319de2f3c9c48a6f257204a43a4874f0e3a20ac1209254aa735354a9c550b943a542c60b5539a95a09f49cf4ea3811a28747518b7caa6f1d243a5871d0ef208f41694fc5811a053c5f7920326b6082c64880c323823f12901c14f24053f167e28c270516541463f551b82f2546aa86d50d06ad54d606d84f0aa6705ec11c553182f607f29d5c169275554be2c1861caa5b005c00880c4aa571ab4365550386c21dac40a82a92a0641faa94c30705ad549e3448ffaaa4b01c403c81ff0b922fdaa91c5e7047154862db807103fd547e3418c06aa3b19bc34a551b815208c2a3ad4752629546633a847d05350c161829450aa2f3f145f7830d17bd51a61bc9468aa2b0a5c17c551383420e04a0e551183420e04809537786da4dda85bc3f901050b761b990b705b94a3614583052519543e36d829906ad54362ad801d0535542e9598bdeaa133f9c4119246aa0f1dd438182d50c52064c80955058d1a13f4072876eaa07179c0b49314aa0318a43804cd78d12335aa7fc20b01864702a7ec35929c953ee64394f98d4e1b2aa7bc44f0cc553d60b0816303f953ce2279174a9e305e40548238a9df304ca76c27316f953ae2a18642a97b03f4a5e54e9852a0beaa73cbd304e633ba9d3c6d50d524e9aa72c36d29c70c5c1c654e18f0a208c90054df8d5a0b62a6ec0f702454f5633586b9201a4f5290dc0af243553060fe94c10405536e314825ca9b319ac35c54d78eea1dec16982070326096aa6ac37b064e0e5aa69c689055553462d2855ea99f19e4a3a54cd8cd649e435c523fa3ba48faa1fd43f171a0dcc5e9500b8342402a8fbc38103420c9ca66874f10564c1c92a869f0c5247daa66c32706f2145c95c813d015e03bca65d4c7238153261b887751fce0b4c09c8193015e096aa63c3512195531631e926e9f8b0c1c18a8c2684ab09547e254c383425122a60c03724d152fe0c982d2a97b0dcc35890b923ad52de3a18772a94f0bac12d549f807a) (q (ReplayFast.packedGroup 6 0x25c1ab8dd11a1e377c6c98da51f2e398e0f08e62a92f1c34a4b55078af215f4160550389ea49f2a5bc5212a06118c263845f089a197c330844908860ca438a832502ae050c28494b7018602fc37d84b7057242fc0ff5503872a540a94ace571d0239c473692951cf9540e2909496a96f1c542849265000e03a4a5b54fb86521c52a79c4f909ea320a7adcf191f120b447ad47b78f6e1e2a98ec045263953be55293b713c94bd628792f523de53b61bb8373140125f627b84f512f9539e43882791101535e004800b277b49fc37d4a7f94fe2a3c54480ff139d4e1e9c393bca993143c97a54bf9d2e398c0e681e11ca5398e74b8e590392398a9c3c29106a60a4c9c354b7a18204d2a56d3b905860b040b09392a92f055c0618a7a9e733ce472b81c11c913ce60eb81cb1e71499638a947f0a12499437d548d8a224a74293837906e21f34a468c54a8ff1c5435f850909e1517e0b0945ea8fb09e4138889ca8f727d453585f914a546f62c191bca8f31444397813aa8eb001400180c4a8e751cc13f826f172951ce54b82711589519e19882c6a8bf058c0fd545d8b020eeaa2cc30307195136288902e9f0b3e147bc8f5b1efa3e0494ac56725295106288872f027950fe01b93aea87b143429354318286037a98ec03f00864c72a13c6832105509603280671d7d506e27c84f714b1505e04f900726e608a4a0b53d984d62e6a53dca7b27b1505627c84f718f14fe67f39078a6e7401c9b98356a7b70814101817d205a1164270843102694f669ec826f04d62a029eccb0904ee2a527b4c24b048a3da29ebc54f27ab150c349539982c2059c9cc53cd8b7a1b3a9ccc55d0a964e62800d2f106ba40029a2c555268a4d629dbc37525394ec63e687cf1fce205c41a8511027520d64278835246a21a29d5c4f909ee13d465b53a7826a007c26f80dea72b13ac22c537da6fa0c7c76a537d9daa0c4c1908ab89dab3b540658e60a6b70b0c3359348a6af1f0c2954a7b84f209c413f8a7aa69f01e41f55349a92a4e52406c6cb101a14aa9a3cb0906c62e82006c00d269d4d0e2ad85490d31480e901814ca217456c885926ca67706bc320825ea6470d5c16f825aa63f4f6c9be52ef8a124f32968c3130249335e9688cd718294b46342951e85db41841764fc5aa5a3f142af524180ba5104041520d8b0e1a6a901c2ef06ad422e83f946ea10b05e49fc4f9787ce4122177c2ef1f2d031e0638ed8a0ff005400780c48ce33ff433884f09f8b42a400c80c49f2f0364751c673053534861848f948dcf03d4a6445dfa1be04e2079c5df19de03cc1418afe8bbf03cc04685df18260a0c55845df81e64cec69086e70db2177c079808d029e3a8c105837d06ae0e5c19782df283a0a0c4ef46e78bbe34840798ea304160df40a7828315fa277c34283612a1220549db86e70bce4cc2676c0692075177e2ef86d901e62bec690808d210a053c105837d14de0d5c1cb941d05be0cba2efcced06c2348407986850bbe082c1be814f14de542440a878f0dce13fc2f3934720093b0609a8fdf04613a8e07985de9b670ddc9ab4d2181e6517a495c38128f11f16893829f806a480a120c697031200dc70440f384824c7c0df80f3011a24ac14f8d21050a304c62b835929ca1aa43c288230eea4c1c3e293c514dd348610583892382030c0ab4cc786b20aaa495d34301e5202602082308ef30d641ad8b228eef0e240ab474d82164c12376c10907ba01ba14fd38301e505ae1ae86ea81e7023412080f3192605ac14f874d22b649b40468bef0c222d041af8c270d52545c1b98e8d147e512433c828b03260b543768776853f0a7c3a6cc2719261aa4a8b8bef19221a141968f971f2a536433594308ddb31fc3b680e5055511dea599120868f16bc845416b848203cc0b594c302ad05ae14f816b1926055c0468bef19221a145ce8383068e17142e481ef03f2505474a94270d2a54740a1866b06010d1e1c1808d17de1a1418183470bce41fc40d872b29f6042ca26846308924a1c34f86ca868f0e0c33194f708c653cc97c84c505d2321c154c6a71fa105ae0b5829fa4da18449b1416b811a2fbc6488685063a189c7ca416981ca3fea079c08d29aa053c15486f924da179c308947d245a0c0c0798a1d182e2f7c5ff8b231012145c9f686a901ea02743a4874d0e961d3c3b187350ef220ac16b82d90e120d1c19b81930c52089c12f8169015e549406740f3a9aa053c154915b24da15fc308947d245a0c0c36c837d0c02142404680f310120a7c80386791d1a2db44df835f02d60a2c23b87490eda0aac0728cd888ef03d4094907902721354057863d0e3a097c3bb94be86931de4906429f90120c0c36c90070df2179c308947d0cf22ccc62d8c3f06be0d243a487630eda1ea43d8829f05560394624429f813a0d7c1a38227053e19e462484fb28350d2628b892b0c024ae497b813d015e313c31e80ef0a36097c0d290732502452421f907c81e71b64803926d0c02456c2bf885d14e628bc079816b840e0d5c33793d70abd03ce936861113ee0d7c37c8a55013a0a2c8ad867901e61db41a440f393ee0d7c354828b06e61b5442d88570476209c3bb82d705aa015c079819308ee1dec26b812d0e1218a42cc825f03361d6c390802102d649a48608d2088ef27dc1af86790ed60d22154c14f29aa) (ReplayFast.packedGroup 6 0x4dbc04852718a2e49c23c0c3730f014c9e27c92c4a3b70db48ed5295a7264ee4162517186e62e12761c4a11d853e7628d84c09ed34fe43e64ee386da0da41b38b929da33da476882471dc53c5e1b186e89d33143c28889e49cdb0d749d14e63a8762742513d1d1145918d628785110a1a29b22f2c0b5276d11161b592f6837b02d49d240978a42523c04b81bd0c6a117c231865f0cc217948b8870d0726196485d84451cc64eac5138a4f825e382a513cf811daa518c97281351cda0a3ca178a270a364f9c258869f252a032c5274e6d9e2e4d22513c2c3051e289c7cc8e6c888b111421f8e0b013e0294097813307464e1c74c83dd27713e1628d84b29e2f4e5c9ac4ed589ca4e52761c06b07bd2e9e2d9855e944f289c9cf80b5291918d632c85e508c6117c73186610cbe06f404b852102ae0e4c3869399275618d41018205264e05f47618ba69cdb398473e86c91d052e9e70584a7296610c405684590032024c94184e90a364dd49ac83570222157c14785b11daa3a047368e7d1f0a39c470e8e3f04960f8c5d34ed59f32032ca468a269d874e641d18445087e16cc78b8e0b1d3304cc9f84635a7563a6470588bf29660d4413081b50c693a6614788bf1c1518d629587cd10463e0412f8ed51c1622fc097828f0c6a3a647b489d124222a4a74ccf9d02363b0a705ce0b1c3a033474c4f1786a20a4c78b42f585ea12c28b8c1bd22dd2b7e27b84f515bd17960de9170842b08542f2531d8a42131a0dec65903794a5e98e83bc9fef157c1078ff6a06f0adca0741bd8a42118c26381bc8c6b0c4c56141bd829e06f2226cf99274d06f60de85210e2a142430886fb285250bc04b86bf0cc21134972939726524df2226c1bd0a421c5430886bf08c6025c28f845f252e0c0c99d8459081e138420d841d0cc21bec81b93790cf21a4415c8635077608cc1a6917501de113494493510d7614ac2da87cd0f9e1f443ec819310461dd4395872d268a13dc27a8cb92717474461d5345a68a143c9c5947b292e4e9e73694b51cf94e2e36a836d04e20e3419b833b05a61cc45c4847317154d169a28271185a537c6465345979a54ac5c9533b837a148438a8463012e147c94b86610c224de428486fb206e0ae4a148a7b0466027c05281ff069a0cc4a509174a517150c1ef4e0b8192032c70541bd8cbe06f2932c26b168d457e2879224a23b09c485fc279163117f617a915f24b917ce1a582c0837b053c2fe81bd012e14842f94a7ba05a4be440c45f38e2a1afc330820502fa4c9c32c845f0a3e142437d868f057a17cc09a93db094e10c497c92648bfb053c2fe46f1a23a11622fec659037a148438a86bf0a3e025c2848a7b0bfa097c982838525160d441088069268a22fc09a46358de21bea0dec5210a3e053c38a85090df60ae434786910d7e3ff40de86550c7218d4378909d02ca07fc9948330837b025c28f845f0a42053c38a86bf0a121bec348868f05760ae409a94b30cc2118c3f084c7094e06f422c84eb0836107421894d726760cc40ff85f3217e12c408a938b01963a0473f8e6d1cfa3924738824b04420f8c585538b9d96387408c8ec2a6774cec10b9328837b147c21f947f24ca0f6c0de44a7802a001c05641bd87be4be42538331037a07fa04bc659012d4de60b09378a5eb142437d4fa986da41ba7ced47913aa49f44f24a4fa5ea53ba513ca2724fa293a74bc379154929fe9c581df03c6369a43bc88304e221da226c0eb014a011a04bc45f1f3a118c74b83951cc60e4c38693ab14fe1484263844d0cbe19842248443012e030405d820b262e40149ef93590d2604bc09994ad05860d4c7fe40979e36019c10180969f3b053c74bc45f1d2d3e667cc8f9d07ca3ea274bc5211d2e055a9bcc16504653a5e05f80c30a3e14842318a7f0e2a1afc05781490a12401c7fe8e9701360294a0b852b0fa61cd49bc8325274d52de7cc8e6d296b0f8c7384f9987ce0fa47cc53a7819e4e9c1389497295f13dc27a8c70a92f01e4a3dcc1f24fa31ba9d3d3a7276313dc27a8bb0a74f01e49cfcb8724fa2eba9bcd39f28e54d862c186249f2f4e4c9dc93a69d3b416480c92c89a570de494e4a7fa96e1484231845f089a197c3308a7f28be080c102806702fa4304695870d1d2f1b640ab850901724d1409a4d2b8892113429087152756080c2638393029e41849ba820300ce08140be90c120c24d640bf945f015e14ac3e788171a560d5c1588e97051e40eca579291291a20d274bc0af1f8a06a42d8908b096e52347c28e9d1d2d3e1625b8e7f1c7e3a14738848f28f53a76066811f1d393a5e73080cd1d5129fe22184490cc2113422f94b70a42118ca4b85210e2a0e4c53f4e63a0960eec3918585058d29fe9d58521098e02bc0a78e63018202ec74b90610a561f3c40b8f85051e40ec9b085b1096e29fc7c0cf8103be078473e4f819cc2078c7c04f85917e0d5c695cd2b019a343a74bc52b0f9e205c9cc93ab0a42131c12e835106aa3e149a294b505863e5c93b8a7f1d2e4a529a2c1311ffa4e4a7cbc0eb21b24d6c25b4a7fa91a29fc4f1923513b13e169cc8ebf05f203bc9ad93b12725398e9d58521098e4d14a3a83bd1cc6025e29580970f99398e03381b924ae150c147869326f1025e41180af012e3e1473194ef0a1e49c48e889d4812f0b241479425018a))))) (q (q (q (ReplayFast.packedGroup 6 0x36441f28d8e8fbf0e8c1a9834f05ee06fc1f085c90fbe35e46cf84e909da0e8c25d8e05059a249649d86a7124935e636c92d88fbf36346b38da30fbe36c25c3c353069e0bdc6d28d93074613a427684bb1ade0b2c49d89250d4e379a21bc4e909da0e8c25d8353069e0bdc48d896d12f21ac46d88d9d059635e21e4cd0f1ba20f946e042ff8db6510a0cdc6db069e0d4c0f481f3033610dc5c382f70792512c17f8353069e0bdc27484ed09661aea17fc3e105fe3c141a9834f05ee439c1f18da10db61b6436486b927aa3722873c353069e0bdc36d86d91b461b2435c93d51bb10f265c38437033613a427683c90976439c1f091a4a1cf0f847828d48a11f091c5c5504d9b6a1b1c7024b87970e066a6b6c3e11e0935266e883e31b8134e67828dba886f066c21b8b8787c200dc840443783ee07a46ca81f31b4e35c4165834f06aa06fc01b819b07c20f246e9835305ee1f548a7825b1a860914274814d14021d7c3ce859f00b6450a1e4c06303360f848c7419b83e607a40fb81bf069e0d4c87e87590336369c6ca83c91ae234e46e9843705fe0ff46f882f9170e3b0a69cc19b03ee43f40f491671b2910de0fb819b1bbd0f2602b87d5059643b46e98197211e37b20cdd0fd0f321d640f981bf03360f242c984371ade467c6d244379f9a164c21b8d671a7235246bc82cd220206646b6824708ae35d26a4c2ff214e35b221bc593233e439c6d882ff214e368a1e4c1e9033643f43cc8d650792547c6c8805907990f260f480371b26018caa1419b837e07a40f984370fd240940cd858d0b2654fca8f419b837e43f43ac86db07924aa47e6819b033a08ec1648d49209a16bc25786c0a09b1e640df875921da0674164819b04763f3427786db09d2138c276950d0d8216a43f2904caa1b12341e787e51a7d352616481f31a921f9469e4d49837e43f43ac90ab0fca3522954c3c903d243f43cc92a9079a3642954c1e903e63634954950caa870ff4041553f83d20e8c01b86dd0db60584a9e855f1b1e161c0bf8d9b0ae243146a852a985fe364a1e4c1bf03d243f43ac86db25520f242d782ff095e1b041648d931f9a066411d87e31a810f2695481bf03d243f43ac83c900b654fcaa19545048e113c6eb5545837e066416487e4aa870d5436d834f047609740cc85a905921b04aa0c4a31ba10f260f490fd0f320d541a783c904ba364402a844f1a75545e25186b68793364402a8d3b07921f8a954c1e903e643f43cc87592552545ca9f8d9100aa34eaa9fcfcd00b634faa8bd517037e54fc11d954100b606641668ddaaa830d4c1a782f91b22050c08983c9891a0f22a9fc353069e54faa8bcda300b63632954c1e903e643f43ac92a92a2e3f346a486c71a794aa61a9834f03d207cc17c835525521f92a9fc2f90fc954ee3638da4a1fb1f9c0f981e903ee06fc21b8da71b2a54ec6e990fd03ee07a40df81f30fce10dc6ca953b1ba61e7c0fb8df12a76374c0f48d95037e1b6c1238ded20920b24806553d8dba1b6c0b083a10b12157aa9dc1f72a7637c417f8ddeaa7707dc0f481f30746369c36e86db069e0d4c0b0869f05f22e1c2af85870d8a37ba847c24508ae350a5c3cd95059a0d541a785ab04ba37b41238b8707fa377a21bc6dd09de13a42718161086e0e8c2558589068e423a255c6dd06aa0d3c2558d8d1b42164c89d90591b5619142d590410c8512ae1d186dd09de1b6c27484e302c212ac1a3855f0b5654ec3638dcaaa7744eca8ec6c71bf9542e6fa913b1b8912ae2c185870956164c3648d9a895712ac3648df6886f0d541a7950b2a3a10dca9cc44f04b5549629d8710886f547c21b8da31b1a113c79d8d3caa3f16442c98d90886f1b7425584370b52190c32290591b8a4b1c6e644378d9212ac36384371c02379c96d8e04aa3b1b7436d8161074216242af85a9211d545e6c6950d8d8e3672847d50d1b4a36c484786c31b595436364950d0d8e379aa86d08f0d8e3802a85d50b1b46375c89d86c91b7637648478dd0aa171644a858dab09561b246fa8dfb1bc64b6c6ff550b8b22192c89d85bf0aca542c8c38d8eaa17461c6cd908f1b2553be6e98dc307ca3442a71c5670aca37223c6c59f03821b5c3c692d2a9bf07cc04454d7844205c2042c061006e07a404245318a62125aa5ec5ed264d52d62d085ad03fd0f4602c848f07a1425e2c99096a94f0d44a5353a386da13e49d154b38c5641ba939c0b524e5525e1b185ef264d49ce28884f924e5523607a9079060e504a1dbc0270ada0eda408c2b9102150a6a148fb0a8ff3a1c08f8f0083b7076c0e781c31ca150a674383e51f4142962cf90a48f2b109401587950bf505d60188174905b20b491254178a1e17de2fb9224a81f1444294906d260d17ce2f98396a7f30d341cb472989ea14343948ffaa7e303d49eec37128814f6e38786f6a79f140c09a53a5851652f29d1c35d260653243e787d9102e1cb49ee86c50719108e34184ff0da611cc286923d0f9a1f3c3d8881709061ba4372833b08461da297fc293294a4bfa9cfd39507194e5e38686f8a72b4d5c3c55387a0da14aa7a8c6051ea14df61bc9200a6eb0d64a7147b3a4461a343d945fda88e17f281bc37729910ab615684e3206d4d1627a84f915dd4b6e32f92da8ae700b42b94fe581763f9299dc63f279d4c4628493108123) (ReplayFast.packedGroup 6 0x12c0f58d1103ce340c36d86d918621b243498d169863012c0f5819b02fa34440f38d03077f161c3648d1682fb05f402581eb03ce07d66d380cd023e34bc0978d5a82fb012c0be953d0b6207d436486c72a1a38020fac04b02fa54f42d881e727aa36c20bec3e70b22012c0f381bf077e35346d08dad186205f40bb8d2703ea4162693c0270fd240949648421019a032c69390c11a7935361df804b1a9a379408e8d770d8e3804047c4a3011d35360258c31057a047c08e8d591a9a411c3638d609863161c36d86d90d350efe02581e7077e1b246d043bf837e012c0f383e70b22013c87883be87e30f9c2c89112811f1b6c04743bf8b22416436481f58c8a4aa2047c5b10d6d012e0cd81bf009607d40478d0107e2363c1f48c312a3e364c6b687e9204a0efa6b6c6d920b2191496c8d9e877f023c0fa819b1a020fc46c783e900960ae41df8d9a9a4b01047d14c319b260ae46cd87f50d8636723fac6db0cf90efe2b88d51025e0efa1f8c08f033634046c9858907fe1f841dfc0cd1a4908f61f18570811f08f43f387590336012c04781f5037e0ae468b86c31a32343c1df82c905d2435467e43bf8db64b748068d0b232a345211ec19b0096023c36c823d1a0e343c68d853529f60efa11ec19b0096023c0fa8593047a345c68786db0d86346468d83f107c6342c33ec5af093e1ada1f8c1bf0db61b6482c913b0c8a34543898327201908f615c804a811f07d4047823d07ce013481f423d811e1d643f381f5037e08f41f88dc107d244ec6f184471ba10fc61f892c31ba10fc678283e107e230c46ea423d8096138c11e83bf236a0adc09a46259bb21b0c6ed423d811e1d643f3875b204a07d436e86d923560f841fb8dbb019a30c401392c91a5237542108583045e1892047c04d03ea012c0df808f07d20f9c11e82b90fea05fc6b68dbb21da19f26b6c3a1009a05847e690ed1ada111c2278d3e9adb1b7427784e909c637ec6eb834717cf1b0c6fe47f5a1da0efc381cdbb0cfb111c6e343bfa19e01141aa83be847b43b4873408f80960ae40df804d03ea2f9c8768fcd0b2606741649189047641540478dfb1a8e115c6ec87e50fea35da047c04b03ea2f9c0269055019a1fa481287e729c6462411e81bf21da3f342c9819d05920dbc0ad83030db21b0c79d8399004e4b2488385710d121a0c33e82710e3e1044047882b0e0635b2047c743011e4afc0915055a9c606fc2c985bf04e6462279dc6db1b9640346e34d6d99320ca460e42b98db61b6415c920c9863193495b4be7aa7a011482a475f872a1afa0facbe7009607d40cd8d111b2a06fc186c30d0ebe374a186d1871e760c346f64be7809607d40cd891b9a2235b4a77875f8892032c6a143bfa36a0efc11a404b8336012c101430d889e350a0a9c6db0d6e1ae424682c92029012e8b0804b033613a41a7835309da05842be94d10ebe17042d185c305f2246c0a984b11af20e5c8434153869e054c1cb830d187230c43538e04861b0c3463786a91c09054e36c87110e26054c0894bdd97ba307c1848be6923705842be94d11e0a246a8a1c6d92a49246e1e48d790f3f1f7c6ee475f82c215f4a68875f22c2012c36e86db2a7a157c3cf891b07c2172c3308ddc92371b6c48d95410d6d246e6c8834f06a60be46ed82cd123610146e8479f869e0d4c8a183e522c60be43cf8353069e0be40df91a12a2e17244bc86a91235545e6cf8d791b254686166893b0d4e40523cfc1bf1b3a46842e4879f230e37f28d0c3131235458e8a183e5037e1b6c35b86b9091a128c1648d93202b405485251439b823734824c6611af11d7e8a191610096066c0b08d110afa5344685875f2a7a41223afcd010b3e016c0df8355069e0d4c2d185a105f2346412e8d1521560b34123875f170e1e748d05049a9a2342c68086db209234648b195170791458e2cf805b037e1b6c35b91630d7141266858d01037e0b3482483e10b9655163308d1aa9a31b7436d83a329a1550e36e84ef09d2138c6e58dbb07460d1aa9fc11f1ab154362c4944b8db61b643495443823e355a9ebc5a504054f5636c86c327ae36b28b0d1611b4254f48a18da70b824aa66d28d791b69459e36c92d92a7545860cd82030336340c8b08da307ca36340df91670b424aa28b3cd8d037e459c954d1871b55459e0df879f0caa36d23cfc6dd0c8608ec3cf51618dba1b6c0b083a32286369c2be94d0a287066c2db82028feb164c02687e70eb21e648b091008047008c2b187f4a1fb04746b950e79ba237046f185ab2a79423e2238d148d830e8c36e86db02c2157c2c3892521ce1b0424f908ea1cf1b24700508f8db613a427686b90969249608e8d70886f0f9c1f48dba87a30f8c7828d0685ff0474688404b86a60d3c17b819b037e13a4276820305fe10dc2c685c10b42169425d804b1bce35e4702404b80960d3c1a982f7124a0f441aa834f04ba36446eb82cd211d0f461aa834f04ba0f446b28d99059e123c5c38c550c5631421e8d0ab059a1d7c3ce83d11aea423e1238b8797161a9c5c9492586aa0d3c12e835305ee36346b38da31b560b44247908e8fbf37341f28d1a886f05841a9834f05ee066c101857d05fe1b7436d953d0abe080c5c384e909da0e8c25d8353069e0bdc3ef843721ce249468c8ddb07ca372a492c925059a0b446b350e79a02)) (q (ReplayFast.packedGroup 6 0x19f42c886fd0d6e1ae424684a305ce1b846c78d511aca15c402c90b08dfb11b46bc85b11b3e11b403682e91af2166c33e86e188da0ae46bc805b00da4504357c6af0f351b463ad86afa04a1fd233ecdc31ab6173e2b887910f32173c2d890a71b29173e36d86b70d72123417390a51b29166e174806d009618cc15b8543065e0b9c8c6859b1a221d846ca459b9a36367c0e981528a831b842df446d80460f14036804b0db613a42768dc11bce0ae46f2846d1ab218cc2a186b7215e1ae2236c3c50db613b4274880b1b261e4c2b8402385d20f142e786af0046377c2a0840c80471abc2e782e90572101c01188911a21008e33e85cf110e166c174806d009611b431985610b061b4455e87e90fce40943cc87d71a4a35cc011812f1a3d1b4602586330b061584013806d1bd634946b887d70f3640941da8425025e34ba236c67d0b9e1abc44382b908da166c174806d0da237bc6ad85710f221e6488492a68da3013c2cd806d0ace44dc55e46af8b9e19f417486af0dfe0ae42cd806d00961b4437186fd0ace1b0c68b8abd0fce1e6444b4abd8c8a01b40f185be912f166c8d392a691231b0c68b46fd85d21b4402586e3057201b46f78d110dfa01dc56946fd890234946ad46d189d21a7c27683c509764692357c5cf0d3e0ba41e2806d009613a42768ddf0962150468786af1ade123c0f18ad48d5f370433e864505d2377c2e785411a1e01b402581e309d20f1434f84ed0962166c82c8add15aa1f9c358875922022aec1728d928b9f0ba42e7953b1bbd173e17488970cfa173c32c8df28b9f225c174804b0cfa221c67c8abd0dc634440368ded1be6197c6f5856d11221bf42eb85351b4e33d436886d908c622142e7859b07361abc3d6879d1ee1173e56d8ad709f2148c3e787b1110a175c2b6859b07364a9c3cd90252222173c8838669023e121a55ecda70d3e0f14274834f06a613b46b884bb05f6123c1678abc99f30ba46d3804b14fe07243cf8d94912f221c33e82e9112e1b1c6da891b8ace01b432c8a7f1b56200c20380851b19225e322859b00da012c82c87e70f321f5c3638d670dc63dc4681489188c62b72445c4070109221e17486ff833e370a2e7c5d70cce44440ae815f112e222c44886ff0b9d21de36c83950a761c5a2a0c08b0a811b8e01b840721c51b8668d81d31b3d19f637191431bd219f415c86e08feb380c6e6823d1ac518ce02086328f3f00dc20390b48dc70ba46ef8d791be51b8634f9167209919f6174867c810f101c043467d9af237cc315c6c31c05173e37086e32562148a2a0c6c31bc90ba62e784050a8215f4036804b05d2512c6e08de50c5635647c786c51b4918ae2cd804f090215c43c887990fae0f3c6b7862b0d4e2bc2315c1cb03be364c8328da485d3173c20284ed0afa15041e2804b0dba0d5436d84e9069e058431585a30d721adc405855f0b9a4a4432b866105d209741cb867c8ec3072c0a9467d9b26072c43b462b8b9e10146f345cf8a8219f4025857d079201b41aa834f0b9e419c12e807715ba2b643158a968b9f012c2be83c900da1b741aa86db069e05843308077110e157c2d3825d0b9e367a33ec04b0afa0f242a0867d0cc237fa33ec06d00960d541a7906704ba36640e58a9704e62b622e7c247152d15060258541081250fc27483c5009615f41e494528a83012caa285d3080a343a1e8d0491bb90f262d085ce80db0f442a0806d07c23c141e485370f3e16ae36c86610e210f461e88541123510de21b8d0b07c6341a1e8c06d0a820f842d583d11a1516ae03683e107d20f9c69c454187c2012c044406d80da05fc1f085411e0a370a2a0c06d07c23c1436d8dc1033e19f46e5419f8d8e1b0c6d082b91b9101ee6e094e31b8a4b6c6e6406d82c21b6c36e83a300da157c2d584e909c613bc1a38ba700f60fa41f0804b06aa0d3c0cf8d011a3234541ed844904ca33e412781cd153a1a9c552419f80964372036c07b07d20f84035c5870b06159c1cc84491a4e0124035806d00c633f46808d0f1a26345c67c8593088e34542eb824f033e1fd468c419f82b6199c16885410ec2067a693c4e31a4e34f6020803d0269349e0f58d0f03d6349c23284c69a4f1b6429b87111a3507ae025808680f7012c0bf807b1a220f8486e417f82c215f4a68407b87c2012c6ef817f03d635c43fa8df1225636541688355069e111c2248ded04ca350c127807b152507ae3fa804b06aa0d3c1a98301033741048d6417f894246920bed12b25322062025c355069e0d4c0cd804b03d6079c0bf83e102fa16cc40c953d1a7a35346938dde9a9b0f8440c85b306aa0d3c1a983e91a4e343a69ec3e1103216cc1aa834f06a63704693d0411d86127c96a49258cb237721dfc12f1aad05fe0bf817d82fa0efc02580cd1a52079c6d1812f288506062248d4682ff05840258ba702fe06040bd85870b6634f41df81e7037e3534693804b03d6079c1df8161174e16cc0c0817f1a9a24946d34d279ac2349c89d84471b553586364811d1aed35368228da5218a54fa69ecd3d077e05f402581e71b7636842d9811d1ad641146e04d3d82fa012c0b08589174e3ae46e84ba78dba1b6c1d18ba6877f05f402581e703d6066c36e86db02c234446818d0b074616cc1df855e98631b7436c94ab0c3a08bc2108cf700564b220bec17d0336) (q (ReplayFast.packedGroup 6 0xfda21ac3a1074650a21fbc3a307424e9a1f8c3a1074652dc1e48e7c857b0af411c43d18a6e0c3618683a5074e14cc29784f0879f016c123913287930f842a885490b950efe147921e876f004c0058082868f0dd4939430d8a7637a217fc28b2a510ba6269852885c71f3c29542cfa6ae207a15cc5510ab61ada0f5c1eb0a4d0ade1b6838c847b023448541eb8a1e14344d8419f85c644620cdc5dd0bc209820c6c5430a9a18820c0c5690b7d05fe73e81d91c9105f68bd92df0269023e1b185ef09f21baa045c56f0089021e21a857f077501ee2ee94eb0c3901b628093da808b08840ea81708047008c022858920a501ae3648de4809754ec6f34027839a07846c640238046009c035804b1ba6022c688404b809615f40bf8d0b08120f240438dd680d7009c011806b1ba6008c1e88dd080d705fc013806d00960d541a7806b03360c346ca406b82fe072c17f8d94804f008c035870300d6009c03d808b211d01ee0118d0b011e3742013c06b0046009c6eb8dd1124a35e46ee402780d6009c036804b02fa0ae42238dfb00f6191443b8dfe80f71b640c08d9903a64adc3f48de3204a0fdc03d83b6830344ac1738be682fb01ac0c6844707ee16dc036804b069e0d4c6d581e5030241140be82f71aea2aec16786c0831b01ac0c4c4471bc506062d7951c810f00dc314804b09de13a49d7845880d7021c035808b806e018c1fc81ea80d7021c2c780270c8e158c036804b06aa0d3c0358d0703c616fc3f387590116066c6c7408b848e4622035c087004e158c036804b0f2a022c0c08cf71022345c03590250fd244ec0c686c30d5e3462035c06d009615c467d86331a1e0fdc035418180da158c3ca85e70096078c89d87e9204a062440880cb030201b42b8812f089234da0c4c06d00960d5411a818b1a6a15c468e82b72389022e03685b714fe44ec3f387f7010e163c01386470bae012c045862f0476091c8d68d008117012c03680270c8e44ec04380cb0fce1fdc2c785d706aa0d3c31784492082091c8d68d3a810f009c2b1802300da36ec3ca8d29010e44ec3f4902500da11b46ec8571077d021e011802700da158c6dd87951a52012c0e681e31b2246a468540278046009c6dd8dd50312374c0cf8d0b010e07840e68da31b221e0c0458624810f012c9608d29005606246e9823d1bae01b489d87e9204a4b2421080870cbe377211ec04b033e342c9608d290db2194c04380c91a7e50fc23387111bb9067e02592c1019a34a20c4c04b258234a432e8189019a342a0c4c04b0812174a013c04b02fe009c6f592c11a5e03340c48d10804f111c0258355069e009c0cd818d809607340f18d0103130fe486e4027833e009c02581891bea4b048de8d33019a34520c4c06d22761fa4812823d00da012c174818d0312150c2c38df70ae235746f082b707ee41146d490fd00d50ba62718d3c847b01b40259251047a0084965419f804605846e28583033e550a013c3a300da1b7427784e909c60584013950b2276160c5d38347095637f415c86c31bf5009e3f3875902c2009c6fa8583174e36647e684491a89009e3f490250ace01b4025864b05d22b641fb83f91bc2160c0438c310842009c1da42e98fce1d6417482ff80960d541a7819a85d3012c1aa834f04ba0ba432f82351b2e4aec12391891a250ba6036804b1b3e091c8c48a9707f2346a11ec6dd0db24d820e8c0610101021e36e86d92a5d01ee3418ada804708f403d80870046054e3648da48047021c03d823d02a6008c203807b010e08f4174806d0a6a15942c886d90e22191453f85bf0fce1b241f88d0280471b64025806d0736008c03d80870b22074429a82ff047a0ba436487111236368217fc565110a2b6c56e8ad709f2143c29187cd0f9e208c40b87050e020cd437586470bae16fc33d87e883a3021c03d823d02a71b246da408f80964632043c02305d237c46ef823d00961b6c1a78353010e150c35b86b9094635c417b808f0f3e3442047c11d1b4d021e01182e91be208f46d38ddf00f6012c36e86db03a201040a985b1011e42a46b8808705fd054e6d3806d009636540a9918d1a21054e0e781530b5237b44008d43023a35c425180d3226107466d38dc30cf2012c36e86db06a605841618d5b031e0a94240800b006e2ab42af8d110b62073c6ca407b85d21b6c36c807b0a8237ba03dc1d10ace158c03d41d1847a012c1e787e70eb21e642cd846d1b5a37240e885cf1a2e1b8c6bb87d50f3e366a2e7c5911ee10f3e1e7859b88da37921e7c591047a1b6c36c83cf0a83161c349446d8b0e512a1e7c06d1b5a166c0e8c1e503a2345c4458d9a847b008c174806d009611b415c823d1bde38042c894e30d5e366c1e787e70a82166e2df86451af2380a2a0c1d3231a345a1e7c6af1b36016c2c886db0f320f3c24686b70b52200c6fd423d88da008c11e85411c0908f623682e900da012c33e86af047a36542cd8d5b0c66150c8c68153039634422cdc5cf1b8508f6357864500da012c2c8823d1b1e166c6a884812132078c8c68d008b37012c15b913d0b351abe36d85b105ce1ae211ec645047a150629a875e847b064c15c94e30b2201b4025859b0d5e429424686bb05921b4488081d30dc21bf411e90250fd2150420384c28dfb463468346e1a31a33ea33ec46d05d201b436d8d790b36) (ReplayFast.packedGroup 6 0x210c41e95110ec21e5604080968d370c342ab85510a920e8c1d2855b1f8a1164231851b098a0f2440891f1240225b2225c01d07a208f418b879487e327348e88936850f0f4414342b9859e023a088c3231e5d0076225850907a20a1c2ab85490d36188437d93430cf2409c11e897d0dfe142c00e801300160064056814f07260e5409a851b0a52038415a811107e20ae43e687cf05f6208c3d88ffb11811a6e22586ff0a160f4411e845b0a3e146c25f83c90a5625e4425896d0f9a0de407b907688970f4411e844b0d3614ac3e7881708c622b44ba948512d5112e1e8869b047a14ac3e7881711be232c45688b50d06112c84148df87a208f429587cf102e237c13e89c091bf023c1b191df133d23161bc92f68d873d647ab86c31e9d23064d391d1124122e61ca8204904b20940ea81d903823d72452d06d247915061bb921d10c6150494e489791a247444524885938e4744499483589f2149a225c45b08951b0627e847301ca1eca186c30d0b130f4411e41d783ae07040ec8e58861b0c3441a858912ce18f413888fa8b1320d4360830d0cb2194c44b86291f52162241ac8350d820c3432c8653112e18a43b0888520de0de41b9814f108522160a7888510dd071e03b81c6910b14443b0893b1ed214a241ac6c1061a19643298897110a0e2445c891324da27343c7944d106922e6360830d0cb2194c44b850f0a521f3c40b862920de0de4442926d029e21a43c7883c915f147408584ba912f49b43ca4885861a194c32c86c10a561f3c40b889724da221244bc945120213dc3c7926d12c122462878700910b0e2418686c10c521e5444b835d1f52244c18a8885071a0da431e88fa910b1e1c40b9223134d20d64b3814f10dd204623189788f070dcc83746c188be0c32357c0af083114be1ae83631155112e29789c1119617c44c84437821613021dbd38913010c361868537076e112c21b878308dd10de1db85570aa2112c321862908b610dc22d823d0aae152429586ff0c3a053c7fe8835026640122b7c335249910de1db823d089615442ab86430c5214ac3e687cf1046205c37f823d0ac6155c2a4861d112e3ff409990050ade14bc2878707066a1baa1dbc23d0896155c18686290a921b641aa8023076e1c5c36088850ac6187445743b7847a0e8c1d086af209220441f083b7086d204611e8811110a11ba408c45b10211abe408845b0d5e2212408c6d90aae152430e8890886f10dca77456390221b643ca430d861a08f41e486290aae15442a4864308961bfc442861d11723ff40998563029e14ac80288348ac7112c186823d0dfe18a41e48557110a1e542a4861d0e2e225c2b1830d047a112c37f83c90aae1544321888511723ff409985490c3a401245cc30d047a112c37f86290792155c44287950a9218741aa802311221c5c457cdf9112e08cc297489792c23ea44e648918f2a053c44388350a52223e287851110dd20d63e687cf1046205c41a92550ade2732443c02306aa08ca442c6ff08b61e0c4b9897512f20d54011850f292e22b443bc0ab0461217608f8ef290ab11147f49196902313cc7fe480390aa4edc47348018a4a1eac3e9472f8e5e11123fac0f728811a6e1f0869a885f10bc1c647eba3ce1f3a3efc5c901051e5627c84f713211e4e072948c8f07141c7fe476f8f9a14aa3b3d3b5072d0a1e386915b24da18442848793026a4a142a880130ece48b41cb837b0ede1e0c14391270b9252023c1cf9d0dfd1dbe34d88ad04d6237a3b3c70d22b614243c98135003a002c87b42878cba4a8a11ec795050e08f234dc4c707910ec6093873f0f120e32143c287076119f622280f7282519ee0768134862f0e941d086130cf90a1e143895513721f7c3c183a507420c5c27984ff1312184c33d4317862e1a141ae878f0ede208419f9336876347b4143c14f10ba0a1c46083b1137e230413588ef23ee52c21d8c277111d0a1e11e87f50fbe08f40a78389037e086414e885d137219143c1854907460074009800b0ab60e8400c899b0d3603b434693691dfa3bec4c283ab076225bc2e48f030b2216fc3f58767050e08ec05a80c51d891fd6009800b111e020403b829d13721e0c2a4801d0016156c4cd869b01da1a3471a47df8fae1e564df86ff0a3e146c3ca885c8faf1c4407947d58e1a47ca3cfc61126291e6e90386ce8ebf0db43af4795a71226a23c9c00b00324e5c38693c101591e0e4cd80e504791d86191917e8ebf0d64a7094e48e071c6407941958d520c440ca8f5e8dff1b642848ffc8dfb4bcc8fc46e3851e0c8c16146e186ba4f8a368c28f06460dec17b46c9815e04ea360c3e10d5f0e8c6ee83a10026002c04187de8cfb141c33dc0ab0879189640b92228b5f51441c6836d1275166e0778119029a02bc06745978b2e14244b045978a0e0c342cb895b0dbe155c2a489450c3a17b438d8fc68b2f0f24231893e8b1318f4837837711b915c60fb818e8adf265491a88d08ac714bc7e3454190c602d4479453390de02d447d452f8a5e262c2fc88c48a5f17b42f788ae8a47146425944ab86fa4252251c56f29ad0f3e2eb83ce88db0884969443584421e321e7c597079d0fc64d5827d11710f2600583e10026020c1d083a307e23e6421a83a107460fc41e48f9888cf451424244358cc250a21fbc75b21d90fc61f884350cc2)))) (q (q (ReplayFast.packedGroup 6 0x212e00f856d259d212695c8db323c64952421c36b107b504c09e4839a4823b2a418c0f720e9067601281c5009a4af40ce480b8b4619cc0ee4803839643b23f4c35d23be3fc437047e1807e45ec1e185850df5002e0058fea8f93002c97f47b3801652b237fc00b25291b760058ff68d7f002c9de464780164ee230fc00b1f2d17be00593728b6f002c9c945af801652822d5c00b1d55165e00593d08b27002ca52458980164c622b8c00b1fdd15b6005913e8ac7002c9c240b7801602da2afc00b26e1156e00591788aaf002c9c04091801602422a8c00b2601150600592a489d3002c91343e980164c421f3c00b26250ede0059288874b002c94043a1801649fa1a7c00b21590806005909c83eb002c83941dd8016157a00fc00b003d062601b857082a723c414288da810f13e428792c480d7448409a4027874243ec013404b89fa1eca022c0390779009e01381f5076e012c0fa83b7008a009c0b18ba70b0a01aa022c045004e058c0fa83b7004635fc6d28dc103ba012c5d380870fd244ec0c44087804635fc0188da503ba15a43aa92d302e615042bf82211bc1012e36d84e909da202c0254045876e07d401381531b4a058c0118d7f1bca15a40438d491b822e9c2238031089215fc6f18d411bc2163c32385d722ee1fe43aa8044810f002c0b186dd0db616142af85b10095009e0fa85b7076e008c013855104020e946c98da5069e343c011835509de13a4271835309da0fa46bf8de51b8216143ed80870fc20afc6ac8de1046e4bec150822514f90d3e01185b70402343c01183530cf20b0401383e71afe374401285410c620d3c3a988130eb244546b743a583ea0edc01186d907420d4c025806b0aae0e94a9245578fb60afc866406b80d636921d2c0231afe364c6e08593074a197c6f04551876e008c0fa85b722b115066d282a31bc90d3e1a9834f05f236946c985411bcd15262a48551163e17b459245518bf217bc600454998062c9c2f88c188a83070c55345338dba1b642bb861c8a5f0c2ca3442a5804614bc6be8d87054a353a297cd5f05460a9c6a944378aee0fc20fac43703e9142e52c836313e110de1d0853b0b560e821f8c65b0c3d07d61db802303ea0fc40fe8061086e44842718134886f07d401183f1233a07f21f8c08903eb07d4688429f806a0a7c04143b7876e0e821e8c083006a04d20ecc02303b207346bd43c9804607640f18cfe876f0e5429d86be874f07640e08d9484cf20bc41b82671065088e01183a70446360a1d3c221043e34c21d2c64d0ada00c411087c88447088c69143a38afe1a4a1d0d1ab1bd10c5e18a8854861b082c1c08356850f0f6c8a44275863a0c7c554423d84ea0a045ab401d8016160c9524019800e435a009c6a72449002e2c48521003a155c00c823d00160c0c143831306420e8448c828f00260b048fc80230a664ca418682171ffa432c21b85968027002c143801d047a0c4c48c828f0606148400989610dfe055c186c5510ab60e0c28e86b7028e0bea009c5490ab61b7c349400b803a08f429083a3074e259c009896109f214ac93e87d112321cac00586790d96055c34f86a7115e253a005c01d047a002c009896109f214ac3e78817061a25143e8872b12ce49f448c85210e2a0e8c1d3894b084648bc341894f0d3e3f3c28d8157086e12ea186c01d062e14bc8ef894a802714ac11e83a50dfd002e00e823d12b614ac3e788170f9a208c290830d0026002c4b387190a1e48748e888dd12320edc4b084f9011e1e3c45589012a223fd4040943911050ede3e8872b003a1bfc8ad851b0cf253e44a7423d847a0f4411e852b0fb21cb4285830d063e09c413f827911f6226c46895110f3e16bc0bb8359122508f69d1852b07921bfc36c850f0f9a208c912869f06da48048e8831f0a8209e4142827104fe08f41f88885112e0edc43f43f1851e3fd41c0887306ae0684192915687931f34411830d07e209e4138827f11960f2447b454186da0c343e687d910461cb48e8838d04f209c413f83591142235447e951110f514ce290801d02ad0e963e68fe70a36147c1d2450b850a271a1e8c3d1139913ce34f929287a30c34138827f04f223ec44d88d12a2224ec9ca86e08793544444a43b782ee1e7a1d2c01d12ce2124462894e8743007418f8882850f007418f831d120108f628d88e683d70de409fd03525ed007600e83d1047a0e941d0813f09e613e427b814f03d6146c14380ab08b610f4262861b079225d2143c84f076e26520f5c4f3003a0f4411e830d0746004c1d284591ffa158c83d802310ed04fe0a78287003a0f4411e830d03d6223c28587cd1fce04fc431886f24fa210ca8882831061142e1e88527047904fe1e8823d0a220c3400e90bb015e0a1c09f92b906e2271c49d95110506226a0f5c3d1047a0c342ab85510a920e8c1d2855b1f8a1164285851b03d61f347f388230a82200c29980b52712239a401d15d1005150614383d1047a21bc2a0883882230dec0884811864641723cac50f24391a6e1bb94b288970df48094287850e112c1e8823d029e223c29387cd0f9e208c40b869b10222734437878f12261e549f8893a8f2b00741e8823d0026002c3b0864f0f29204600e83d1047a0a1c0a7844b111e149c3e688231fce1a6c105837d0f9e205c18680130016491c43491d30f1e) (ReplayFast.packedGroup 6 0x5041c082c182c60594955426780da05020ecd45f29ea01b40048011010617240a041958a1204d20a0c8a112ae09f4453406d83b20df4160855d03b20dec2a986b9069201b41be837f06ca058c008801b032a0ca408782670a2e0c4443a86a901ea3c54122824702810c460b181610d5203d478681c11e2906560ec855d06f6154c35c834906fa058c1c8831104d60654438431182c6058443a86a906223d7c0e08f408723517c03688b5001200442048082869307641be837b114609ac46b406d83b20dfc036837d106e09ac419406d80da07641be82c1919a09ac47c406d80da07641be82c103b20dec1b2834904d6228a1a4c26b1d1a227a160c89d06f60df446b88d30daa04a407a82c10e924f92160c37b06fa235c183828b06be0d943b692330e39086e469837b06fa235c1bf80110036043c07a8307071e3c7a104c24b048e3b4a036c67903b20dec1bf8365115e01b410488cd113e20cc45188bd0d5247441a48828841322bc2ae81d906f6154c35c867922b60dfc1bd837d0cf201b4104870d0722086c4e1826d11f1086e10d892f04da235a10dc50f02c21aa416083091b5e086a160c8d304da243210dc6a906be0c243c0821b1e8108264dd8859124e23ac483835f0252145c104878083b3401c0ec86d9115e0b040ec854b0aba401c36c86950ab2058c0b08d871b36380c10f81c104420e5469a8df7025e10dc15294f510f10b060ec854b0aba401c36c86950582380c29d816103b2152c2ae90070db21a541608d8702c6366c0e08871118e23347018027113e22f438884f90a1e17243c794f5102a0c9c41191d31145076680386d903b20ca49cc41d9a00e1b649cc81d9200e0c8c1d3900707e209dc46643f18aba154c35c854b0b9a058c0b083f11b3e07046c543f18db215642a5816302ca058432a83f104ba23046c28d7b1b12091c35488d69183058c0e08d9d1b2e1aa411088a283b3401c36c81d9116a4e641d3c323074d22d619494f4874f1b649cc887d0aba154c35c88990d520e5470241d982c605840ec83a71b0122be457890f0d122682457c6850d0624120e6c1cd1c951f7e3ef94f4915b241c34289b691570dfc80348a184f20a1446146f1a09e1bc244dc6b105fd225e18a828b2a0922561b687c98f92488a447c009002e481437c80ac8f932084396937487471b6480342db8e32409a160c89f0d0a231a111c37b200d00761c0820b04c20d5c14a8297003a027c052801e83c3068482e41df84c2150412d418583c2077c1be8397030a088c11793c684470df40c282231fe650bc97a418583c20df41118ff3200e082c1608233030a00f43e442c183be078411782c70afe0df410593590d2507861118ff506fa3fcc1058fff0462060c0f08647017650ca0f0c20b04620df411190050b064d6480385932176019c22541df8416088c1be812f271a0d5a0eac1d5058207840ef8e4a8583075479f81e31c8907560ea82da84470d4c36c86db00460b0411183a3110d088e0aa835300460afc097835300460afc075835300460afc074835300460b0436d86d904461a4a434c26126de02da111c37d06a6008c160835509de152ca83857f0446053c4349435003e02ec04c486980460d5453f8205151e2a1c54589cf0a1e48f4a8487cc90ab4ad409e484f8c364cc2425c2131ea101ae427806b185224bc138827904fe2e3c59a8ac1109619a403581569097082c11881791fca030c1c28261003a543c425484f8cd201ac0ab812f0cd2315c0358c29109e05140a1827104f22e3c59a903126d218a462084f71f52317a427c06b18524c1442a466998be312c4478be10cd231740358c290a6e09e413f827110d22cd45608b8f02ee082c9ef82330462185c097917b125e213c37787c90589213e6208fa108c2213a447c66918ba01ac6148359189614ec936915b0bce19e4a7287870f521ec422e8461188230d4441c4fb290521561388b8e8cd301ac614835d18964bc4410872d02a228c418f9196875b407c91e406b80d6053c518892f02aa0e4c62b851110aa2cd41358b8f18be0de429587cd1fce208ca8492b925ee04f4983925506aa02bc62880ef0d3e18a41d6851b2292310410883dd0a0e105462584f10cd211f45f09275003d215662f815518ae053c518885506f241bc94e8629015e02d485d8b8e80d7220c0a78a310a2214ac3e8873f0f9a208c7f3888f0606317c1bc92b924aa4c1c97b813d015e18a434f8c5101de45241d683dd07a6310461a80270a0e105403c8497024e3a1c070806a911f053c518815518ae14449168b8f110b40d40de488382aa315a43fc50d247921ee23e8103096921de00a800f0f6521ce28881bc90df105430d90030156116c93b901a90d309c413c8b8f166a218e30d932a90ab13d462546698a1e13d429387cd0f9e1f647f387b10e5a19a4518814f29fa30a2334c85518ba03941bc92f726ea314461486890cd12156287884989ea40bc91146698a121b6427a848708e2146c2788415075a31022f5c3d31f090076105825b200a007411843af8416027c05d9252875b143c27b85290f9e1ea43e688231fce108429086d5126224b40a78a3102520de409e92b924aa4c1c05880b3109203bc07880af0c521a7c2ca8b352292454c04e83d3081e30d43b48429085a0ebc1d686690bd648aa427c3ab1869)) (q (ReplayFast.packedGroup 6 0xd2c80445af80b642320cbc5dd100900761228053032d0026004801c80170024005459780121bfa129c00904a5164e00486be8b13002430f4571801219c22b6c0090b6d0e1e00483868ac700242d744e98012165a217c0090b250fa6004858887cf00242b843b7801215b21d2c0090ac502de00480b68747002421743a1801213a21a4c00907d10bce00483e684d300241db41f580120e920eec0090741050600481f4818b00240ee401f8012007a036c2f30ded00260368277001101b6036880b028101b6036880b074501b60a780c5112620bc036888106ba202c438826910ea22641a4852f0fbd01b6036880b84320022401c62125e91f7e1c0887c83b703b40ca41c583b63d847a181c51cd51efe28894968f030ddc27c94b28ddb208c7f385170dda04f2385c0ef29251bb690b93068dbb0e140b846af82f64c5234ac1a30182097a17ad12b05e90bc628286fa81a34cc42f3932680a30bc417583568003034402880008ad30a5492c4025804a15a43a987e7236d0b96003800302290b7e17282df01bd19a677b81191cc119561c08351052e077a0a5c381029516ae01193f6862f0d6418b40138a1e004a2aec34b294d156618393a4809b0134401416782ce202a2abc51d10f5154600388768a970dec40841758aea05d20b1c34d02c506262be818888af008c6c5442fa62e15421c3c6d925dd0b061c0932282974dbc2d5400d801a052a152d45d252d094e2c486dc84930d64946424386e23a32111c57704a5086e18987be8383008c99f4165817e1bb20b1c3550aad058609b852102ae2b7c9a2939709ea2bb4437827d150d054e14b8676805b3f7c11c401b841648fa008c42f0a4d002633481c100120314008401784123bbc1228f7480234de42f3816502c208c40558017002223d446988f911c60d8427f86eb103e1f0c0aa930311d5004600882230a96058c2ae8155029e04bca968695005a006c42c88ad016a351a016c243049234ea00dc54b0aba1a542ac861d04de00b4444801b120500b60b1826f0436244444c801b864e0a92008c5590a9618740b18011003605540a7810f2a5a00b40a98939123e249c1bb821a82a715642a5861d02c60dbc1608153109a21ac10d8858858315642a5861d02c627244c689b7043713dc160415381ea054c27c93dc82a7058c4dd80b52542091c763402d91ea238c46b884311d620dc27f93dc802f05940b08231002e00b40b281610462058c0a7812f2a5a19541c78395200e367c1228d4a805b235c47c92b3029e20da00bc16702c20c8c98d40098cd24de40e08669002e00b41b2815302c2179c0b1800900221844309827111ea238c1ae84ff0dd609fc41088750e5a0e3418187df03f500b6016815384e2054a0b8c6d906ad00b62f386110c2600b413888e2805b05940b38357004e20a413888f506ba13fc13f86eb10ea20842e4872d28b253d200bc1c10cd215642a581630012004446d821b018a257405589410c3a09bc44086af01060f842e48017200e04bc01682470cbe367a016c163005a367c3288d98805b236c1378161048a197c6c58d4b1be6358c6ff84570ad200b46ee919302e1005e46d826f1102002400886af01061724a7a801706ca236c137888109fe058c4b182c112a2054442283871b660c943a491e711fd0b06837865f0411086e334816502c208c20e0c0c50cd2058c0b281610382112c10d8887046215642a5863d015618720e0c2c10cd215642a5800902ca00440b09379046202ac30e81c111021abc23180828d5f058c0b085538cba07fa0e0c55302c6002400881bf00ee020435781c103ae4ab472e46af82c605847288e430cb60732160c669063e15642a5816502c203149bc82310156187416080c526f205940b082310156179c1c083850e161abc1ae89c9256624d2385c865109a20fc37084ff1cda1e1a357c163232e10dc3c389931392205c27f816a886f10dc8cb434982c6059412e825b0c521aba127d3092571086e1be9006818b1b6480386690ab2154c0b1801100360584062870b071e0e4c1be837b28161e0400b8643025e1954087821b0412093c798811b1e0d086e1be821b106d03161a4838510be0314419895690bf19a43089378818b0a1413988da802f004400b814901891be604b808c86930d240ab4669828201b41d1d4e704fe09dc453434988ca0d241d186f907020e14142866913864acc42f424f82c63d847c98ed91e3e093c421c83701ea235a419c27111e11be61a482710712054a1a4c15506921be41d1895702a2211413988db0702258c9598916869305940b08231069120a61b6836911f11f26329825e8f0305940b0823100d91c2e36c88aa8df31c2c447465582ce058415f41e1864a078221bc7851fce208c13343f186ba4ce437443a7a03e50f21c8c7c9067e5412188c51120f1099e95c93ad24a90766288883482830764181826706220d240a080e1072209e4451883301ea210c28b88cc872305440468279114622c4a8188cc82830e4436c9007069201b400480170a1204d4056947d02820e1437c870b02ad0e461a4826704f2228c46387e911610d26133806d122e0d244a8815100da245c42292b312c50d264a384f524fa258a188c26703b201b41964267862201b4453826707020d22133c06d114e099c160834984d6236a188c06d28fa) (q (ReplayFast.packedGroup 6 0x34069819488cf40bc3c743ad875a477a21dc069022910ce8218fa8885319bc179826085bb0a3c19282dc87eb082c1c08ff5283a4d641f9c887035e0e821cfd50928550e761a6809487370c7c0084399864606121a2c31507210d0e28e826902990cf62d180a786761732021c04324ee1cc40ca40a18142029c00f433b8af215dc97a42e387ba3e1213dc33d07ea09ec27c850f0daa124417184f90a4e1f3c3d8814f106e2142171c2e309f2143c3e0852685c74e8c4a4427b867a0fd436a834504f60b8c429834309210b8e1a2827b135a0fd419e82e312fe143c4cb846701c24da40a788b704f22532171c2e3132d09ee19e83f504f60cec0a7839b10a213d42878399073e48f493e84670f9e210407080e50f6220ec24186790dc50e6e36a839b272e124443784f5116609f44ce439b8daa1214248433b84f60cf41fa814f10ce1b54249849084f70cf41fa850f04f6257c19d898f09ee1df219dc50f1346119c070936910ed09ee19e83f50a1e09ec070833b0736119c437885e8087010c3ed921925e90e6e070850f0736119c4bd439b89ee143c3be433b84f6038419e83f50a1e119c4a4427b867a0fd4287819501361da413d89590852250c9b4827d115109ee3b483f5067a0cec9b481950a121b6428786d507320e7c1ce87510a4e45f43e787b107364bd433c848304f626721cdc399073610ec2198dbd092e36da19dc33d07ea143c36a8399073e0e6c1ce83f3080245f419d8dbd1b6e3554250811b1ad11da619e83f50ed2143c3a8877d863e0cea3a8c4f50ea11da60ca809b0a1e10a44a194770cf21da427a89488ed30e641cf85270f9e1ec424189488ea312149b4885e88cf0e641cf84f508ce48f21fac3f5067911ae1ee914887eb11ac1fa831d10f10fd6235875102ae11ac3a8885b13320fd423583990ed2023426d89088ed3145c23587af0f723f9c3a29079024e24a46d9807711da47dc446475188d6053c4a9836d10ea2424235899901ca0e641684731a2f64bd22c0c45509750cf6235833d13790b461ac868905a20e3219ec33d09ea2692249c4f513450cf619e89cb092616040a7886d07320e6c28884910a4e1f4c3d2934f12ee0f4c22d84011b7116064b28399073e0e6c14289c50b0219e44d284830f6a1e949a7846312ed160697a86111065124e1a289ae868713d44cb433d867a0d0c436814f12ca210c4d2433d88d60234484833d133112461cf839d025214448be442788fa040c07490fe85c713dc1cc839f073a0b8c21385e725ea19e424191450a550b8e3d482e2868714441a1448588d60fcc4cc84fb130d0fce27a84f712f50d0e094839d073e1b4c27c87310f9e20d219ec4fd10c10cee1cf839d0a4e0d0c3e6833d06761da21a2c3f3090a124c1a28948874f13e41d3878e868b12444d24343873e0e740088343068a45f2249c0f7029e2142214c399073a13dc2144485890a0e6c1cf850d09261ef43e8852a89731a9c423427b84f622ca242c3f308d626621f9c46b0ea21df41f9885b08d6053c2488952880314243f0819500864b7c1e1858125e90ff61ac80e5062a0ec21fac0e510f10fce3be8513091a11ac1cc839b09ea20041f98dbd1b6e12fc1fe83f51a090fce3be880109ea144c246846b07360fcc25f8dcf09720fd468643f38efa200427a851307360fcc1fac52707320e7c1cd87cd0f9e1eec3d88493023212121f9c3f31b9e100468443f387e60fd468644b980c64a2c25c480189ea144c36a839f073a45f2214c80108511df63a8877d139611ac41f887110b520fe0a7883e90f3242443ac46b011920fe41f88718a1a1f0491e483f88d6210c4a947c18f9e1ec441b477d8f821df2419c279119d1f06286848d09ea14242358399073e0e7491e84c10f9a1f3c3d884850906038433c813525ea45ec6df8dbd0ed11df623589bc89b7039426d475188d60e7c1ce81290a2a03dc41987c10f7a1d4441f813d068a1df427a89bc908f0c74365483787320e7c41b47b7a24244a40ca47a187ba020a235c15508d625940aa846b08ba250c36a8461127a0e7c1ce8151108e04a428b88710f421da427d894885a31edc16844db8d120b42235c28508c221d44b8887508c2136c235896890ef09e446448758a6e118403c853b07320e6c43a47238e463bac9e748759d0e3e848968fb089b7054426d486187320e7c911868d2125136e43a836d0daa0a14232899d10c2145c1cc84fb073e0e7409487690f5e12143d0846112e20e6c26d811907d521d61428465138921c61cc839b269d21ae03c83b090cb03941d8449186da124242fc2791165216619b821a89230e7c1cd85130d4e124490044db82520e7c1ce84db0ea204f2426c35d232d211618f900090870e641cf868309fa424c978483f8a2a20cc3e08751118920de34184fd090520ce1cf839b01ee124a244c0770632049a168c4890996122a0cec2d103392026097880901d920be0bd85c5040920a611481c0904302dc0a64811851e0c949bd9213003d073e7c68e89039e3dba405c20b052a08cc802803d003d10de1c081a104ba10dc1a8830305b920161908274849f3f9c411824e89a313fc981404ba446012c40f84d10f8648f20e1c1c321551f7e1c0832724c51bfe1bd90cb24ce06841a8869f2a02097235fc50f0a222992338c4f72605187e0468bf68b6f) (ReplayFast.packedGroup 6 0x9fc41983f509fe33045298ae12a26211a1fac83304162074421884707020fd4a899509102a1f02423c35d0a5e0c7c8008c46908720cc18f900119a520fe1ae828504fe33a45348af50a5e544c628483386da0dac53647f38fe61dfa13dc2851791000613d80008a5b09ec296477f84f61dfa3d6c27b0f59207e13d91108f4f09ec3d3471f84f61c7a392c27b0e491c8613d87208fc3034417281510fc209c418f90011779207618f900114b91f861b5836914151a7603b80ce8b2f1f8462a8bcd06e24cba219c1bd20f22e2a172c0d102aa0b921f8d2b91c7a033a172c0d108ca034422e80d1022a0b9451e853708c2319c64485bb18e617b4646871325663f047e38c250ba6544c31143918a6e3a1a174c53b0a6e3e82172cc8904e62e6a08ac15101a303444198ce3190e023460583150722333a068c83b01a20ba42198279103a0e1427c80c3260a117ca00863d01de09fca2492831512064c0d181a1022a2cc400682e501a60c2c1f88249026a19e459094630b2e1a743d9481d84e24e8c5e647ab870645d441f856309de0d5481944d184f22d8a219c2e904f20ba441d80d109a2030c1c284f9050a2d8c674820b08651b961428b6289a30a141388bc885d320ec27c883301a21344372845f280231cc59f92350bf2027440e881f0f561f0c174842c8dcb32243728b3f24f6525a372cc8909f249ec29487cf102e211c646927b075e4c1406183850dca210c639483788b6009a372c4f90a521f3c40b820b0bda52f437283350cf241bc314826500d220dc2b6835300460b12268c83317361344428c2731911210e9b4927501c203a41f3852b01de1f4439f845b024201e463344d190662e6c41d87f9191a117c63984d10f9e205c421884797da488c63e4843991a0ddc59f845f18e6134427c906f0fa61cd43e7881704de092c5648843019e026c9e985e718fa1a0c372484380f221062318c668523082c1c2931726b24f7c179826110d203a49d0829109da50c241dc0d11066322c41d828519cd20fe2b19351083b1074819483b991609e41388b6528022f2a41bd3a11fea045241ac361297920ce0a780d181a2055a3eec30b26a5199e7f3950927da0e04612456b84f60d8c3e687cf1046205c2b592548bd309ec1b1837909f214a483787cd0f9e208c40b856ba60e3c5c37586670b2a15ac2f487dc90033f9c41193ed04ce068461247f984f24f620ecc823260e1a7c7f393e501de0bf40d68095052a0282068c0d103b233923f5c28315e51f063c78aae8f7b2f241418a9c8efb09bc57a4731941609cc534424f9f164634735421da6fe4fd433c812f2a461b920ecc0d1043a33ac5368511049e2be403b81d918aa03d483c830f196507661278af900ee13e419081d90f9e1f4440b873f0f1e51ac0928c1101c203bc191828f058652548148110849f144427c93f103b231543e78327102e1e3c608818516ce0d8c1d68cd2843b034410e8a6d068e2f3210ecceb01a308740688ce3011a299c605824f01e633841c993ff178e082c398424f811a302c533824f178e082c1be8731aa1220549118cce88cf18f4225424f811a302c5338db30e92205c3c784ff08be32ea068c21d049e119c105837d0efa1cc4105850f14d21f043e687cf1046205c068833506c21c1450d818506460a32068d24d01a2294a3bec20b14d654243b744678efa13e43b487c10f9a3f9c3f087c10f9a3f9c6d987cf102e13e41bd87bd0646119a3e0c4f926051ef628787cd0f9e3f9c04a88171b660d441478bc916f60d84068924d17651da6505869b14d1093e10e876904160df400d87bd049e1cc6a848730849f143c52984d10f9a208c12791d31459093e1cc824e8f7b006c1be820b14d632fca8487cd0ce11da63b487bd0f821f847f387308fc336cc9f68b8a8f8313e40ec87cd0f9e3f9c41188171b664f94983878f01de1a7c0888b7a8f7b08742878a0b06ee117c52986710f9a208c382869f051a0dec127876106460a3c37c8111283e417491c916b03d20afa3b4ca6b179636cc7f387cd0ce2117c65f476782ee3ffc0978766843b087453387690f7a4acc62747bd96c247dc13b8af28ed32d841358bc6843b143c10e87e10f7a13e43e08769292e13e438892b303b231443e78761102e1e3c60647698a1e14a43e68fe727da1da459847e196ca09f467347c18a1e1df427c87bd06f21f04a4b8bc9016a4a723e0cb1127fe2d8a3dec9f5292e29a23beca6b17964ffc67345f59d3e049a10ec5f504391da65b287bd03b20c8c49587cc8beb19143b4877d0f821f6c959827b06c613e41bc8923253a41bca6480870b2a1a842f485f522221fe48bb47dba566314a3e0d2b316611df628791f70efa0c8c49587cd247a149c27c8cd08efb1ef413b8af7155e4d143be47bd96ca2c843dac4f90efb1fac0ec47698a1e29ac4fa8363075a29723a8c9f504ee2772233c78f16f50a363548a2c849f29ac50d84f908cd087613d86d5094204a41bc824f11ca2f2c58881d909f20d8c3e687cf288241bca648087102e03c42ca86a10bd208742fa878f0f4e1dec959828c849f09ac1278b650e631f340ec45858b0a2c4413b8a9c8b0b09ac1378a88894327d41358a0a89272cc41358b8a89230e8440544858a0a400c20a861b09e219b49dd858520a6001c23f443b81b210ea241d26f022a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b442041d98cce09ec00d81550b2e0e541c982b1032a1b6437692f50cf20764219803d0b0e064405582290a560d5c3e687d11fce208c39584e910e61b9444991c10e630a541db46e58f822f245e692550c961b3a274c6350e6229b443e84e90dfe0a54898443382aa165c37284330f7a210c8fb93870fb510ce37281550b2e0e541c980ab04664c54219852b06a21fe413987cd012a33a2372c731262a2182274c6e5238221f2219c1550b2e0e541c980ab04664c5429583510ff22f3404a87cc83b3006c13d8667056205542cb86ed072a0e4c0ca85090a561f347f3882308660d4404993f526f608a405687bd108621840ec87da886718d436c90a110fa13a4219459799ca0234533859723ee2222376c6ef02aa1bb429587cd1046220444687bd108606848fb883310bd2206371889c8ddb1bbc1ca8393032a055405586170c0e08bc116852b058e1f347f388810e621fe443986db179a03141bc81a90dd922060b88899052a224a427c7f901561ef2423c1191df1134608d8f2c8563006c284812f09a20ac48ad884f04f613441be801b056205548ad84c1025e1b64a6a92e106ae082c94286bb1e9a3adc7e8821f108d0ac6158827b072a134400d883f06fa061442842b18562006c333827b02aa04bc268837d072a1bbc8029285111e1b6415a835722060844440489d8fb621f2440c5090b2615b40d281fb03fa01742d0825e8fb7210c44087db260d226610588932a22470436d9131229a499a449c889108318d429587cd1fce208c43e950910810ac600d827b072a13441be81550cce0ac4428888f911a0684447820303f60cec0208190911f48e401a924f05ed22363f0888999ca302c5338243189d1f8629587e10f9a208c43e8881908609f442d930690fb289c53648518416202406a8170856309ec0aa84c100360e54268837d025e199c36c808d01d203ac0c2885105620d5c10887b30346220429587cd10fa217a440d0cb284a017c705487d84fa1f8242fc8231fce29a41338ce890a309ec1be937f1fca0edc3d994351c15213e41f820b1d81134613d81550cce006c268834d06f60e4c07987f9109e1ef23fcc6350dca10cc7f387cd0fcf214c29444d189a21ef200ac01501aa3f4a268c27b025e055433384d1006a51d42608e0a8f830c745bd4769a0d61222372ca5309ee1da22cbcce519c22f1c9ff8a6689a3006c13d886f025e0554333859701da003c2684597811a4e3431a88530ed214943e68fe710e62f342cb83230129134600d827b02aa13040978667041a03b406a907f1c16449c26894d50dc913461ca87310dca1f042688ce48f8314ac3e68fe7012a21cc5e646e58d76217c75a80c91dcd08362b6938d041a05c2333c14f04f514b693492e325e90fd6352852c84f70fd4232827a88771a24367427b88760fd413d8ce902a229a43e086e52a264acc628443b850a10ea241c71f0fcd10ee21d8a3d04f61b9464687c12a264acc612443b84f60e1400d86d9260a030c3e086e504160d5c8e0843b04b50fd61fa8c870cce055c241940104f22d82241c271178d0b4618a80e505a10fd6333845f10a2120c1fa850f0ff219c443dd23d19611fe61b687cd0fb2208c396915f0d3e1fe413c827f0fb62a249ba838103c22c82429c4f509ee32c2428c01b0cce0fd424181570a56500436c87cd0fb2208c39691d129fa09c44298b8b10d22dea1fac85107ea120a428c6670906214413f852b280218f457c87cd0c6a29b4a888fe7108341e462a4801841626d2241c66708be31cc4208b3f191a19c413b8ac90f9a199c00d887b0c7a1a544008a3d0186120c982487b8ff2210600d886f0cce006c30892f5191a1b6463984f724fa3094420879f041640141c08ff5007a161c8cd86db10f30bcca884841991a31cc33887d10f9a3f9c33384f724fa30945cd8db3147a21e45f6884118f921e600d86d910d2214a420c73f063a03949f9884090ef029400f47698ed229b2333c6670dc921d6072812290e31a2407292d68ccf199c643828519c1199e13d87c10cce0a14674801b10c632f427b86711f521f3431488232a22216c8af4667991a09ec105801b0db214244318c730ce21f343338a3d070a1c64936806d0c2e030c0ef431980ee0c64092486d8c2e181c0624869864a05dc147886926511216054848490d34fd4909941f041a03a400f48678d120394663486194d220ce13e89f4903b32343548c248dcb207437247f98ff220ca42fc2e504e6216e67486a918a11f063e08ac905063222429c853159209c454e485384fe09bc5cd4851991a09c45e648478fb62d9a421cce904fa2d9a41fc83f151209f457a483f850609dc5b147bd8f7a2f2413e8b108f7b09cc1358b628efb1ef4139877c90672c441388b3e903b09e413e8c888dcb1b9459f427b903a09ec5cd481d84e221423f0cb5b16ce540c59847db8d522cc2268cbc727fe33820f2c1e527f50b965e686a9170d0a361468a6c822b33043548c3c81a30c4c78e401b80360344645811514d609e4138827f16ca2f2c57b8ceb2a261f6a068c15501a1006e172801b01a21f841fa8151103a0d74142827904fe13444fa8a890c7a10da40ec35d04f22cc429789f487eb09e45b3401b81a20b943f0801b07e91f06142827f15e91b6e36d905e8037054400d883e87eb0b9408a87e1107e) (ReplayFast.packedGroup 6 0x133e1c2882089330c2c18a8be489272fd46428c990097039402540df8a42055c06f850701564da4437845f0e2e124c24c852108b6131a24cc4150a3a126423e84f10bd6009a24cc51d093210541d2905b006a10f422d84490c32182401384b7285215c435a832d17ba3e2a24cc41508b6009c278847b08fa416c21e86190c1203141ed945b0b5212da249c4150a3a040c0a180ed20b6116c01a843d004e413c30c849909e2516ca14847b0c5210bc80b906f09f213d464f426585463d32126c109028609a4124c34f213d037e28786d50a42055c06f84cf09ea13dca578bfd06da0d6418a937526ee1e14314849301de042c0a2814318760a2c124877b0326081c12682651761124e9828271176111ae052826888a3082c84242e5814a0aee01a8194844703b400f809f0329052643692f481bf14840ab80df26061f343e78823102e0524172810b04460ccc98284930f2a40dc15d869f05fa46b441f422385ca4be408586270a424c0c3e788170f9a208c28e930509261e5481b869f0576088c1d2847d08d50aee15d878f1929088e84287e106a2083c30686768293037c29081570a3a165c3be845102924be4a6685f70aa6088a2fbc0030bed0526199859724f2055c3be85090db214740a48143017e06e42fb83a508fa115425d94cd052a0bda2fbc59724f206e41998509014a065489380410bee47cc0e28acd0f1709cc54a45f78dde08e2228c5210b2e147409892f9299a11442a9c47d020611ae3a8855688a314842cb813125f2533419692790efa1fe4111c0ed08d60654314809f20de0d941a141318a121b6428e87eb08fa110c27840df8a42055c3ed88010aa64be406f82230f15037e97c810b0a3a148423e82951066037c87483d308a204c42ab80270949154e2a9927d27462f8a111c50f0292050c1d282230d3e17da111c6270f860db428790850fc20d4410785e70c3a088c17d8303251e004414283591831088e19682228f87143c29090850fc20d4410785e70c1a19dc34f915f104e20ac40b87c302d619c491e8cb68cef19dc06283db107f118c943467788f619da400c52102ae1f6c28e86d90a12165c400883f100a0ccc29085971f6649e40ab884125f206dc42187190c863e4c104827f050a2a82421d2f9229618444218109028a05c41a780a5032a010411c4843a2ea0d344da48418a42055c1d280bf014a0654893804110821c6475780cd1cd521063088238900314842cb85090db2055c28e8801107f11f408184f1106643a4228855725f25332419c4bb0d3e505a400c52102ae1f6c40047eb8b2e3ecc93c8509074a1fac3f3871902812006290859724f2143c7d485290c521f34411915f0d3e1fac97c832d08d61fe600180a502f240f4a5c819488d703b40ca809f003e09a423547eb8b2e142436c851d02860e943f3871924da185c34c847b0b011f9e30887e1814a05e411c47db8a421df43ed878b900a1f843c587c326051f861b6827f071a0d641ae8ab48fb7082c84287db070a02dc1d783428efb082c1c285970efa05c48a587db82064c123e2ced51f090c161ac83048f83027c43b477d84160e0436d877d0e32456c93687bd8c2e1a623bec6110f3e4bd42c38698894313d42504751a1d212ea376c29502e11b9631491488cab2f0c32a8bac8ccf018c85b465587564d3a249d3ab17422ddc2498b988bff31e4638922317d1165e8ad85ff25e916165f5950317b50b962908715065a189c1724553a7560d641b6850f062a0042274c4f509ee2942250c4f71971124e911901f26050fce1f9819e88670d3c1ab441d84d20d3c20e42e5886630b41728bf48867143c2198c2317b6212461544338a1e0b948e888a517d50b968688d2085772fc41398b76851b1aa485c91d083b34e1c3ca418ba70e474208bd3f523f60b1a08ac1771ffe08e4377937e8127006c0ec827b0a121c343ea939702aa199c049875109d2045409781170982062c03b8e8683172be40b0837928823c0408c8e86822b09ec0aa801b0a1207643ea84e90e1a456c2c2922d03160df4813860b0cce1b640ca84c10576045419782170ea2382c05790611e722be40b08d2a842f067c36d82f304b9045615d87c48127006c0ec827b0a121c348ad87d5272e055433386d929aa044c10b922d06520b942538433012602b4019888909820a3408a8c55187a0de427b8e8701964a7208ac6bb06e203d4795944109ee0452146c6bb051a3f42172c27b03b2006c3868217245a0ca4181837d29aa1424813915b0faa4e5c0aa86670db2065494284c125c20d5c444863505ca01c470590610aa50b9607081270e7e1f443f342178cce006c13d81d90e1a53540898509204e18048ad87d5272e1b642508493062603d410b84a723024e742198ec9016a1aec1728f1c842f055436c819509824b8478c838f0652085a274caf304ee2d82219c38f065246ba158c00f000603b210bc01506ae085c00280ec83b3006c13d85090866409c8ad857f03b20ac40ca86d9107e1df4052822d245a0df40368357226a077c398832e886709ec0ec815508661fac670443384f60e540ec801b08664bd441f877d030a2002219c27b0726006c0ec82b1032a199c36c883f0efa185c052822d08660d5c14a83b70ca9076600d827b0a12076481394d502aa03cc15881950cce213c1be87e10867)) (q (ReplayFast.packedGroup 6 0x11bc1e9866b1af2101c20288b904064b940bc87110866121c9cd9149286e533433985ab25e910ce034903d0a9e49e42d6843328c640ec2d586fa8cd7148423783d30a36011c1c98877114e19ac204807d00fe1c4436c8693025e045c4518f0f207611f40b884b104525022451c103069e228a349c1150d2519ae290846f114e0f4c28d8047072621dc705812f0e22100420685c30b8e045c24387bd018a12c433590bd259a4bd2455c8b903f6170c81e48a98b8e05dc3de4693829e1a4c0ca48a787a612dc2f590f31da922960bd88b8822f05dc08b489da05a22723abc75705ee0a5c12948a3a4061fac25845698f8204bc0828568914312dc38894cd2005227e81e8556913b4f5c2ab41538d66054a2abc2030aae07ea44cc20303f615f487c41d380ee4b9a0e7c20920de2a920b2c1cf02ca39ac0e98f60912751fc7c54847908e3c7a447c74d284522369f88a929113019c02e82029103462c118443386fe45d4081829b08651fbe1e9845b0fde103243ec8430bca3a5c94e4877872a011a30ec37d041640142c1819b0c3921868e482388f8714740a681090f86080c42fc1fd02f2020a3e1c51d217a29ec25841cd80ee0732104c5e5041227922a2c5e50a8a08261bb8208836b40b492b9209036a49749f543c98a561f347f383c90a2241e45ba8b8900962e421e4c7c314110826104906e83af0f2468841cd83ae073472148499092389c0668e9a909f3a1c0658ee89093032c0648e0e83973a1c0e58f6c908727944e8869b13c12106861806507ba12da41fcaa10bca2782419c2310b0618ca413d07f28ea03b2410d4352245160e11a8583046120060e2949f297d19de076867729d11da63f5851b20461da401383568ff34eac3c185448fd713b4a8c83568f07143c8378783066a01ac51494bd1465026600f87c101311f6e27c84f717711e862f587a11f091f0e508804b13fd1ef623d951927660312312d3ab0d7e1514981869b0f9e287c3128a748efb04141a780508ed3546425884b507ba40ea35fc6bf0a521f347f3887314ca1a6c53047578b8a54c236ec0e50ed21492349c2b1207119ee9e583b68cef043408280a28c330a14138827f1541181e1b68367146917f652b8a070d36296a2dac5050b2515c626f847b0dee1ef481345578afa172a2a9c20b0db915165328a23009629e2271c52108dd037e34c866d0961028e06f80a3003d133e33094be868f2a6c4ed834715dd124e4369004890f181c7d992f488d70c7c134441d850a09c450743c3849a3f3a172c10d020a007a162c799004909a6189831d17b509368688bf30d062faa124c313157107969e281228373153c14d41b789be46620d5c5430b460f0c2064145851e0c0206fc249003d031e35a86b32151011e29081570a3a031c213804701564da493a824d01be05341a6909f0ada0f740a2416583ca073a0a2c04726d2031c05580df0a42055c28e842724ea09340a6834d213e15b497c84cf028a05dc0b284c701124f9c037416588b6011a0a2c1570a3a05341a6823081bf031c02392750a42055c21383a4808f14840ab80c7084e147406f8047025e027c05284cf003e0e941f383dd25f20d2c1a681650b2e1a3c0d5814502ee4b040dc41ab898e4a1c259900d1da9059697c83dd0a3a06ac1988177058a05948ea928683574d249ad847b0975059697c83dd0a3a0b1415f91d50662452425d807d08f6059434984630a8a4e6a0c1c27f04de2e8a0a2c2bf066201f403781ab10da08ca075c6b50b69011e06f852102ae031c21380eb028a0e9405c8183008e0b942634047830604d426f84270a3a12cc25a85eb07b607040238089102245b40db41458a3a109c0a28135032a4be40a6834b069a494c0db84c721d2518c231807b046906de09a84df032a12cc25a83dd23aa16240c182c4828b04d427181950522133c2288ff50306051411c40eb81be14840ab80c7084e147407584cf04d2131c1d283e725f20d34929856d080e059411881770bfa06dc9048286854b1a0c24342698a42055c063842701d60e9429081570a3a037c06392f9029a0d34929856d07ba12dc2598ed508f640320e0d2770549061e0e082308263197c11a40df8a42055c06384270286037c09884c7030e04d4270826903060b9620383ff008d051687594668263031c2908157084e050c06f8109028a04c438a82b59d6e032477441878286061a13ac36d06ee45c2134c10904d20d3c04c418781d61072098c19501d6165c1a782b502e1037e04f846a818f037c2908157018e04c413a8493260a061a13ad0e902ae147436c85090b2e09d427884bb299a110c97c42758b2e49e4263847b10da06e630c926c8263037c2908157018e4c140988493030f14ac3e7881704e215c2098c0df0a42055c06393050db214242cb9279030e4be41c180bf0c1204c40528333037204d417b8041289d061e290859724f21474a668557096a12dc23d83dd0d3221b41118187014a08e2063c5210216050c196841d014a154c263827509261c5424c8407018d09d60a1841d098e0294085832d0212040c3be859705ca065493c8757207a186406381c504ea10140ff461988c61c622a9c5210c32124c38a85528c3302941728e0a883b0424081841c8c130e9423e84551f0917de26f847d0cf515c65e292f117b1154e19684991f15) (q (ReplayFast.packedGroup 6 0x7cc023814f068d0a5e24e90c700fe011c14b915b0a123b041a68397226a1a6214bd0c7008e01fc28d852100f6218411a834d041e0e5c321863307b616a409a84df096211bc203884883e71274863804700fe07cc14b915b24da08bc2a081fd06521a6214bc04700fe053ca6a81f300f60a5c229c1770c524eac3fc85e507910a5e443851b0a4208cc107864302660a5ca5a41f390921274a6a90c7230607cc8ad845302ee1a62229c19522b6443c0fe41f3a18e01ec430823503e64fe21a3d3ab068e09bc1418a0f27e201aa14bc46f088201f49e587c0845306b414b8356801312ac0d6800882f306bc0bc41ab8956492c051407f808e01fc29081db072a06140d583d308c61c441be820b0db205c42848851032a0294114833d8a360df410587eb09e20bbc0608453076e0cf422542ef8a3642ec255864119da436c25d41ab875e0e540c2837d0416009c1ab82ef0e2218f485d844b01820a5c26381aa867b543c17d4297852e06bc24842ef830a0bba17dd03b286e12ea177c37d0416009c1ab8851098e065405281ab04530a541db87c1035a12aa0d5c51b0ed21fac33982ef0d720f6c2594131862621d203fc5210262118c388855700fe02bc284852b0fa201dc190873f0bea06aa03fc5210262118c38886d908b6155c0238393072a01fc2e0833d05f6101c20281d5045209bc9d842298a561f4439f85d500ee0c84a358e17050609bc06480e51c122dfc11490a08bab1afc1418bc085f701fc0988047072a155c29084630e220e4c2e0833d0a121b641e985d51f0a12dc3e2847b0d6a4b1c86392f505f646122eac29f021a12b4705433d8a121b64231851b036a1754a0194bf080a0cf419d90890de117068ba92f9021206d42e094bf080a01dc1908e608bab118c0da88a7080e1014a5f45c18812462c41245578aae110c098845b08c60f4c28d807f03b6058429587cd108617949388aa4868f0b3c1a345578262116c23183d300fe076c0b0852b0f9a3f9c41188430bca2a94a0793e524aa1a7c07786e4868f058441f83470b82179454c8557154517064ec89e30aaf17b4a13454f8aee515a1ecc3d90b4612da219c0cb024900b630d802d2005058627b816113b10fe652d93f1188904c6023852102621c34437846e826304c4023807f011214841ca87110df2197c0a78f1b0312019c26743e9a8ea1f94a16806521423c6c86191fe85c746b4a23928683d3151c2ea413180fe022409841899d324d140c4413180fe011c290839502621c3437c865903d2133c8d6931d0a9d07a69a2814f1d32062629487cf102e062492d8aa30bca278a0c4ca910bca274a098c5210e2221bc98540eb952e17944eb407f80fe04c402e8047072614840ed9475248241fc84d8f1b2186146c1e985831ffe08c40f481890b560b8c36d82230e220e841f480ea85c71f943f583f8835714ac39b80ce82f31ad417e40e98d3e03a2098c5210262117c349416788f61ae2098c13108c61484098807f008e0e4c43b8179029e51d483f81ab02ce35e438882e30866170c17d86db2142121c7e2443391124b9411142e3867622920b3c3d30bd612dc38884ed08020bb42068ebf05ee171c2438166835741fca3a8065285a430c7ff82230e2105e6290813100fe011c1c988770fca05e40ed81ab02ee07ec03388aa835706ac6bc83d30a3641fc41382e32186019c44481fb0b86171c11487bd06ae0fe675184ba85c7065438841ab87a617ac25b92eb0356080c45481fa83b7053c023413190ee011c290866b008e04c429084c7004e01fc1c988770fca053c417907f0df2076c3de87eb0b82222483d41db8a3612d41718ea328c904c6290807f10ee011c1fc84c70262053c83f8711086604540ed4433a186210403386b50aad0fe60a79474826322743f284b725d6080c2d1855681d303a42879387260e53b438240e98a561f343e78fe7102e03a43ed813127e22e4a14fc10d0ad104c6508925b13fd03a6439941b206e29e492d8a2280ff21dc0238521026201fc07483f926d20a7c2348710853f02ac349861327a60a7a074c13108b603a21fcc61b29e2400c1c980ab26d20454243823924f219dc0bd87c281d304c429080ab098e382a03fc131008e1484219877d08d2101c1fc807d00fe028c0a7936901d240e4450477d886604c429080ab0d26184ca7893d301060ac49b4469390de1c42219c13108b610ca0bcc00302f222aa219c13108be04c443b8521113a146ca2d889921e616b444f8069250d04c602388770a4210cc1c986930efa101c03e807f0ad21fbc32f813104720d441a781e9020a0bda3f7c711032a045486285f70f411df6263930b0cbe19643f080832102018c76a87a08d270e4c33586930cbe198441788870fc2080c0d481a70efa15a409882fb86a2083c17d87c38d660312349c51b07a61a4c6bc84051172080c972817902f606a40d3877d0ad217dc25d87110d66121c062469387a60e4c34985c30b8e1c4436c87c3041e428424347c38c8603148a986b322191a4e3f788b88cd74c2c3868661105e1be431382030352094c0a9c47b02a510ce290866b2346011c43b84330cc219ac32c839308c61a4c28d8ed50f865264259469387f2018c816885e8cd710cc32c866110ee1484101902d291e153e28d84591daa443485e84b288671484023839310ee) (ReplayFast.packedGroup 6 0x1b649948165012e460493641db8db21c64936915b0afe18842aa85e12309074e18f939e83971b8403541c996861a6c5a34191809206440e481cb09ee09ac5c2927d0311072e0c8818b9842062c63d41c996562cec27b927d168d06460248190838f01240da8049030d07165b885ed16e50706665808f199906d60d58b9f04fa2c220d5c27304d62d0a0cecb09013a2e5a0c8cee304f209c458c8b0d160e1aa427b94c8831f107c10a4189a4ca2e8a0c3c28504e209e458a416f8066445a0b2c56d03290056284851b006643841d281952796106c00a41618322010401e8194806700cc15d41338a3647aa08cc1fd231e080a081c20b045103ae7c38fbe81471f04097925881231acca8a407f8676172a036c59d03390126023806d00fe0df491680a30092082c0758091065e0fcc023806d08ce0122048d22d06fa082c98b8347055a4f7c179905101224e84231802681d71b6c9ac832e8147011c03f806d245a0df4024846725fa082c0f381a320a24c543e0950f07410126023807f00da48b41058049014603369b480ab1065028e024804700fe01b4916837d0416546c051936901564144011901d076d028e194820b2a36403c1be90bb095606ac2d681e72a1e083c062404fa1ea46e2024c04700da0df402480c10146013c10588211101013e0518049008e01b403f848d09c60f841e9804f04160df41ab80c1017648b407580cd030e0cba027c8870a66346c6f98ddd08ae078c0278591058a0f2a075d22d0416067c227844a819b02943e085ef052a0cba051c04700da0df41058049018601fc22883b72a1e535491683290fd6030428d84e307a6113c22581a503ce07bca1b82fb262a0d5c6f98e050152471c3154049808e01b4255807f217616b4051837d0416138c1f083d301521874410804881531b64936850906c90126255922d217616b489c888f0c7e18a4181837d04160864246884926ba0294097813306ae0b04144833d03760a742af8347055a44d424882af009215842bb93ab0a561f3405480cd0506317c3738a76819b54243c140a98d8605bc3a98799079639ec79281191dfd028e023806d095601fc916837d0416470419481ed0fd6138c1e981db05de4d741ab406d80da116c051808900da116c036807f0a4202ac263807a8147028c023807f00da053c9b480ab104e0ca49fc8ffe814701b420a80a304c601b422d807f26d202ac8948848814701b422f80a300da116c290804700fe535424e900d0156131c4248447293212da051c06d08b61484023807f0a360dfc0a681030212131c05180a9056901ee74380cd1d6d01b6023807f03121d8403681db00f603ac044940307a651148c687c481d701b4023807f03121d840da852103b6063c9f0816108c6112426381c1275650a40e580ea82c314840ed8047031e01b403f81890ec206d44248463025e05840b2865d03e616942d1928701de14ac03b87d11cba1cfc0e4812482c30584104888d13a1063e036804700fe06243b081b503b6063c05784e308a6072c20281d2831f14840ed804700fe06243b0806d036a21242378541040a05960b28297038d06260c4806d03b6063ca3a946108c601fc02380af08a651d41e9851b038a0dec1cb81ff0a561f4c39a869d013617dc2f584bb080a0b9c0e941c5a4ae0cbc0e2418f83120f4c036807b28c6063c8c684ad00be1f120c7c18900f6118c1e9806d03b6011c03f8849031e0dec2b4829f072e4524173806e831f21240da818f040b05844218209111907fe03282e1069a16ac78d4189804e01b4044852103b6011c03f81ff040a0dec1f482e309c64f840c484c703950816a3a808924ae0cbc27193e1031207160e2948b297d07fe03680890a42076c023807f00f6212423793e10312063c1bd8569053e0e5c1ee806f228e45220c7c32f036a2002036c07f008e01b4074c32927f21d9a036c0e908c6011c03f94d503b601b428d8443031e1b64284857109e101b629081db008e01fc03d94d501d2454c27584e109de106c0c7915b00da101ca66902280db49b430b915b109208b411781ff080a081434c838f00d907fe1e9851b0f8a408c85e83870b8607fa0c7d3ab0792179431240e9808e01fca6a852103b6138c9f0818f211611240749286831f076c02384e327c201fca6a807b031e52642ab902d275615141e4455781d245220c7c521031d059e0b384b68a83101442744918d7253649aa43d987b21732229c16110f90d96036886c869b41ec861823080f7113c03d4347910e4d041cb4297871e20a2107c20f271d07ce2e8857d0af247848f2832f0ad20a7c1ee806f05ce4a1a063c37b0db501ee063807b00fe148423181cf8112063e263884e818f01ec32b80c700f618e428d818f004605ec129844108f645920c7c0c7008e01fca6a807b0c7252041948653014a535431c93e10a36221c119846308820d340998627077a13c42c587bc818f011c03f94d500f6053c290884908c6194ca4c87e127a617dc26387a080f7011c03f814f218e01ec84485a129aa190c10785dd046649b4229407b893a431c023807f0c5207cc14b807b0db2456c936822f0a8208b4063837b2309031e0a780c7280a0cba063c397104a0d940b081ce80f707cc14b80a5008e01fc03d8347218e1d841bd818f046615a414f8351041e4e6c0638300868f)))) (q (q (ReplayFast.packedGroup 6 0x274216840f04ee04cc27083291106118c4eb41b789ee1f3c3e8872b007e00543e68823102e1cfc082870d0a12409c8ad860b0bce1ea402494d50ec2085c4fe850f036d085e04e841b085906de02489e9139e1b744f94105809213dc1f4850f020a49f42ab41058a1e0df40ac8323051e050437f81a103c24dec082810d0d3e007c448821129b50506147814104ee01dc4f989fb06424fa491741598a1e13dc0ac84cd04ee28844f1831d064e068437f80ef024a4fbc0389471149905664fd878f13d105064f184cd139d00fe290803f02ad039e1c090a0807f1f347f3851120f21f3c3d4804909ee005401f85090e1a409c37b922d0bce182c2b680e7166e027413b842d158603ae20783290265039e3868509204e1804305922d0dee1b641be85110f9a3f9c3b0821706a249e40a080e7060203bc09d80af0f91039ea6a8521035a0944256948f109d00fe3e68fe70a2241e43e78817009213dc075803f0b4653543b0849d0b522dca01fc015245a0df43e68fe71046012429093e52572099c983950901de02bc34f8211029600041a6912b21d207b44274001816202bc07891f70ec206b431384ad109204bc34b80ad004200fc0658e6f1d2a394471b815909020a9c000873901cd052e26f84dd0ea206da075c0150f9a3f9c28890790092148407585a3072a0d54147863d0df2434c2d5937b219604140a545aba24e526a2d4c2771605168e63084cd166d0d563e7881706fa14443e68fe709ee12745b982771606068431e825d24de0d4405793c905ed03ae00a837d0f9a3f9c411852127ca099c983950901de1a7c1a883550422162c28d834d07ba44ac87484e7036e19849e5801f072a4dec3e5862701d5162e1ca892a8adb1c3428490270ad71f342afc52103eb07d4874834c8aaf27ac2668a328a8b1424936818d03a515062668b43106a2c6a299c023020514b624e8c1c8a2b290c26689ec89c34744515449da46a1e3c59444918a221e4a241c7cd1fce41e40354457a39a1e3a20dc40f02650d3e0a78a7880f7278413b89f8802b106c9d8807b08362eec03d8457002a148428785290f9a053c7f388230bfa4ae49f2930724aa02bc077869f0c52454c1a78467a1d2139a22bc07b08362eec287864500f6012420d8b0d11c2005429085270f9a053c503856b069a2ee487485090e1a07d4813441b80f6012420d826b09ea2d4a20dc01500f6115c00a807b04d6106a22bc5e508a7053c52d441f8a1e0eb4528441b8a1e012429387cd1fce06f40a789f085c71c3466642cf8096287a03dc07b059e0b8c20d809d017209f45ea40b989ee02e220dc2e3059e012403d8b15162e17b429587cf102e420c3418b0e85c7005403d82cf04d613dc2f2804905c6053c4fd42e3829e0b8a1f7c4830b7d0b8e29587cf102e13dc2f289f90bda420c34189f2859f0b8c024807b07de0b3c1e443ef80f60124171850f002a13dc29487cd0f9e205c1f787d30f4a13340a78a11069a0f141e9865487df208c8e88b17160e496c1bd8b0506460a3c04a814f13cd0b8e1718015009201ec27b852b0f9e1f4c3e888170f4a1cfc2f283e9206e118c13583f30d3e27ec4f7925b13d2044407789f300f24fbc1d586c707dd0fce93e89ea87d329e491a89fc879729d491a89f887932f6491a8b18874b0f4c1a6438f8a2213dc9f88c6117ca20d4035437f94f21e3c5114347a7e2318217dc39505f9092e2f685f113f501ee00a837f0e1a0bec1a3814f27c249b429084c70ca63f2c1258ee924824e7403d43478a561f3c3d887a90f9a00541bf870d05f614840a7915b0cf249b42f384c708023e841a381f5175e220c5e241f58a360d3498783db08f607d21bfc2fb09c50d1e50283ab14110bee23182e309ee0f4c17d850f0a521f341a68049068e0dfc507434d90463f9c28d927127ca0d34983437f89ee0d3c1b2c27d13cd0d3e28785290f9a3f9c28d9271281e4f941a6c4eb0e150d1e27b82fb00921a6c2f2833d84d627e217dc04905de0b8c02484f70bca0b82177cbd705d709f458c42e3829e0052170c9fd04db09b453b42c584d609cc5b842c197264fc45094099869e0262146c3730519075618f8866836b0e540ea4187830e06d20d5c271035500f601e852c8577167c2d742b586f64282102c37304090abe1758cec855b0dac303429f8092024a14bc05d224508a610591c083c30e040f042158a361bc2107c36b10a908261aa9350840b03f444d41ff862654aa0f9c5150e5d078e30886fa83b70da41b68bba83a7077437b41c989ee13d465a41918756136a05fc0f509ea4f7204bcc2b246a2caa00ad16f002a025c02480bf028b05141ae90bf06da074a0a2c279162d02fe1388097802a505404b8b9717420124584819d0173133491a85f909a6472a04bc015282a14840248715032206242878377299214a434f87cf102e025c13592f9017e02e4085838300922d1459e925b0d062c6c8418427102205142f3929b29ed025ea0a826b0391011e13c8b04802b078c02386d90a42012485f836d0a1e06441c192f903b602e405f8015012e4ec429487d90e5a4dd4582835b03a5078e138804783c62e5c5d184f70a1e14a43e98735008e2c240c8809d25f202bc06781b500f2118c5ca41e3808e06441c1810b25f252bc29081db0a4249941bb94c90d3e118c2249286812f) (ReplayFast.packedGroup 6 0x48820a0c14f033e000404984f70a1e149c3e78817073614840a086230796092c0ac42e784fa27ea0acc71109823f1a0a0c4f70002024c1cd850f0a4e1f3441191d7033e155c1bd87d10e561cfc3e7881705ce0564191828f02820ffc0f0869f0e0218a486990c926b50b9e27b839b0a1e149c3e68823056e13341358a10833f053c000809309ba13dc28785270f9a208c8eb87cf102e0e6c2908711287613840cf806b095228ca0cfd22d04161a9c3e386290896067c1738e0489c31f3c40b87cd1046283c2548a1089bb000404984f70a1e149c3e6882323ae0e6c26e84e11466108c51544e184160df43e68823018e1f1c314844b035e0e848028887013e040a26ec4f70a1e024c29387cd10460e6ca1d8a1108462822254c4a92499136608a80e889530cd4900448398be4fc453b43c989ee0f241f44475a5d21f3222cc6a70f8e110e18e864b0d990d1e1a38a7885830b040db8a3501fa1aec18984418d5a3cd41ca8f1c883729dc0db8bd6880f475ca1d8a00879306dc1e443f581fa03dc3538a3487370de43fa438b948a2e8c0db8c8c856f50ec4f3428d8d4e40da0dbc3750fe9062e1428cca807f0db41b38c44802b151c4014001807e00040c5831f036e012400a930501de0c3c15b833706b60a3459742b787360adc27a878510464e2a187c27916b10b8e1b587dc8317101c0db4001800200fc00a81b70e9a062a0fac36323be31c20dbc5210002055a0cbc077061e0492000c14f032e000401f8ccb009200fc13e8b58832f0124000803f032e295c13e89f0832f0004290852b036e1f32000c14f00920b8c01f800116b2296c288852b02971f347f39079188a535413b8ae8800300fc00084f5029613a49598c3a82970b8c01f804900024eaca6a814b071627c20a5c2e324da157c3b740018a1e0b8c01f85210a521f34000926d029607d40c9414b80020b8c936850f0a521f3401f94d50296065c1c5c27713b1065e171926d0a1e15ac294414b809200fc29081f513e1000628785290f9a3f9c02482e30c8a00fc00a823b07ea1f3c40b87cd0092005401f85210ec2065c4118fe706fa54249f292b9260e099c10880ef0d3e052c00042e3829e012401f838b16b20b8c52d83630a22103e1d68cb88717143c01f870d002a14ac3e68fe7071613e4a0d90790b16310a1c5c03f0e1a143c29587cd1fce0124322801504760e2c1fac19320f20fd21c5c7cd007e012438680150b160e2a1facc43123a17a4597438b94b2142c20f419794b2496c50c4193a4fa28a2048cc2d190a04c45fa403f812200fc0c9827900920a145b84193881e024427b803f050a49f4035403f812209e4048840f0092064c59b830b007e005429587d10e7e4c1423180ef27de2d420c9c40f09ee024413c86710fa21cfc3e6877506da012400a803f07360cdc1c5930508c65124077819327de0b4c596409181220fd401f814f0092147400a85210e32456c936857f0c42138c1e980c3032d0fd601f84f7002a053c1fa809d0172326493e874d18550fd602484f70e9a0d520f2c51d01860f6c22c4091881e012401f801509ee053c1aa8091185a0c4c29587d10e7e079461683130a561f4439f87d30e6a027428e83850b364fbc2318c6e83230c4c1af828b01ca534a048c4f70092103c01f80150836053c1aa8277032249f455c84410186142404883f50c6e074c32885928883053c27b850f0a521f4439f830303ca13dc28785290fa61cd404e87d10e7e14741c2859b27de118ca3d43f5870a0984941835126f60d0a0c8c4f70a1e14a413b809d0fa21cac3e787b10f5211ac2c2927d1846245443881910d12136423a86cf0d960fd4216441b8092110420d814f1932027405c441b8092106a220c41b029e2d1a20dc4f70a1e14a43e78817029e49f404b440f807e101e3a6801487ff0c9c37f439b8a1e0db41cd4355968e49f459540eb865248b2048c63b295100fe295803f009202448b780eb042f27f413e8a7681d7085c13e8217002a012401f80910a1e1f3441184f70a420fcc15d83270dfe48b48a187110a1203aa10bc015009200fc3e780910a1e205c3e6882309ee0f2c4fc86d90a1249f413b8a31042e278215dc283139d085e19386ff01d7146c19380eb0886113c27884a90fbd03ae0d091c10576455a048c52102ae1f347f3851120f200fc02480eb0122120c09dc27d166d024600a804901d614443e68fe720f2085c048813b04fa0a0c547413b8a121b641be8327020a068415d80af089e04ec12e80ef298d0aee0d0851b04be532c22090708123146c28486d906fa14443e787b10f521f347f384f716e2027413b8b01064e068408280910d6a0aec2f3842d081e13642788cdd095221c43688c1a85774bd499d81dd018a0ceca604217809208ec29087110c46168c0e28fc708de0ffc20283e107a6101c7d28fd51f6a3a3c2b385cf0b220aec03b879d1ee61fb40d085bf1606525c54741c5838a13342f88cf2836f0e9423740eb8f9a208c983869f24aa18a47f392b9015e4f94077852101d60d32082c1a124ce0be407786c90ab903ae2339152807f14ac2908157002a00fc3e8872b0e7e1f3c40b87b10f521f34411804909ee0414284870d204e456c91685e70c1606dc10b89fd013a09dc21680eb13c9085e386915b0cf21424813860b0bce48b402484f707e6)) (q (ReplayFast.packedGroup 6 0x15401e916f004a03445ed8b1b04ee530c55440d18a1219c43e8872b0d4e0c74365867900f74bd432f86f6804b19c43e6882301a219c43e8872b0e7e1f3c3d487630f9a208c27b86a728761f1c900831d033a2c2446c8341066a1b2c36682770cf21a1c33f858f25ea179c113842d054e10449f981270e3e009201ec6710f9a208c8eb87cf102e13dc1cd927b0a42145438a8097007a01ec07d8103963613345f940fb874e530c56740c78416027c36d860d07420bcca1040bda03a03b204fc20b07064014443809f02060d5c12d80bd1015015610c8001001609ec29086710f9a1f3c4118817018e1c6408b829d027614242cb926d02fa1a3ca08886d0982138c7d081571e9a16341f081750ea60f543cc8fb1079a03ec02a8f2d02863ba209dc5210e3209ec8eb84f70276050461486a7185615bca6441419fea13046f4413ba4f650ec9008b9917420cd41d64117801614840638719000209ec33887cd10461f44395813b0b2e49b433c861702ae045c0a0820b0db20e0c36d91848277031c000800b04f619c43e6882323ae49ec03d87c7240218a419a813b185252f4615413b8016148438c800124f600f4a888acd297a2b3a03dd43b00f62dda063c6710fa21cac3e688230002002c13d84f70a4245bc063829102f604ec36c859710d219e4353943b0d960c8454a417b8d4e09d4a64413b8ce21f34411916f052209eca1d8ba108462e62063c001001609ec33887d10e56148406385970cf204ec0a0c6a704d21b2a09dc6790c2200048b7827b070604ec105879f0db626d40bd8878827719c43e8872b0f9a208c08bc6a728761b2c18e8b76818f002c33887cd104645bca00800104f6031c068d43b16ed031e000827b00f750ec1d38ba0807b06fc19080770666093a005c00b029e031c01e84f70002024c28685250fa21cfc03d8117032e0ca40a086bb0906044c09d8a3501fa1ab4068413b89ee4fc409d41418652085c1bd84f70a1a14943e687bb1fce4cd407b819f04fa2d7c0a08b18833f03dc1bd850d083633740a0c4f30209031e0a7803d09ee0004049850d0a4a1f4439f807b022e031c38687610226110c07582c0818f13dc28685250fa21cfc08b87cf102e1f347f383e907924fc48ae85a3015e531458184cd151d00f6000809300f6031c0a0814f09ee067c01e8483056e07120cfcb2904fa306a01ec4f70a1a14941bf81970fa21cfc18e819f007a071613e89fc807b0c9c27b850d0a4a1f4439f87cd1fce4cd407b94dd024a038413e8071032a2c6401e926a833f0c9c53b841b01ee53740d0812501c201c40ca803d03f5065e580827d151d0506000809300f6031c29086450e1a456c93686790bce053c0a094d50226130479680fd01ee28d20a0c4f70a1a14943e8873f022e1cac3e787a9151e2adc4f2809d063a03dca6e842b0d961b3c9f780e50d56426208bc27700ee27f419080f70249031e27b850d0a4a1f4439f87cf102e14840a0852d033e0c7408b8327018e1c4431181c51f21031e27b850d0a4a1f3c40b87d10e7e05040cf814f018d045e28684f70576168a063c4f70a1a14943e78817093a1f347f383e907920d1c8ae81a1243501ee000809309ee0874063807b032e092c0a784430652045c074424b832e148438880e9029e110a0cbc001012614841cc824b0e22065c1918117822e1362125c39901d2065e0a783f280f7031c0008093043a13dc28685270fa21cfc0cb807b0002024c1cc814f0506106a063c001012613dc12580c70d76053c08982b7144628d418e80fd08810ade28685270fa21cfc3e68fe701ee4fc48ae82b717c9031e36c814f0126087427b850d0a4e0dfc3e8873f0f9a3f9c063838f14ee09cc509800908a21cc4186438fa66a03dc8ae80af04522e0c15bc31d0865031e28685270f9a3f9c4f280c707e5092e000821d09ee143429387cf102e092c1c782b686ff1f4439f807705060c84092814f01ee29da10ec4f727c20dfc1e5821d029e13dc089844306520614160444393ca4fc4561421d8a1a149c3e7881706460e64147814f07e605dc8fc82bf0cf2038409787291ffe087466f43f3954a06dc4f243cb86fe143429387d10e7e01dc0cb8321024a053c07b8a35073209bc509419781fa065a1bfd3e104960aec63083a717c90aee28685270f9e205c9f882b7829e0dfa125c50d0a4e1f3c40b87d10e7e05040cf87cd1fce053c1bf933522ba02bc1148bd9074e2e0a0cfcab7074e2c0a063c0c722b9050603b8321029e049407b837e818f02bc004407b8506317a005c14f033e05040638001012619c43e6882323ae13dc1cd800b07e609f4518400b8002024c27b839b0ce21f34411943b0496143c1bd87c70c5201ec1ff81a10032097412f82112182002c0ca407b80f609f415d424b856e09f450740c7833e00040a080930ce21f3441191d70fa21cac36c84f70736031c518840705060df410587c713aa05c431483af08a240c42258695076e06942f7829910da4bd43578698818f1b64049837b0496082c0048171018e0a543e386290896019c0d787c10925092e1cd943b141e092c35387c7064e535422189ff022a045e09781168497283c1418842833f000404986710f9a1f44395814109ee0e6c9f0870d029e456c33c80931046067c916830329f1067e15b840704ee535473141598d62) (q (ReplayFast.packedGroup 6 0x2c2878159099613d407f803d145103fe07f8c3a82b30e6ca1e84751451052e2878a53187a41e47f387cd10f5050600881750016050409d850f00160e6ca1e87cd10461e545038a510f9a1eec41186a705063fe44ec80ef07fd050652b81c90735004e9d5800b00220004290801b287a1f343e78823102e475c0098717028201ac621814b18410506005943d0fb21cb43e6882302b21e540a08c791772505c14094fd0d3e2b9c0f08c028283002ca1e87cd10461f3c40b81590f2a0004290808f02962cec5cb8141001617fa0accc7727463322009c14f0016000400984f9283607ac65f4013801600440ba839b287a295c52c87cf102e004c51c814b86da05ac324906e80270e6c005943d0f9a208c3ca8a0714b21f3c40b808f13e2082c8eb8a290702143c000839914320d8499385e7110e00241ab8295050644c41ff89d88023004c250801080270004008814b0126053ca5793870025052e008800110a604ee9c484e8807f4e2451c403da3ae03f40ac40118002002c0088cc1287a1f343ec8fe70eea1cb409d8c7b088a296c01f8c05007a311413f827904e22ba45ac864f177500fe9ba81db02fa00fa09dc13b0e1a004400593e116b20004660943d0a1a053c0a58a5a802304ec008800d02e90046287800b00020044049943d0f9a208c3dd8171029e1a9ca1d8c711ff24f145cb4171a87a1f34411839b1472064c3868323287648b45034011801600040b88093287a1f3c3d8800b0002024c0a78be9002231c20b8c50901260e6ca1e8a3914321f44386872b0dee19e425c413b8016000409d817119823334a1e87cf102e05ea0bec0a5061d05ee9788cb882e304ec005800102e105de1388279161905d6000809282e300349d18cbe8277002c09d8c7b199a053c000800b1982143452d87f5066a103a09dc13b00160004049943d07361f343e78823102e05c40a78c7903ea50ec59d8291172d05c652c9201066a107a09dc0010016024c1cd813b17d2053c50c413b80160004049839b02760e9c0a78c7882770e9c52c410381fa03dc51240fba65a04c2063c68d02d102961c180c6812f0c9475f40558466533c37d403d86ce21649f14005800a000c052816480231a240b4400b8002002c1c4803d04f614ac3e687d90eea1cb4008805501f60c2c04b40fb84f22cdc1b3885928a1025e13c8b36812308440734055801600f4000838904f613dc0f980110122015413f828504f22a3ca618b70812309e44fe40558022002c01e911c8023002c000838904f614ac3ec872d04fe143401e80910022025c04f829100aa082c1c2935905220a145808cf308a205dc36c82332742185c05b81de813f0e248b74097841614ac3ec872d0f9e1db43e6877509ee07cc24c8285012e0e1404f8171051203ec5f28367043503ee2848359060a01ac3cf94cf03c5027e04f8be50dc2307204fc305280201aa04bc2ad26ea288a008c38904f614ac3e6877509ee0044185827117250046771850d002209c419b821b172502460058001071209ec295827f0f9e205c27b81f3007a025c27b80fb29fe0a14580809f0122179c0b58b0281f72794a8882850c7a29da04bc00b00020e2413d852b04fe1f3c3d884f7007a03ec1388aa5012e2f1207dc00b007a14ac3ec872d0f9e1db41388b8326ea0cfc0ea8bc481a31dd410d4097851e0c940bb82bf236247e2048c611013d01561ae94bd039500f6005838909ee0004006827a804b544455a400d8d4e505a005c001001609ec006803d192e009402a807309ee49ec29285210db2325c3e8872b04f6165c141867915a207fc0ab8869185901ce13e8b4680ab002c0068bf509ee000413d927b0a4a1f3c01e80250f62148438c805522b500f627b8001001609ec93d800d0a4a1f44395873f0f9a1eec3ba8645007a2d1c13b8ad10122025c11d80d1185a03f4356831303fe4fbc09282d90d9a1594039909681a30a3c19281e121961a7c0778ff91909025e005800d007a0622048c00b001a00f45a384f7000249ec292827715a21f4439f818922de18f4061930524de03bc048403d807a1b6427b8001001609ec93d800d0a4a1f443958611012e4bd433c81ff185a3fd41c5886903062b4204bc61109ee49ec29287cf0f622fd497a80558cf205a4642403d8002002c006827b004b32642118c84801b0004005852100aa00340128097007902e613e8b2a812f09ec38c84c10a8a15542a686b7055100f601e8025801a0154000800b04f649ec2908719004a456c8d9926c804b19c42a081030f9a1f4464a88230e561162006c0550002002c93d827b09ee19c43e6882323ae009404b86d922de02e41c280d10d4e0d5438082770c522ae49b280c3260a4a0c006816481a319c43e687bb2652084407d8277022e03445634117851e0c949bd8563219503ee59e80d18d4e4f147fc40b980160154012916f0ce21f4c39a87cf0f621f343dd8823000209ec93d84f702f60e0c14780b9013a09dc28f826b17322a543538ff908e60c949bd80ef0b360f9c96b86790aa102e6a1d8b08812f009401ec4f70002002c13d839b00aa49ec28a86710f9a208c8eb87cf102e025c14785210e2a1304a1d8de9007a4ca410880b9013a133413b8eb7159e02b4192937a81732d142118b3c807b06745d080b916110096000800b04f619c43e6882323ae) (ReplayFast.packedGroup 6 0xbc430a815d072a521a0b2c5210e22050414e804706fa1a4434781f3051e0c8c99e88bf0ab60594086817883e70e5429087110d1e1a4414e804706fa49d40f98167085e476412f81b102c507ce29087110d220a74023837d24ea1bbca4e8351117e51b20ecc1d915a9077e10591f50c060e8a0eccabb001a2b72066c20b0199075613c8a8c823f047c0fa41cb8a4213047e841c982b2164a0b3d43306a2084445f858880030004002411780c2462ca19912727e9000622f800081ff49d42f74001853a011c061829d008e03fc0009325022d000600281670002123429084c1053a011c98281471bd2141c20a84f101b6503442741c7864a532a07fc0ff053a011c98281670002123429084c1000a49d48b5884e831f063c324864b1f75063e7e1864d1f79061e0b28647117d059e290814f0e31050636c87108003053c000413f8a0a1b6420a904f291213c4320863f08f604462da8615018903fe14e80c3008d02de0b384b280030a74023827b00020e142139275016e4cf41a1407f90ba38fa023c07f030e00b40a28046811f298404789f2808f011c1ba813e81d328c40068a76808f00140749397008e50f43e687cf10461ec4088850d287629941d680ff06c603849b489fc82230a3453c40e9891a1484260850d038e0c8c08886df09f21c44a1e8f8b0f9a1f3c1908823102e50ec0a089e501d227f2088c005022213d40c781c90c36400c9b480ab0579072643f87cd104650ec17041c7838e29940068a2a838f143443f84730f9a208c3dd840703be28d20d5c9f303e627aa0a0c08f06c60502005c421001501fe049807f005a067e288888480ff061c016814500fe117c000407f80fe01240cf89f913f61e044fe419f808e04440c783630572075453b418f94ea1a6c53c4141875a298203fc11109ea012403f89f90d3627f2088ca6103b2299203fc6d90002141c290826d06ee1a6ca64906f0d3e1aa43148a3108b60ad4088854b098e418410a404789f213d4531402d800a117c016804716f600b40a289ff27122e0a023c02d16fe05144ff848d008e2e043df829f1609011e016814513fe011c002850517064acc5ba86d916fe012429584150a361f340b0828324e22a4422d849b07b6413c0b7832700fe22e4a0c4047805a05144ff8b7717064e245bd802d0092011a04ac45b097d00b60a28187036600140168095053e4da4286819701c2149c3e687cf0fa2208c3dd87b1102e1cfc0a0937d032e03dc3fa94dd066a063c36292931789063e7fd86e91785050650880ff141102560a08511033e4acc0c7837b051e0c8c04a876e833f2c645eb949717b1065e27c81c8831f2e4458387bf171d05065088a0f0572279a016c14126d202ac0cf802c828314ac0cb86d90f9a3f9c188818f09ea2f145c4832302820ad20c7c7cd032e0bbc9c4837901263f9c18885050db2510494e80ef031e02bc1bd828f056a044436881cb0d661294a4490c70bc608020c7d29d015e510407792750a0a1b645c9906f299218a434f84150a360a1c13193cb0692077400f8605031d065e507828313a2065c0cfc329015613620cbc365141d061e8b78145829e06cc0d58145038e09ec28682090a561f3c3d88521032e067c0c3420980162e5a0cbcba109f22e641d680ff032e4d1a102c675053507fe0a78bf4823f211c08f811d1de907d67208e6b023638da0f9c47303bf03f4356849483b71a9c40e41d58a1e0eb20d5c145035507069c3943a8357053c0d581c10009074e189934c8357053c0e981b303aa01240d541d5803653cc14641d3829e001464c81d308be325a0e9c4f90a560ae43e78b470f624da414f80e101fe32120e5c4ef082d06763d3877f08f2104c8be4145833a09c40a2829f0a1a072c5ec835d075a2f120e5c36d0d4e4e8ca6481c989ea2f0a0e0c45f10de061a0dbc6d9090906760ce8389030e06ce22f8004833f142430d82da833b21bc002419781c24da20c9c12901ea54dc09c8245047e490a0c5d3a9012906269228f110cc5060e66b8f9482fb0de4353883081f7081407e80fa82f7131c25a417588ce45220b8c7a924c206520b5c31f0cf90586284923b02c101563b6871d040e01520afc6a723ba50ea0aec3510526077a0acc6ef290d052e1ec85d282830d441ce413b82ba057c3bd40ff88e60a92068c7471b6500fe25984b708f64034a51403d8c2e15e437d401584160e04376401385160d9c18280d10f09004627c816a800b0014005801318f600440c5401380160014009814f09420fe2009c00100160014008801308a633042868ccb01ee00542508cb9287a06dc23987cd17761eec24a869f03c20a0c5744015980a128466080f70db20dec286943d036e51e43e687d1177602bc7f3873f00120c64574832703424704082825f042645348b480148027000400580051982004466684f9287a1f3c40b81c116b2114c27c943d0f9e205c3e68fe701ee4bdc0db9479066a2eec05786eb0bce221c0044005802203fc002800b000209ec0068c41050a3082006c50f06e61ac401e84cb299100160a080130016004407f85090db2148438c926d22b619e40068383007e4ca42f0854503a600141168209226a065410681b31d7d00fe01f82850ebe300201fcbe90d4e0c74406400d807e04ec006414181fe000413d40ff829e002c00081410296))))) (q (q (q (ReplayFast.packedGroup 6 0x140168527010e1f3c2f3881726561ba43458681019a053c047850f0a4e1f344118fe70daa002c094837925724f9492a9307027602c407885950bae0672066c0b9020a01c4016800506c2021c2f3932b09f2143c29387cf102e1f347f388c50096053c04740718172053c091802d017204142878001019a01240ae8a7514c2058427a80e5247a1f4439f848913c201c43e8873f0f9a208c19383ff034203bca2a81fa82bb0334024812305ce1b640028507082a146c27884710a561f3c3d8804904fa21c44f940cd82460334049816914c103360918093005a001429587cd1046033413e816913e5033643180e90199048e08281eb012604063b780c78a36001420a85071fce0e941a692b9004e0f7424b80af03c102e60d981050a1e02e427c85270f9e1ec41b080870bce012c36f8001000a00b46409497167a0a7c10580ab26d208dc2ac80c70082008c1c080bc817306cc08081050a1e00b405c8093024630aca798c83039214a40cf8a4282470004002802d22de048628e83850db2141c20a845b260a06149e584f1008604241a4914b014211ec9dd857f0ab502e60808105000a00b42ac8c2b00d6218c05c4101805a45bc091916f0002148424681010e2e06aa080c48d005a0014290809581864c1499e81070202158c0508033012a382a082c1050242053c02587b514c90486082804b190904160d98197020a0484630834f0922337a090c02d000a218c0908093029e057451a89fd0a561f3c3b6819114c9057629580050db2141c3e687cf1fce1ec418884150a36073c62641218a561f347f3815d062204820aec169189904160828cf3000a00b4074827d16e504160a78001005a00144318161036229dc288852b0f9a3f9c0828b0102ba33720d8c14f005a001443181c50a220004016800510c6058429587cd1fce041429587d10e7e001418e828315e203949f9845b15b9048629587cf0f6204840a78a648243000427a80e5029e04820cbc1971931067e3e8873f278a04c20cbcc97000a00b4431807281d30e0410586db26d202ac11885830046010480e80e8828b082c05441238e9a024a082d39706fa0c9c0d081fb03fa041419d8409202103fe1d7863d04160e0436d9013035e14cc1d08232808f0c749f9402d828a06cc07f802d14c2048c53a8047059d048e09180ff005a283c437833c824703fc0d8802d81fe065c14f819f0a1e07040168a0913ce13d491e827902ba1f3c3e88a0310861db439f872b01ca0d7c3448191063a0aac50081230d960a241bd83272385070634d84f504d627ca0cfc197053e03fc1628a12832f000407f8197038200b40b48a08832f29940b48a2281ff00040ec819f000a077407f801b0a220de40cb85070a521f348378629253a02bc20a851b074a0d341318027092e07869e580a1026a44a470540ff800a07740ec819f03c213d45de852b082a1b6428287cd1fce208c1a692b924aa129407f41e186f2144429494c9253a41bc3e6869f01ff18a47f393e501de02bc04985050db2105428d845b050e098c27893cb00860d2405080ff277507760f581d9833e2f5c5e281d9053e0baa0ecc1690059073e278847110e1072e2d382fc839330ac2488c82838f1a9c3568c2c818f30ac0638c228363002c52b41ab8c4e13041e1418f863a057a0b4c50d247a13d4344914502d1044627e8110830f0c7421d41858c820792063c4fd018d059e0168b7c808f0a74023416581ba08120aec4f50db9056628d8580828316f418d91cc827f0c6c9e641219446549c5324117850a2c92088c68d2446424424540eb8d1203aa07fc57f026503ae184952a81d310bc1db8260819b28cc53c91d714d501be386922c80030004290815700de0a740238005030a0e540c280eb019901be002845f00de001205dc44704bd01c653b927d146101be000852102ae01bc3b085210e2204fc049814100de0c8c14780010c6a130414e804706fa49d415a821100e206840f080970d3e03bc05d80af284a09543d986ef2166063c07482dd02ca51e2074ca611ff2408491e40bb853a011c0d0837d012e078429082b504220c8c260825f22d21ecc371805f149d01c693a850502b248c445f869128d901be09f85210982000408986bb00de3cb40e583f5012501be290800124ea0e543888141053a011c1be80bb01fe0004290813f0226024c05d83950e220a74023837d00de02bc31a852b0f9a3f9c3dd915d01d209f40d5406fa4ea000414e8047267a097c12d86290c8218fc1a881dd0f660b0c070806f00e214ac3e687d110461cfc09080f701fa1f1c51a406f80de0f5c44c40bb8a421c44282813f0002044c260829d008e0df41ca92750176059c088912b022e06c40538f8108b60764021844c817702ec06081868223097c12d86410c7e0d440e440ff83460694088933d01fe1ecc10981dc827f0a74023813f0a0e49d441b815c82230df48308259034a4d64425811082cb13d466e415d8a36105433d413f853a011c09f80eb0a42116c0e7413f8a421c4414e804702ba05940e3851b027d059614e80470a4200040ae933d24ea0ca40b287b30aa2068c12f81f31e1e018c03e84c703eb146c01f41f388b622620b2c5210e220a7402386910d1e05948ec825f034a058a0b2c5210e221a4414e80470d1e10ba0aec5210e220a74023837d02ca) (ReplayFast.packedGroup 6 0x2d40de91ef08321d243a586a50d4218b43d8873f0e56136c02381870ace0fba016c26304fa085c01686df056e030c0f342a780b21eac1538559058103ee07d81e780b20a9a0c0c6850d12336a0a0c31d0642083208cc68502821ba2085c0e50911033613a802d04f209fc11b80cd03e504262ac80b980b209ea024c04918c902de2cc911e813f3e2c2688f00812b02540e08377032d02561b6836902b901ee08c8685033901660a7831108c60164284814f062201ec04f84c7068e0164200814f049e00443779279012a3de47c180b9299a3e2405b8109021601e43db8e608217048c35482c2816f053c127851d260a02dc0b7902d1cc23d6c03c82c28173142436c8347029e093c97c810b0c123c640198e610cd201e40978121084a3aa204ac011098e016428486d9029e0c4419683330e9a4be408586090fce025204fc4c700b214240a78311049e004428e915b1f1649b493c8fb3065a182c1c3810b013d01660a78311049e004438a831b0c4e02e419683330592042c7998059098e0d0a02cc1bf0c8a12341f083d30b923ee47eb8059202a16440c08f7703ce3d5a1a3c14f08be0c421a1c715063648a2168c2d102cd0d062e384c685a309c412a40eb81d60c1413b820881d709ac07540b98e2a02e2124c4491f0908f619283be83670c7c12440779eca3dac2478f1280eb06cc03a815518ed01d60d98cb5063e0d046208ccb06da4004664815114ae145c03a823d020101d61b6831f01ca0d64a7e868923b60b4443583b10f121a9403b80750e563a74367423d8366054452b8271176e1b6416e8ff5047a2b921a0cccb03664acc815433f8d4e0cf61b6882c855b11f407641db84c204ec1568559047d071e0ed81c719190cd60a78200865300440b3407f80fe3c62191c0f701fa28c210ac221040906de3c982430565057e135813a826309cc135821481d709bc10240c382ae004413a825501d60b0409881b7018504c60528005049e02fc0af81c081d703f40988745101e03aa061c26304ea055c28487ab018609cc0e041b78022095415b80e5091a147c1918275036e09b427d9527056e0c8c13a801104aa03943d787b910461d1424481fd08a21f9c0e08263280e065a191c0110d820952127c31f063a004412a4181a1de0602080c101143e0544127400180021f5a18dc00119ad0c66000861e86230004381430f80024c7a186c00122090c2e000936c86130004627430580022c4a179c00114190bbe0008bd085d7000447442e7800226ca170c00119890b6e000898285b300045c642cf80022f7a162c001187d0b0e0008c328583000461342bf8002316215ec00118b50aee0008a5e8573000462442b7800231fa15ac001177d0ace0008cd8855b00045b042a98002328a153c001190d0a960008ce0853f0004672429b8002215a149c00114910a460008a54851b0004517428980022872143c001147d0a060008a6e84eb0004648426d800231d2134c00118d1098e0008c8e84c30004591425b80022ffa12cc001180d09560008bee849f0004609424b80023052122c001182d08fe0008b32846f00045b54233800227da10ec00116a9085e0008b40842b00045b4421380022d72106c001156108260008a9e840b000454542018002277a0ffc001157d07f60008aca83e7000457e41eb80022bfa0f2c00115d507860008ae283bb000457d41d980022b5a0e7c001176907260008bc6838b00045e741c180022e720d9c001198506c60008cd48357000462b419f800229c20cec001194d065e0008c92830b00045394183800233ba0b4c00119e105760008bd2827700045b6413380023292091c001195104860008c9a823300045fb411780022ea2082c001169504060008c13022e306c1388b7f020a040208bc15517e1041613f82791566544c5924101a5662f82079c60d2a6503a6114844f2a21033631e9510818f00049af40bf80022fbc3448c7e817300043138182813f139c099409580024d8a047c0010ef10236000936a810f00049c1404b86c21a1427f83b31b6500960008024809309e45a4402d8e36002a012d1f301e50046000808c801b0004159400b800203ca002c001240a324a000c00508be012c005800104f200340248116801b021c287804b06da14ac3e688230e0e18a413c827f0f9e205c00580010126003408b800b00020014016820b10c602ac01291e9002100960128be2810f012c0058001050a306a025c04b029e0004005804b03fe143c2908bf1010e1c5c5f99497163601240d540878002012c016800501720004005802d000a012c0ff85210126003404a8bda809706cc025800b000200b4043808f005a0004005804b010e143c0028a1f292e27a414f800d01d22852047c4f90736024c28784f90a52031c3e64087800a288c60d8c090f7e02fc59480e917c9012e025800b0002021c51081eb0202303a043c005009600b4431808f001600040808086811f00b40028863012614ac000800b0f9a3f9c462808793d209f450f404b80160004002802d18363074431827d1651002e002845f0096002c9ca94fc8097002c043808f050a012c6794087813e002c04380cd005a001400080b8819b0a1453b40b98e9a048204fc00b012605a4047c28519b9021e0058137013d01c63308118801706cc0388361009613e405c81050a1e)) (q (ReplayFast.packedGroup 6 0x2a604a80c3024202a4135810481530124134814f05260c649f0819d09fe03440914095812a191423740958a7601240aa8c63012a179c2f6926d18d90256024815502a228dc63780c7009205540a88a37012a31bc1bc80b30c8a0e0407192b927ca4bdc05780ef04f602a48858641028902a61c0926d22b615fc36c80e9041638e40bc80a881d3066c31040e382a2055402480b301c618a41418ac52a22042a071c74f105601240aa8151146e495463740b3809228dc63793ff172902560aa8645009231b463286830a6e3f1c8758fce809302540248271175d025613c804916a201240598bfb009202546578345194102ce024820b004e039c0588095195e1fa46504095809202cc099404984f204cc04a80490285025604a82710092038a04ac09500922d3c13c852f016201241428b4d0c7a02545a7827f086e2a0a024c049012a03a452680f117f2009c1388bad1fea031a074c095009203c45fc8285195609c413f8bad15b60e140ef404981e2012409f804906ba03a4058852f027a09fc4eb40e9871201240138ff528e501260df80e9027a0122074c13306ba03c40748147016103a6078821904e203a20a3c52f02a2285a09fc27f155503c609e8359012a0a140788cab149a145c13882e3175a03fc05840f1827a0d145238359050a145c13882e3174a02c407f8c9c812b03c4099835b050a04fc04a8133240a050e0a889ee827f03c4099835906b61b6414292b304e202c409f9205163a2c2c16e827f150504fe5a681011fea2eaa078c28506da04f409f8a4b0a2e4acc13880b117560c7c1c6820f067a4ddc3c280ef0d3e18a47f39333015e402c078413f88ca04ca09ec1510267048c18c87770ebe0164154404986da0d7418f838d0f0a400402480b12566291a024ca471fce009c1c492b9016a2e947fa8048825b0c4c35481d32492201c26493208253145c0de81172422099c05881a1023309dc0ec40e996f22aac0748b1c821709f459c40b3a40a02ca07dc279027503c613f8ad881c709e458540c7a56602c60588c1f02aa0b0a058c0c7186e02c41c49087200230ba063c2c304f22cb49028285186902ce1428cac81630d9c1b68c38812b05445254055812a057436f814f05e6000495982d900aa011ca6a4055829e0bcc0ae938903921a141048055102a206c39583a5027e045a04ac1c1068a0ad2023c32905e61c3417783610a2e0de436a812905d64acc9c482d903920dec02a881510363f9c41183a5069a117c39f87a3257204f492a9307022e0f140e780b3016203c42ca86a100f2011c1f684ff0232038c2dc82090e4a0c9c3d685d90315015691182b480430014322800a80270604080400d832e0b0407d82b6800b001400980210216030c00680c70022015404a8279050e04240cb4095846601640ed405584aa09e4130400d82ae0034a00801105a10036a00829d065a14240f18679049e016413d800d0d763b5c3f18f1d01fa0af40c782d8800b004c010810b018602bc096861125ea00440a181570c22093c97a8509015e04cc04a830d0fce00149ba835904e21e143c382d902ba208c14586d50d52489426b8054800b1424002414385a20a24099c79f04160e142a985870851001605782a7000904b6009802102ae016413d86d90a12004406580c9049e003435d832d1d5a39a40198431018e03f478e81472a6a5032063c2c104f208fa046c0c70119004e010810b057e09d40cf80110496004c09640218216030c010870d033e05a415f8011049615640964021821600840a7819e825b016441d40218022030c9f0810b01f200840a7828c81f3053c1194021821604ac061939701f20082095c14f051103e604e814f05210086085814f01864e5c8ad8133094e452c010826b05e500869cb86d906fa0d5c1038211015a00840c2829b06be09dc35480f90ed6064415d40f986e61b54183828b10461dd43bd82ff05aa135c095812d01f21c2439083f68267456c33c926d0bce0d7c183828b01861b640ca80e125c20aac3b587710ee61dd43b2874304ee0cd413582f306fa0d5c0c282070daa0dcc02386a9044e1dec14982ff05aa05b42e480f9212e34b2085c0c302864554085801102f604cc9cb93e124da179c0c382d904d608fa0bdc01127c249b430585e722b601bc1818133272e1a64a66866d06f2145c0c382cf057203940be883d061203bc28d846302f5061e28b907904861d2412d826104b21ea404e93c308c60c62099c18727c20df40378303057a04ec0088245036e0a2c1af84d502661dac0c882b2830f05749f0815e828704dc0a1815683074acc122414381861c34085c16925660afa061c0c30356042c14092b3030504ce1b881290ef6081c373410b829e042c1318359018606ac09982810a5e060a099c2630216030c0d5836726ea1e143ba828b04360164152410b80220402061c08702ae0044080800b030606c409980e50185021e0a78263010e053c05c81870022060c0a7826302020d6418a836d26ea1e1441187890e7e144c9bb92250c521a7c0a181a1021607720a1c38305fa0be40a185b6830f061c188410b821606c20c3c395001504ce008810101ca060c00881010d121c64a35873b0e8a203c25c813f012604cc0a783a50501030e0a7828101864acc0d540c383ba053c14085170022040417391f7038a) (q (ReplayFast.packedGroup 6 0x1fec23681b71ea907067b18edb1f4e06dc3ff8052837b150c2a391010d7a06c20d9cfb702423a4a0d5c5371e9906762cc8053233e3b320bcc5c70b8a009c0c980290afa15ec2bb8f7b1f223d0c0df846d0ea61fdc0bc81f11cd604847bf8f8b088e10fc40c8f930a62192406141799ec206dc7c98447089e05e2009c2c70025064e29d85c506761c420a3c425044a051a0bccf7f1ec23d0c21a8ed882e714dc7b6414d9ece048472e404d8a6e0132056c5371f15006600c908080db39847bc81211ef901361c882e902423ec201dd12922424f3a014c5770b8a07e40368029019600ec74740298b8a00ec056806d009a00a40f781f90afa06fc72e8e5108da1d4c3ac8053088e3a4a056c0cb00db00a422485c500da00ec774406d8b8e1714014814d015a07bc1fd84490afa158401d8537098a3b3c7698ecd093e08840368ef0829b11242bb803b1dd902b60268029089207bc0fc857d0aee06fc70a8e131c4211b43a987f7088e06dc711404d8b8a00a4224803b0af607e473780cb1db500ee1ca853b06761c6a014c0290a7615dc2bc85c50b8e06ac2e2814d00531714005857b05d200a429b8341005100be7a4846d1f6900a62e38029024207bc0fc857d0aee151c0df81791eca3d1423687530eb201347d6844f1dba007436b82c90b3a40347d7402983de07e42be85770a8e06fc0148e471caa39cc0de846c805307bc0fc85c70052064c8d58e56805300bc0fc857d0b8e1d4c01491ab1c9100a60fc85770b8e15840df803125a611b40b98029043239fc14e8e0d098e00ec22e934b0159064e0df85c703f21d642cf86d700b643b43cc81b1091a130c0d98e1c805f07bc0fc857d0aee15e42e381bf038200bc0ce81931cee396c74584a3086a428c3a98e250eb243b42278e90838338b47158e291c62016c01884a3086a1d4c708875921da113c719419d833a07bc0fc857d0aee151c0df8e471caa39cc2b981bd8ea61d643fb81b71cea113c70d801d0dae0b242ce900d1cf106de32485d7048e1664317419d890200bc0f781f90afa15840df819d07721e443cb87590e4e15cc721805b0b3e1b5c8768e13089e39320cec5c70b8a1084237819d03f215f429b8e48833b10842e285c708de07bc0fc857d0aee06fc2b987530eb214dc0bc8e570442016c876819d0367113c74041b180b64aba0d5c2f108dd067670e8e571c921e34738417982f239fa0cdc68508ad064e7a381211c9d051e0a38b3a831f146489582f50a4506367478fb502423e920bcc1211f5505de0c6902682eb05dc42d412580f2049207cd26d02ea055c062c0c302f203140c7827d018603e409d91f7018d063e061818f04fa064611f92b30275060e1678183051105e6062926d026205d63868156818b142406287d502ad03160ab801124da4bd433c80c502ce0bcc0ae9389063a145c1bc92b303920b6443782b5090e49e40728643107a4924077869f02ea3c6c03382fa82eb05d48a940c5a4da4bd499d820b00221b641be80d102f219bc357842f261a03120c7c27d0465062e141827304fa0804179822901f102f610583811fea02f20c3c21d04c2060640b923681f7080413b80f8811b03ec0cb408782a202340c38043030207f41428086830309fc052802c810f02940434043808611840c0418782a20c320c2c12f00fd010e1988185011214dc02180791cc106160c2830d011a4ff4237418588ba0606186808d04164d9c0ab417d846e09ac13b82ef00de067c0b491f703e505ee0f2814323ee0aca0bcc6ef1369041630c8104816702cc0b34131818604c413e83048027004c142824c82ef1ab43538c5e82db05b413f828304ee2d0a0b6c16d04fa0a14540416d83aa2b32083c59f020d05361ca871a828f2d645a9836d063e05340a38b1f043a09fc0bb8a8502a227c495982dd165d053603c84610439051e1ac8864828b3c647be848f1f11050e15d814302aa28ea0a1c14308ca0aea0a1c28514c104fe14f8185266a0572082c13f020a1e2a09fc105159904f612a82450267144c19f412d87c216fa094c3e1076901261f6804882470fac024412187ca012208ec3e3009104661e38048822f16e402440b78b760122029c053016d038e1b7819281a3082c1be835680f301e4024407f81c6034403f40db81b61152085c79b29f9041613f8104820f016c94f4105850609bc5cf40f1809212c4808844c81d30c7c09240e38cd201fa06bc1fb224a0bf2068c11b023a38ba063c27d05060812059c05505dd02861b583b080870c840d940038dbe191400283830086003c001810707cd010e20a860f28ee142400886d9008614749e5907d014252ec34c4043802251dc7d992790dbe1914002912f28ee0e0c28486d92922010c0a684f120fa11fc06b80dd032a4da41ab830104a245ca021c4e5008602840978f368087183c284843d08d2010a058c44d009102a61d58048812b0e4c1ab407b86e604b2024c04902aa01240a782930152012403d80c3029e0a4c09193ff022e47dc04a407b88be01ea054c0b12566048a04ac28303b10126024826908ba01ee03d80a9012a01242328c6a8153055403dc04904d202a408b837d029e0a4c0908319016613fc03d810504160e7c091407b80221b7c03d9063102a3f9c4118129024502ce0248269012a030c0ce80050e1a4f84a6a81190209) (ReplayFast.packedGroup 6 0xad40a480e503521ad490a883c80a31c3c38680c3029e09f409880c7046604ec8fb81908097050418e82450512060c9ff91f702cd011e23e8522807309c41428bd4806f00bc0e585ca805f174c0099010805b00b403c8e7a805b3dfc7d8802d1dfe046c7929081006e3d2415080391f3614dc008825b01520962016c035229e3b7c09780c91d61006e1b892ec800b119400d800501d6006c2328011026e00bc01680b2805f11949f08156805b1194002802d04de07aa016c465000a117c0088db304de1d240f0820d030207ca002c01b08ca117c008846300f204dc016802f000a0c9c02394d5016a198432f870d1172080c82581a70352014478d8e1f1c32047470d83df0ad200bc231846508be01e4008801b005a04dc0028047016a535432f83270cc2080c0d3870d00a23c6c71086591c46175c45c904b1c32387c2b3858f0352012c07982530cca10942fd82db0fe50146232801108be04dc0af8db30e9209ac0c3817c809702d409b8e0707e23c6c0af400588ca004409b818308ca117c008801b005a011c322800506c21b4c028804a805f1194016801b0022118c09b9241005e011c05a805300aa1b4c1b0805100b10156232846300f2117c322800506f65354193865f0e1a0154170816900e208da02cc46508be0164025c2bd00960b1202cc46508be118c1bd94d5064e197c02a815f1b6609ac3a481810439015611a82390fc20d44042908105ed014e23280b50022118c03c845f048a096c6d983f1013a1d2c130873f00560b3c8f794d5064e1a7c330865f20ae08d411c888b22ad0146145830701c5011e09b864502ba059c02394d500aa0012017c02d08ca006c22f801108c6026c23b912127c2017c0308063016600b400d846508c601e409b830b016a033c1f887331fce04fc09c80f5057a0dec19387570d6a4a1a00dc23b08ca00442318079026e00b401780ff00a602240a08059035e006c32e85d101f215e4263831b1d05006e00d802f005a03fc029846301121194008814100f2014403783950c7a118c044846500f20624263817e80df00440448079026e08340bd84c701ca382c0978e2e80a348b470b865f019239941208e45036a085200dc45f005a00bc07f805308c6022423280110282016403c8137015e11241288087011a075c176911b00a201bc71d928701ee006a046c1af06fa08ec23186610cba17441cb80f90af2446c18d8d1680b318f4232801108c601e422f825f015e01640c493bf010f07ac10281e100e302741f8405988920e5432f86451cce133c7298e5f079e3992029c63d08c653540d083270d2a01c2017c4650022118c03c8137005e0224263832f02823982017c4650c8a001436f863d08c601e434a84c70c4e0c6c74191292242020c09a8eb321b2137c0648f291dca0924187402d88ca4552015c0f525a100a67c68f7b023a3dfa00ec0f503fd005e89083d0801b0034061814f050a00b2006c14f0007055c0088003048a096400682cf1dc202e2006c1570022000c127825500b209ec09e808f01fe0b42001c00d002202fc15b80e502ae005c00e80030051007631387151e11005e0ab8017037e003415b8011017e093c07281970c8a04bc01784210006007413a86270e2a0d0c27e8111239e066c75e84c70ace00ac09486a5203204b2017c00d056e055c014c26d09f601640068011017e093c15b80e504f61cf4043400d82ae005c01480e5062a014c1ac800d002209c413c80cd021202940d0808d02c200bc1b6810b2a420ec2084c27102ae0c541ac815d026602e2066c0cd05dd021e093846300f100a6014815680a7055c1a28029805202e2006c645000a003402981570c8a0014006889702120aca029c2bd112a0ae2006c00d02ad00be109868904c100a63af82b2803b0d641b08274802f053c04340138aee004c2e28193001614dc7e34013802e17140c985790afa00a4009800b08ba15dc00586f50be6478429b854904ca3e2a00bc5c5032615e400585371f9d004e0bc85c7004e064c2be857b0aee15e40df80131f4a3f747a980310c621d4c3ac80171dda1124227818d1f6a3f6c0f891951ee5005e0df8017031a3ed40f88f730b3e1b5a00bc1bf088e10fc7ed80531ee620640ce8fc6802717140c98179049e15dc2bc85c70af615f40148017009a00bc0cc85c5032605e412785770af21bcc2e3857b0afa00a400b81bf03e205cc0d5846d086a1d4c7dc8759003a0b2c7929151002500be0cc85c5032605e4127845d0b8e15e42bb857b0afa00a400b81bf028e01d4212802f0ea61d643fb81bd089e06cc0f891911d4e06dc75d41b38b8e064c2e285790aee15ec2be802902f2005c026824e805f00bc23681211d9e3a948c88e50828f064c2be8199037e19240a3875b0eaa11b4767844f1ea9051e0cc85c5032605e4127845d0b8e15e42bb857b0afa00a400b8649037a113c0d98f552322153c0a38eba837b064c2be85c7037e3b7c767812108da389c3a981f10f323b4c02d81c3037a3bc20ccc179049e15ec17440178892111c00b81f1103210fc2238027033219247e5819d8a62093a0ccc43f018614c44274017837e097c00b81c103323cf47bb8f75054608843248b150dfa04020ccc1c503921664029819d0332204c1668ef083933f8477786c5003a3f8c16588131e6107163ad875d0eaa)))) (q (q (ReplayFast.packedGroup 6 0x43b201ac0450086010402380350cce004401f40478022027a022c011008202240fc809f008202240fb80350cce453c8728043008200447d880291e9a3db4774878d086a086410f8fc700ba3ada021c04100160112020c01100f23a1a01bc0111e5900c65b88279192d00be044805503f207c40188043005e497c00e93f8805f0154017800b008e010c01b808903e207e400c9241012601dc7688041170d00de0448055002607c40fc801920220bf2018c0190112015400981f9006e09ec044805503e207dc0fc81bf0226012c7918f211e323c2c7898119006215d402d875b0eaa022c8dd92d31e4e3a8410c805d887211da02dc089037e46e436b823b1071012e025827a80b3437c074405580220152025c0f701fa2894142804a80ab007401f4053820e4402028c5a5000501360828ff502d900fe7d8803f1f41012e1918c5101ea29a2023cfaf008e3a14044840303e207dc0df8f9f1ed63d2c02d859f00961d4c3ac86d721da3b9c2278fc8809702240df91bf25a63ad410c8476808f3ebc09090691f3d010e2d0800280833d6c16582cd1e5500fe08e8fc0800302b4000403b809a0002019c391000100a6174800080471c8c0004021a79e000200fc1510001007629d8000801f140c000400d8a020002005c45d000100261398a02800f0004281815104160014005800d000e003c2568009279e1f0400e8381052a0d5c27682df100a00046d285391b690076000832b02260072004c00d041604bc11880410011003e1588001001601840348005001a06b419593cf00660612003c001001a002c0028503000e4f3c45d81d1001e06b4034832b003b14dc0c2400f80021f042b4847d0a6e063a003c00704162022003c00d0016001c007847d01aa034c00e81bb017a008c0519050803b000428c85b10b6612ea006c00d002b1194000400d8002002c0d181a108a20014105815108d60cb400e800d09d613b41ab8257013211f400a400d80020544002800b03420cb40d281a308a2003435d81e9003e4b7425e83c1000614d4014401f8002002c0d08151000a11440d1800d286e1aec28c81e9003e12cc81c810f26d21ff4230803b01e1007e00581a10d7600141968451095e199c023400d80020cb4235800d022640e428c80110962199c29d8892801b0034000401d8002002c0d08005065a11ac0d281a3041605441a5835302ca0abc00e901d075e007a00ec00102a24f3c3e082990d72003600a85190a6e12d2005c01d00160014196801100420034101803f0b92010ca9288928087002c002832d0042114400890c5008d00fe0058005065a0084101846b0022003410580431f16226412e8fed0cb600fa023c0010a765062021c00102a2002c0088021000a0cb403f81fb26d2412c281802308d6224c44c825f28de036c036403f825e401201ec539000100ce29c811e80430044010402988d600a2010c00100661144010805f08c2020a010c021006611443d082ad00024f3c010800b006611440b2847d01460edc03181f4804300cc01084510ccd00860058005065a0004002800b02a20082019c00108c20222010c46b00850036006800b00220084019805f010600962308000804300040a8802500421464019803d02de453c01f403d806601f4000822307a6011a010c00100660224a018081097a018c0108522804b0004002832d08d648140a8801584f61aec08980151e3a040c1428322802b071c1428174801b0044000801500160014196846b10c605442818043001a009401e845103f6012c0008519218a4f3c11792f5299a037a025c001008e03b403f404384f6044c35d8144804b00049028519001a482c25880218a7615c2006c40100190076002800b0085005622480ba802314dc000400d881a02c2005c381041654e412e4009841647fc802400582aa0002001c5d30026172a000c003001a0024005801108be00140958291002a48dc40d873f0022000c095800d063a000409380e502850016002800a8007000c0054015801a067a005c00b0e320024388400182aa01e40048463000100260a786df001200540aa800b0042535400280fa802b002428481550049002628486d9029e1c3c0088009003a08ec1be80f90dde014430b80d10416030402592e30f82005414c80dd01b20524217825d034a50dc2d3829702b206d404981eb27120802025c011032a0354404401d8e1e1c34061814f00961bbc00e404b8a121bec0a7870f00221c34061804b001241fc029805500ba019c02c8065072a185c387870d00de07ec2e98405029501be008822f045620240ca4059872a51d4444805880bb41fca3a822280b347f40da805c80ab012c029814f0e1e004438680c3072a185c004907f0a121b648988055026a430c971822d00ce02540fd8059039a017610081eb27fe082202cc1fb014e035c0dc40558022209a029c14f0e1e0044004907f28ea0174111404b8e1a1c3c0984009829e1c3c38680c30012007613980c480131bbc02886170e1e1c3406180110db2053c1418273003a014c025800880a7053c095818b051a050c34480e500f500760ae81eb075e42ec06884ab003e0a6421740098e1e0024029837d075e42ec255820b0c5210bc950950f003a007e22881a3003d014e95982d880130de428b870f00221b64004816704124e24193809302a6) (q (ReplayFast.packedGroup 4 0x9c4026804b064a017c01c8115000100c601f80e100420184072806e8043016413d8021006202ac11e80550ad202241de83dd007500c601f801704f200c402e403f802e0c7c02c827b007e4acc01282710e761e14035802700f2049c13c94fd01c20184026804b047a017a00bc05904f601d4959802500da01e400e800f006a043400b803280b34e2403a9389063e4e440b5831700b20cdc07080610196483c035807100631b64026823d0061016607b8059088900c6018828500e50106142805a802b00540204031802a00c2026c015009900be00a802e80a300540284003802a000a006c015001900e600a803880fb005420e4077802a4c2a03ac015192d01c600a8cf280df005466e406b802a01aa036c015185101a600a8c8080cf005453a4065802a29da031c0151481018600a810080bf005458a405d802a2dba02dc01500e9015e00a87128047008c014403f9fce4f940778025007d001e7fa8006805302a4014400d801a05da01dc01d0075012e1c0804a80ab003c45d404f802a174a025c1a1012e0c94147809126f60b92023c01d0065011602f8016808700747e0404199ba0a14642403f803a00d201bc04f036100d60228043008200dc04481bf006a537c0f68011007e111c03191211f823adc7a68fd90ea61d647e58f6d00ae) (ReplayFast.packedGroup 3 0x1e41dd800f000601e4029803701ea0dc401580b50bbd003e028800b002e00b47d8840b1cf5000e00b80030b4e003c7b14017801601da007c0030b4e01440078035008a0532008c0b70022010a000c00500021b7c00b831f109a1e2439f8025024a03bc02b8034802f0014034800b00b60056012802280030094002803f002e0c7c1b5805900f2000403580f500561cec3a0873f0e863f9c3ba87a50f12006c83c945104f209fc05a84d306720cdc16982d702b600dc2ce86d70d46048c024875b0eba0ea408b87f1103e1fec29f85db0a7a00a400a400180f2009c00b831f00b209ec01880a106b20d6c0308021025e))) (q (ReplayFast.packedGroup 2 0x49b42bf86d901ce001c00681628013000403e80010012018a007c003001e0a14030400f8002000c00f8143001e0db41428064801f0ff401280788007000400f81430016005451c4001804a000409b8079002201440058003091a003c0238403007a00ba007c035003200ca001c0010022002c02781bf0026) (q (ReplayFast.packedGroup 1 0x3c005926d22b6179c33c8009000e00340208001002a050a006c0011472291427d8a2506261aa41b9807b03a64924070880709a605c2003d15b0d1e) (ReplayFast.packedGroup 0 0x140008007003e050c001828500ce21141b68064800f007c00e80010286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34257 : (runProg 6 (evenMask 217) (s34257,get4 s34257 0) p34257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h80 h94 h103 h104 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34257 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1039,Z5223,Z1039,Z1039⟩,⟨Z1859,Z5621,Z1859,Z1859⟩,⟨Z2762,Z6704,Z2762,Z2762⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4270,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1219 24),Z5316,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2156,(R Z5734 u106 106),Z2156,Z2156⟩,⟨Z2953,(R Z6865 u44 44),Z2953,Z2953⟩⟩,⟨⟨Z550,Z4428,Z550,Z550⟩,⟨Z1412,(R Z5414 u127 127),Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z5980,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R (R Z7277 u44 44) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z925,Z4600,Z925,Z925⟩,⟨(R u93 Z1590 93),Z5519,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6380,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3596,(R Z7712 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u24 Z1108 24),Z5245,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨Z2783,Z6743,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z282 78),Z4320,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1321,Z5336,Z1321,Z1321⟩,⟨Z2224,(R (R Z5773 u106 106) u127 127),Z2224,Z2224⟩,⟨(R u60 Z3000 60),(R Z6925 u44 44),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4488 u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5437,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2435,Z6045,Z2435,Z2435⟩,⟨Z3319,(R Z7355 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z967,(R Z4666 u106 106),Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z6496,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3652,(R (R Z7753 u44 44) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4207,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1152 24),Z5264,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5676,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2832 103),(R Z6778 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4352,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1355 u94 94),Z5359,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5806 u127 127),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3051 u127 127),Z7042,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z750,Z4518,Z750,Z750⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R Z6144 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3436,Z7520,Z3436,Z3436⟩⟩,⟨⟨(R u24 Z990 24),Z4716,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1762 u106 106),(R Z5568 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z6544 u44 44),Z2661,Z2661⟩,⟨Z3724,(R (R Z7822 u44 44) u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4239,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),(R Z5294 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5707 u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2883 104),(R Z6832 u44 44),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z459,Z4385,Z459,Z459⟩,⟨Z1389,Z5384,Z1389,Z1389⟩,⟨(R u109 Z2315 109),Z5853,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3175,(R Z7152 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4548,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5494,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6228,Z2522,Z2522⟩,⟨Z3506,(R Z7587 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u24 Z1007 24),Z5204,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1818,Z5594,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R Z6636 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3771,(R Z7850 u64 64),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z5228 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1863 104),(R (R Z5637 u106 106) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2770,Z6720,Z2770,Z2770⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4278,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1254,Z5321,Z1254,Z1254⟩,⟨(R Z2160 u44 44),Z5739,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2962 60),(R Z6873 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z556,Z4451,Z556,Z556⟩,⟨(R u60 Z1417 60),Z5420,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5993,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3237,(R Z7291 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z930,Z4604,Z930,Z930⟩,⟨Z1606,(R Z5525 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6396,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,(R Z7716 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z5249,Z1127,Z1127⟩,⟨(R Z1946 u40 40),Z5659,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,Z6750,Z2787,Z2787⟩⟩,⟨⟨Z292,Z4327,Z292,Z292⟩,⟨Z1329,Z5341,Z1329,Z1329⟩,⟨Z2231,(R Z5782 u127 127),Z2231,Z2231⟩,⟨(R u60 Z3006 60),(R Z6985 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4495,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R Z5442 u127 127),Z1450,Z1450⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6068,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3331,(R Z7380 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z971,Z4676,Z971,Z971⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,(R Z7776 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨(R u24 Z1156 24),Z5272,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5688 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u24 Z2844 24),(R Z6799 u44 44),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4363,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1360,Z5367,Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z5812,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),Z7057,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4527 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1483 29),(R Z5466 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6164,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R Z7538 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u24 Z994 24),(R Z4730 u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1786 u39 39),Z5573,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2673,Z6560,Z2673,Z2673⟩,⟨Z3741,(R Z7828 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4248,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),Z5299,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2068 104),Z5712,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u49 Z2907 49),Z6837,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 Z491 78),Z4401,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1396,(R Z5389 u127 127),Z1396,Z1396⟩,⟨(R u109 Z2320 109),(R Z5859 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R (R Z7157 u44 44) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4555,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5499,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6253,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3559,(R Z7614 u44 44),Z3559,Z3559⟩⟩,⟨⟨Z1018,Z5209,Z1018,Z1018⟩,⟨Z1834,Z5599,Z1834,Z1834⟩,⟨Z2743,(R (R Z6652 u44 44) u64 64),Z2743,Z2743⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z5233,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),(R Z5642 u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2775,Z6731,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z4305,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5327,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),Z5745,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2990,Z6878,Z2990,Z2990⟩⟩,⟨⟨(R Z560 u76 76),(R Z4466 u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1422 60),Z5425,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2386 45),Z6008,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7323,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨Z1639,Z5530,Z1639,Z1639⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7726 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5254,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 Z1954 104),Z5666,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2811 u39 39),Z6759,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4342 u106 106),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1341,Z5347,Z1341,Z1341⟩,⟨Z2236,(R Z5796 u106 106),Z2236,Z2236⟩,⟨Z3018,(R Z7008 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4499,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5448,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u104 Z2472 104),Z6084,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3368,(R Z7394 u64 64),Z3368,Z3368⟩⟩,⟨⟨Z981,(R Z4692 u127 127),Z981,Z981⟩,⟨Z1729,(R Z5552 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3708,(R (R Z7781 u44 44) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4227 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R Z5278 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2868,(R Z6805 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R Z4368 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5372 u127 127),Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R Z5841 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3105,(R Z7100 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4534,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1493 93),(R Z5472 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6184,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z7559,Z3467,Z3467⟩⟩,⟨⟨Z998,Z5194,Z998,Z998⟩,⟨(R Z1791 u39 39),Z5579,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2678 u124 124),(R Z6576 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3760,(R (R Z7832 u44 44) u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5305,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2083,(R Z5718 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6849 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4406,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1403,(R (R Z5402 u106 106) u127 127),Z1403,Z1403⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5868 u127 127),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3196,(R Z7172 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z906,Z4575,Z906,Z906⟩,⟨(R u29 Z1565 29),(R Z5505 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6272,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3568,Z7625,Z3568,Z3568⟩⟩,⟨⟨Z1025,Z5213,Z1025,Z1025⟩,⟨(R u104 Z1845 104),Z5604,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,Z6668,Z2750,Z2750⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,Z5238,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5648,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6738,Z2779,Z2779⟩⟩,⟨⟨(R Z244 u77 77),(R Z4310 u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),Z5331,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,(R Z5752 u127 127),Z2219,Z2219⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6894 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4472,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1427 12),(R Z5430 u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2409 109),Z6024,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7346 u44 44),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z958,(R Z4655 u106 106),Z958,Z958⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3642,(R Z7734 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4200,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5259,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 Z1966 104),(R Z5671 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2819 103),Z6766,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4348,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1348,Z5352,Z1348,Z1348⟩,⟨Z2240,(R (R Z5801 u106 106) u127 127),Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),Z7029,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4510 u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z5454,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2480 80),Z6108,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3412,(R Z7494 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z985,Z4704,Z985,Z985⟩,⟨Z1737,Z5557,Z1737,Z1737⟩,⟨(R u60 Z2642 60),Z6535,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3715,(R Z7795 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4234,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z5283,Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z5700,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2874 104),Z6812,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4377,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,Z5378,Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R (R Z5846 u106 106) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7127 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4539,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5480 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),(R Z6208 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R Z7566 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u24 Z1002 24),Z5199,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1799,(R Z5586 u127 127),Z1799,Z1799⟩,⟨(R u49 Z2694 49),Z6592,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3764,Z7844,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4262,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5312 u127 127),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2107,Z5723,Z2107,Z2107⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z520 12),(R Z4418 u127 127),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1408,(R Z5407 u127 127),Z1408,Z1408⟩,⟨(R u45 Z2332 45),Z5960,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u94 94),(R Z7247 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z921,(R Z4588 u127 127),Z921,Z921⟩,⟨(R u29 Z1569 29),Z5511,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),Z6288,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R Z7690 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z1035,Z5218,Z1035,Z1035⟩,⟨(R u104 Z1851 104),Z5615,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2754,(R Z6688 u64 64),Z2754,Z2754⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),Z5224,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1860,Z5623,Z1860,Z1860⟩,⟨Z2764,(R Z6708 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4272,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5317,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z2157 u44 44),(R Z5736 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2958 60),(R Z6866 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z551,Z4434,Z551,Z551⟩,⟨Z1413,(R Z5417 u127 127),Z1413,Z1413⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5988,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3233 u64 64),Z7280,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z926,Z4601,Z926,Z926⟩,⟨(R u93 Z1591 93),(R Z5520 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R Z7713 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),(R Z5246 u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1930,(R Z5656 u106 106),Z1930,Z1930⟩,⟨Z2784,Z6744,Z2784,Z2784⟩⟩,⟨⟨Z283,Z4322,Z283,Z283⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨(R u60 Z3003 60),Z6927,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4489,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1440,Z5438,Z1440,Z1440⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6048,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3320,(R Z7363 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z968,(R Z4667 u106 106),Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5541 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z6500,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3654,Z7761,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1153 24),Z5266,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5678,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2835 u127 127),Z6793,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z346 103),Z4354,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1356 u94 94),(R Z5362 u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5807,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3054 60),(R Z7046 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4519,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1475 29),Z5460,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),Z6148,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,(R Z7521 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z991,(R Z4718 u127 127),Z991,Z991⟩,⟨(R Z1763 u106 106),(R Z5570 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2664,Z6548,Z2664,Z2664⟩,⟨Z3733,(R Z7823 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4240,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),(R Z5296 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5708,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2888 u88 88),Z6833,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z473 12),Z4386,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1391,Z5385,Z1391,Z1391⟩,⟨(R u109 Z2316 109),Z5855,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,(R Z7154 u44 44),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4550 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5495,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z6232 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R Z7596 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u24 Z1008 24),Z5206,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z6640 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3773,(R Z7851 u64 64),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z5229,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,Z5638,Z1864,Z1864⟩,⟨Z2771,(R Z6724 u44 44),Z2771,Z2771⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4293,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z5322,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2162 u44 44),Z5741,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2964,Z6875,Z2964,Z2964⟩⟩,⟨⟨Z557,Z4452,Z557,Z557⟩,⟨(R u12 Z1419 12),Z5421,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨Z3304,(R Z7313 u44 44),Z3304,Z3304⟩⟩,⟨⟨Z931,Z4608,Z931,Z931⟩,⟨(R u24 Z1617 24),Z5526,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2574,(R Z6400 u64 64),Z2574,Z2574⟩,⟨Z3618,(R (R Z7717 u44 44) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5251 u106 106),Z1128,Z1128⟩,⟨(R Z1947 u40 40),Z5661,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2796,Z6751,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z293 78),Z4328,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1330,Z5342,Z1330,Z1330⟩,⟨Z2232,Z5784,Z2232,Z2232⟩,⟨(R u60 Z3007 60),Z6987,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4496,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1460 u76 76),Z5443,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6076 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3333,(R Z7381 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z972,Z4680,Z972,Z972⟩,⟨Z1723,Z5547,Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z6520,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R Z7777 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4216,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1158 24),Z5273,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5689 u106 106),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u24 Z2847 24),Z6800,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4364,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1368,Z5368,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R Z5813 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7061 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4528 u106 106),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1489 93),Z5468,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R Z6168 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z7550 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u24 Z995 24),(R Z4731 u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1787 u39 39),Z5575,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2675 u124 124),Z6564,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3756,(R (R Z7829 u44 44) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4250 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5301,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u104 Z2070 104),Z5713,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2921 113),(R Z6838 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4402,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1400,(R Z5398 u106 106),Z1400,Z1400⟩,⟨(R u109 Z2322 109),(R Z5862 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),Z7165,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z900,(R Z4564 u106 106),Z900,Z900⟩,⟨(R u29 Z1556 29),Z5501,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6256,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3563,(R Z7616 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z1019,Z5210,Z1019,Z1019⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5601 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2744,Z6656,Z2744,Z2744⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R Z5234 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1894 u39 39),Z5643,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2776,Z6734,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z4306,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5328,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),(R Z5746 u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6880 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4468 u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5426,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2394 45),Z6012,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7325 u44 44),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z936,(R Z4618 u127 127),Z936,Z936⟩,⟨(R u80 Z1642 80),(R Z5531 u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2579 49),(R Z6424 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7729 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5256,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1960,Z5667,Z1960,Z1960⟩,⟨(R Z2812 u39 39),Z6760,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4343 u106 106),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1342,Z5348,Z1342,Z1342⟩,⟨Z2237,(R Z5797 u106 106),Z2237,Z2237⟩,⟨Z3041,(R Z7019 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4500,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5449,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6088,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3392,(R Z7396 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z982,Z4693,Z982,Z982⟩,⟨Z1730,Z5553,Z1730,Z1730⟩,⟨(R u113 Z2617 113),(R Z6529 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3710,Z7789,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4231,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨(R u103 Z2019 103),Z5696,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u104 Z2869 104),Z6807,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5375 u106 106),Z1381,Z1381⟩,⟨(R u45 Z2303 45),(R (R Z5842 u106 106) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7106 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z813 80),Z4535,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1495 93),(R Z5474 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z6192,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7560 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z999,Z5195,Z999,Z999⟩,⟨(R u103 Z1796 103),(R Z5580 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2679 u124 124),Z6580,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3761,Z7835,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4256,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5306 u127 127),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u45 Z2084 45),Z5719,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z6851,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z515 12),Z4408,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1404,Z5403,Z1404,Z1404⟩,⟨Z2329,(R Z5871 u127 127),Z2329,Z2329⟩,⟨Z3205,(R Z7181 u44 44),Z3205,Z3205⟩⟩,⟨⟨Z907,Z4576,Z907,Z907⟩,⟨(R u29 Z1566 29),(R Z5508 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z6276,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3569,(R Z7626 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z1029,(R Z5215 u106 106),Z1029,Z1029⟩,⟨Z1846,Z5606,Z1846,Z1846⟩,⟨Z2751,(R Z6672 u64 64),Z2751,Z2751⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1096 24),Z5241,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5649 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,Z6739,Z2780,Z2780⟩⟩,⟨⟨Z247,(R Z4312 u127 127),Z247,Z247⟩,⟨Z1304,(R Z5333 u106 106),Z1304,Z1304⟩,⟨Z2220,Z5756,Z2220,Z2220⟩,⟨(R Z2997 u106 106),(R Z6900 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4476,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1428 60),Z5432,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6028 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3316 u124 124),Z7347,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z959,(R Z4656 u106 106),Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,(R Z7740 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z5261 u106 106),Z1148,Z1148⟩,⟨Z1969,(R Z5673 u106 106),Z1969,Z1969⟩,⟨Z2820,Z6768,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z342 103),Z4349,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1349,Z5353,Z1349,Z1349⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7033 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4512 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1471 29),Z5455,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6120,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3432,Z7495,Z3432,Z3432⟩⟩,⟨⟨Z986,(R Z4706 u127 127),Z986,Z986⟩,⟨(R Z1759 u106 106),(R Z5558 u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u60 Z2645 60),Z6536,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3716,(R Z7818 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4235,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),(R Z5284 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5701 u127 127),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2877,Z6815,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨(R u45 Z2312 45),(R Z5848 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7136 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4540,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5488 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,(R Z7581 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z1003,(R Z5201 u106 106),Z1003,Z1003⟩,⟨(R u103 Z1808 103),Z5587,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2705,Z6596,Z2705,Z2705⟩,⟨Z3765,(R Z7845 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4264,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1216 24),Z5313,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2121 109),(R Z5724 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),(R Z6855 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4420 u127 127),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1409,Z5408,Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z5964,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u94 94),Z7254,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z922,(R Z4595 u106 106),Z922,Z922⟩,⟨(R u93 Z1580 93),Z5515,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6352,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R Z7696 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z1036 u88 88),Z5220,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1852,(R Z5616 u127 127),Z1852,Z1852⟩,⟨Z2757,Z6692,Z2757,Z2757⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z5225,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1861 104),(R Z5624 u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2768,(R Z6712 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z190 u72 72),Z4273,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5318,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z2158 u44 44),(R (R Z5737 u106 106) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2959 60),(R Z6867 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z554,(R Z4442 u106 106),Z554,Z554⟩,⟨Z1414,Z5418,Z1414,Z1414⟩,⟨(R u109 Z2363 109),Z5989,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),Z7285,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨(R u93 Z1593 93),Z5521,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6388,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R Z7714 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z1943,Z5657,Z1943,Z1943⟩,⟨Z2785,Z6745,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z290 78),Z4324,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1323,(R Z5339 u127 127),Z1323,Z1323⟩,⟨Z2229,Z5779,Z2229,Z2229⟩,⟨(R u60 Z3004 60),(R Z6958 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4492,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1441,Z5439,Z1441,Z1441⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6052,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3325,(R Z7369 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z969,(R (R Z4671 u106 106) u127 127),Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6508 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3656,(R Z7762 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),(R Z5267 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5679 u127 127),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2840,Z6795,Z2840,Z2840⟩⟩,⟨⟨(R Z347 u72 72),Z4356,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1358 u94 94),Z5363,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5809,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3056 60),Z7050,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4520,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1476 29),Z5462,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3439,(R Z7532 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z992,(R Z4719 u127 127),Z992,Z992⟩,⟨Z1765,(R (R Z5571 u106 106) u127 127),Z1765,Z1765⟩,⟨Z2667,Z6552,Z2667,Z2667⟩,⟨Z3735,(R Z7825 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4246,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z5297 u106 106) u127 127),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5710 u106 106),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2893,Z6834,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z475 12),Z4397,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1394,Z5386,Z1394,Z1394⟩,⟨(R u109 Z2318 109),(R Z5856 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R Z7155 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4551 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6244,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7598 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z1009,(R Z5207 u127 127),Z1009,Z1009⟩,⟨Z1822,(R Z5597 u127 127),Z1822,Z1822⟩,⟨Z2731,(R Z6644 u44 44),Z2731,Z2731⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z5230,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,Z5639,Z1868,Z1868⟩,⟨Z2773,Z6726,Z2773,Z2773⟩⟩,⟨⟨Z194,Z4295,Z194,Z194⟩,⟨Z1278,Z5323,Z1278,Z1278⟩,⟨Z2189,(R Z5742 u127 127),Z2189,Z2189⟩,⟨Z2965,Z6876,Z2965,Z2965⟩⟩,⟨⟨Z558,Z4454,Z558,Z558⟩,⟨(R u60 Z1420 60),Z5422,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2383 45),(R Z6001 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3305,Z7318,Z3305,Z3305⟩⟩,⟨⟨Z932,Z4614,Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5527,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,Z6408,Z2575,Z2575⟩,⟨Z3619,(R Z7722 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z5252,Z1131,Z1131⟩,⟨(R Z1948 u40 40),(R Z5662 u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2802,Z6755,Z2802,Z2802⟩⟩,⟨⟨(R Z296 u72 72),Z4332,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,(R Z5345 u106 106),Z1335,Z1335⟩,⟨Z2234,(R Z5785 u127 127),Z2234,Z2234⟩,⟨(R u60 Z3009 60),Z6990,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4497,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5444,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6077,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3339,(R (R Z7382 u44 44) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z979,Z4687,Z979,Z979⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3703,(R Z7778 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4218,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z5275,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5692 u106 106) u127 127),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u24 Z2853 24),Z6802,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4366 u127 127),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1369,Z5369,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R Z5816 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7067 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4531,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1490 93),Z5469,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z6172,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R (R Z7551 u44 44) u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u24 Z996 24),(R Z4732 u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1788 u39 39),(R Z5576 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2676 u124 124),(R Z6568 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3758,(R Z7830 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4251 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1205 24),(R Z5302 u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 Z2073 104),Z5715,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2927 113),(R Z6841 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4403,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1401,(R Z5399 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R Z7166 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z901,Z4568,Z901,Z901⟩,⟨(R u29 Z1557 29),(R Z5502 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z6260,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,(R (R Z7617 u44 44) u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1023,Z5211,Z1023,Z1023⟩,⟨(R (R Z1843 u40 40) u44 44),Z5602,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2748,Z6660,Z2748,Z2748⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),Z5235,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5645,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2777,Z6735,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),Z4308,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5329,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),Z5748,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2994 u124 124),(R Z6882 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4469,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),Z5427,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2395 45),Z6016,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7330,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z941,(R Z4620 u127 127),Z941,Z941⟩,⟨(R u80 Z1651 80),Z5532,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3639,(R Z7731 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5257 u127 127),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 Z1962 104),Z5668,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u103 Z2816 103),Z6761,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4344 u106 106),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨Z2238,(R Z5798 u106 106),Z2238,Z2238⟩,⟨Z3045,(R Z7020 u44 44),Z3045,Z3045⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4506,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u29 Z1468 29),Z5450,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u104 Z2478 104),Z6092,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3395,(R Z7397 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z983,Z4696,Z983,Z983⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨Z2626,(R Z6532 u64 64),Z2626,Z2626⟩,⟨Z3712,(R Z7790 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4232,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,Z5280,Z1190,Z1190⟩,⟨(R u103 Z2021 103),(R Z5697 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,Z6809,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z4372,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5376,Z1382,Z1382⟩,⟨(R u45 Z2304 45),(R Z5843 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7121 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4536,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1497 93),Z5476,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6193,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7563 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z1000 24),Z5196,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z1797 103),Z5582,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2680 u124 124),Z6584,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3762,(R Z7836 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4258,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u24 Z1212 24),Z5308,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2089 45),Z5720,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2939 113),Z6852,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4414,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1406,Z5404,Z1406,Z1406⟩,⟨(R u45 Z2330 45),Z5930,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3206 u94 94),(R Z7187 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z908,Z4584,Z908,Z908⟩,⟨(R u29 Z1567 29),Z5509,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6280,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z7629 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1030,Z5216,Z1030,Z1030⟩,⟨Z1848,(R Z5607 u127 127),Z1848,Z1848⟩,⟨Z2752,Z6676,Z2752,Z2752⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1099 24),Z5242,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5652 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,(R Z6741 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),Z4314,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1307,Z5334,Z1307,Z1307⟩,⟨Z2222,(R Z5770 u106 106),Z2222,Z2222⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6910 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4477,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5433,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2421 109),Z6036,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3317,Z7351,Z3317,Z3317⟩⟩,⟨⟨Z960,(R Z4659 u106 106),Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3649,(R Z7748 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1149 24),Z5262,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,Z5674,Z1975,Z1975⟩,⟨(R u103 Z2823 103),Z6770,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z343,Z4350,Z343,Z343⟩,⟨Z1353,Z5357,Z1353,Z1353⟩,⟨Z2273,Z5803,Z2273,Z2273⟩,⟨(R Z3049 u124 124),(R Z7035 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4515,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5457 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2491 49),Z6128,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3433,(R Z7500 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z988,(R Z4707 u127 127),Z988,Z988⟩,⟨(R Z1760 u106 106),(R Z5566 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2648 60),(R Z6541 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3719,(R Z7819 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4236,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),(R Z5292 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5703,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u104 Z2878 104),(R Z6817 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4380,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1386,(R Z5381 u127 127),Z1386,Z1386⟩,⟨(R u109 Z2313 109),(R (R Z5849 u106 106) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7138 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4546,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5489 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),Z6216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,Z7582,Z3501,Z3501⟩⟩,⟨⟨Z1004,Z5202,Z1004,Z1004⟩,⟨(R u103 Z1809 103),Z5588,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3767,(R Z7847 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z177,Z4266,Z177,Z177⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5314,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u109 Z2122 109),(R Z5732 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2949 60),(R Z6863 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4424,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z5968,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3228,Z7262,Z3228,Z3228⟩⟩,⟨⟨Z923,(R Z4596 u106 106),Z923,Z923⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6360,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z7698 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5221 u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,(R Z5618 u106 106),Z1853,Z1853⟩,⟨Z2758,Z6696,Z2758,Z2758⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,Z5226,Z1042,Z1042⟩,⟨(R u104 Z1862 104),(R Z5633 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2769,Z6713,Z2769,Z2769⟩⟩,⟨⟨(R Z191 u76 76),Z4276,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1223 24),(R Z5320 u106 106),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2159 u44 44),Z5738,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2961 60),(R (R Z6868 u44 44) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z555,Z4450,Z555,Z555⟩,⟨(R u12 Z1416 12),Z5419,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5992,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3235 u64 64),(R Z7289 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z928,Z4603,Z928,Z928⟩,⟨(R Z1604 u127 127),Z5522,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2557 113),Z6392,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R Z7715 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,Z5248,Z1120,Z1120⟩,⟨(R Z1945 u40 40),Z5658,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2786,(R Z6747 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z291 78),Z4326,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1327,Z5340,Z1327,Z1327⟩,⟨Z2230,Z5781,Z2230,Z2230⟩,⟨(R u60 Z3005 60),(R Z6970 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4494,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1444,Z5441,Z1444,Z1444⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6060,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3328,(R Z7378 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z970,(R (R Z4672 u106 106) u127 127),Z970,Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z6512,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3665,(R Z7765 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z4211,Z87,Z87⟩,⟨(R u24 Z1155 24),(R Z5270 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5687 u106 106),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2841,Z6797,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z354 8),Z4362,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1359 u94 94),(R Z5366 u106 106),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5810 u127 127),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3061 60),Z7055,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4526 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1477 29),(R Z5463 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6160,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z7536,Z3460,Z3460⟩⟩,⟨⟨Z993,(R Z4720 u127 127),Z993,Z993⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨Z2670,Z6556,Z2670,Z2670⟩,⟨Z3737,(R (R Z7826 u44 44) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4247,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1202 24),Z5298,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z2067 104),Z5711,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u49 Z2895 49),Z6835,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z484 u14 14),Z4400,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1395,Z5388,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z5858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R Z7156 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4552 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5498 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6252,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3547,(R Z7604 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1017,Z5208,Z1017,Z1017⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨Z2734,(R Z6648 u44 44),Z2734,Z2734⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z5231,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨Z2774,(R Z6730 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z218,Z4296,Z218,Z218⟩,⟨(R u93 Z1281 93),(R Z5326 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5743,Z2209,Z2209⟩,⟨Z2979,(R Z6877 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),Z4462,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5424 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2385 45),(R Z6004 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,Z7321,Z3306,Z3306⟩⟩,⟨⟨Z933,Z4615,Z933,Z933⟩,⟨(R u80 Z1638 80),Z5528,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,Z7725,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4190,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5253,Z1140,Z1140⟩,⟨(R Z1950 u40 40),(R Z5665 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2810 u39 39),(R Z6757 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨Z1337,Z5346,Z1337,Z1337⟩,⟨Z2235,(R Z5788 u127 127),Z2235,Z2235⟩,⟨Z3011,(R Z6991 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4498,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5445,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6080,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3341,Z7390,Z3341,Z3341⟩⟩,⟨⟨Z980,(R Z4691 u127 127),Z980,Z980⟩,⟨Z1725,(R Z5550 u127 127),Z1725,Z1725⟩,⟨(R u113 Z2615 113),Z6525,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3707,(R Z7780 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4220,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z5276 u127 127),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5693,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2867,Z6803,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4367 u127 127),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1370,Z5371,Z1370,Z1370⟩,⟨(R u45 Z2301 45),(R Z5838 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7094 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4532,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1492 93),Z5471,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6180,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7556 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z997,Z5193,Z997,Z997⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨Z2677,(R Z6573 u44 44),Z2677,Z2677⟩,⟨Z3759,(R (R Z7831 u44 44) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z139,(R Z4252 u127 127),Z139,Z139⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5303,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z5716 u127 127),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u113 Z2928 113),(R Z6847 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨Z1402,(R Z5401 u106 106),Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R Z5865 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7169 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z905,Z4572,Z905,Z905⟩,⟨(R u29 Z1564 29),Z5504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R Z6268 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,(R Z7622 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z1024,Z5212,Z1024,Z1024⟩,⟨(R (R Z1844 u40 40) u44 44),Z5603,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2749,Z6664,Z2749,Z2749⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,Z5237,Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z5646 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6737,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),(R Z4309 u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5330,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R Z5749 u127 127),Z2217,Z2217⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6883 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4470,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1426 60),Z5429,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2398 45),Z6020,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3314 u127 127),(R Z7331 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z957,(R Z4651 u106 106),Z957,Z957⟩,⟨(R (R Z1654 u88 88) u94 94),Z5533,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2587 49),Z6432,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3641,(R Z7732 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1146 u94 94),Z5258,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1963 104),Z5670,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2817,(R Z6763 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z340,Z4347,Z340,Z340⟩,⟨Z1347,(R Z5351 u127 127),Z1347,Z1347⟩,⟨Z2239,(R Z5800 u106 106),Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7021 u44 44) u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨(R u29 Z1469 29),(R Z5453 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6104,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3399,Z7490,Z3399,Z3399⟩⟩,⟨⟨Z984,Z4702,Z984,Z984⟩,⟨Z1736,Z5555,Z1736,Z1736⟩,⟨Z2628,Z6533,Z2628,Z2628⟩,⟨Z3713,(R Z7793 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4233,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z5281,Z1191,Z1191⟩,⟨(R u103 Z2022 103),Z5698,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u104 Z2872 104),(R Z6811 u44 44),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5377,Z1383,Z1383⟩,⟨(R u45 Z2305 45),(R Z5845 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7126,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4538,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5477,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R Z7565 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u24 Z1001 24),Z5198,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z1798 103),(R Z5583 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2682 49),Z6588,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z7841 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4260,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5309 u127 127),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2090 45),Z5721,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2942,Z6853,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z519 12),Z4416,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1407,Z5406,Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z5956,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u94 94),(R Z7241 u44 44),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z920,(R Z4587 u127 127),Z920,Z920⟩,⟨(R u29 Z1568 29),Z5510,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3574,(R Z7631 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z1031,Z5217,Z1031,Z1031⟩,⟨(R u104 Z1849 104),Z5612,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2753,Z6680,Z2753,Z2753⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),Z5243,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1917 109),Z5653,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,Z6742,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z281 78),Z4318,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1315,Z5335,Z1315,Z1315⟩,⟨Z2223,(R Z5772 u106 106),Z2223,Z2223⟩,⟨Z2999,Z6912,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),Z4478,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5434,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6040,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3318,(R Z7352 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z962,(R Z4660 u106 106),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6448 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3651,(R Z7752 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1151 24),Z5263,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5675,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2829 103),(R Z6772 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4351,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1354 u94 94),Z5358,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5805,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7036 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1473 29),Z5458,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2495 49),Z6136,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,Z7516,Z3434,Z3434⟩⟩,⟨⟨Z989,(R Z4708 u127 127),Z989,Z989⟩,⟨Z1761,(R Z5567 u106 106),Z1761,Z1761⟩,⟨Z2651,(R Z6543 u44 44),Z2651,Z2651⟩,⟨Z3722,(R Z7820 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4238,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R Z5293 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5704 u127 127),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u104 Z2880 104),Z6830,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z455 u77 77),Z4384,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1388,(R Z5383 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R (R Z5852 u106 106) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7144 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4547,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5493 u106 106) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6224,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1006 24),Z5203,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R Z6632 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3769,(R Z7848 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z183,Z4268,Z183,Z183⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5315,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2133 u106 106),(R Z5733 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2950 60),(R Z6864 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z531,Z4426,Z531,Z531⟩,⟨Z1411,(R Z5411 u127 127),Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z5976,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,(R Z7264 u64 64),Z3229,Z3229⟩⟩,⟨⟨Z924,Z4599,Z924,Z924⟩,⟨(R u93 Z1582 93),Z5517,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),(R Z6376 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3595,(R Z7704 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z1038 u88 88),Z5222,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1855 104),Z5620,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2760,(R Z6700 u64 64),Z2760,Z2760⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34257 ok34257)
