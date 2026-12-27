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
private def s26602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749701120606252) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 1135001672419541036) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9002839847275296391180) (lf 59928551661581) (lf 59928551661581)) (lf 1974511)) (node (node (lf 900812293645844612) (lf 1135014321366990912) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 8855355988668131672116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 972891878654083092) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 118208171532423) (lf 8855220868584682405918) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 1135019264605585484) (lf 516157) (lf 516157)) (node (lf 15101272273) (lf 7674674288259443916838) (lf 15101272273) (lf 15101272273)) (lf 3522847)) (node (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 972868788104249352) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047028777) (lf 1153049061109858372) (lf 7047028777) (lf 7047028777)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 1135001675037114412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 7527091332868290822190) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 972858892902105102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761)) (node (node (lf 112711552835717) (lf 1135019264605519939) (lf 112711552835717) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 9298023804341949300790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068102) (lf 8707691947592964833302) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14020088513050675216444)) (node (node (lf 253979) (lf 7527136360068471586846) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 118760409694235) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1098997067475222566) (lf 1990887) (lf 1990887)) (lf 3522869)) (node (node (lf 31338833174565) (lf 1008898681950863400) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 8560172030501967134728) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261412394) (lf 1153052359779008582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 864790088998453300) (lf 13221666949) (lf 13221666949)) (node (lf 925743) (lf 8855337970971087274030) (lf 925743) (lf 925743)) (node (lf 130855843971214) (lf 1153029266276384782) (lf 130855843971214) (lf 130855843971214)) (lf 1153054011731804368)) (node (node (lf 122889) (lf 1080987068958376032) (lf 122889) (lf 122889)) (node (lf 135802505322663) (lf 900825484228100160) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 1153049058022850582) (lf 680011) (lf 680011)) (lf 16510730430)) (node (node (lf 1843359) (lf 8855401012569777553438) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 972855593964519432) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 8560226100085774745656) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 7046897705) (lf 8264925065921484406828) (lf 7046897705) (lf 7046897705)) (node (lf 119311039013063) (lf 1044953869933412360) (lf 119311039013063) (lf 119311039013063)) (node (lf 139104396091627) (lf 1153056758496673872) (lf 139104396091627) (lf 139104396091627)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1135014320695902262) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 7084369478396991160372) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 7674521155976508391444) (lf 16175079633) (lf 16175079633)) (lf 139104664461493)) (node (node (lf 1220629) (lf 6715389548831227346974) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 9298122889031309770816) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 972886382169604132) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 99517145063557) (lf 7084333443002902364200) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 972859992011096072) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1153051259327840312) (lf 6912794663) (lf 6912794663)) (lf 3244369)) (node (node (lf 1044936279962468488) (lf 9297978762848117375020) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 6789068428839538032652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368016167084) (lf 1153052362329145452) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 86867056287774)))) (node (node (node (node (lf 1204357) (lf 900827139401121836) (lf 1204357) (lf 1204357)) (node (lf 129753983303844) (lf 8855446056262632734764) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827939109294114897932) (lf 7674737324360576057356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943791)) (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 1135006070466052148) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 9003056024455457079316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7986913337)) (node (node (lf 963857191810515078) (lf 810734799982854174) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 8855446073854818779212) (lf 1007677) (lf 1007677)) (node (lf 876645) (lf 1153022670817132582) (lf 876645) (lf 876645)) (lf 3260709)) (node (node (lf 127005875314855) (lf 864783493069537320) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 7231952413996934955016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608430249) (lf 8560226107782356140102) (lf 128108608430249) (lf 128108608430249)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 878307492130979886) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 8855256906177794457646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040730827) (lf 1153003977508569102) (lf 16040730827) (lf 16040730827)) (lf 13577312605488510992464)) (node (node (lf 3154370575) (lf 123158389325908) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407757334) (lf 8855355989767643299894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108003719927611542) (lf 7674728322658879438870) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609204256988)) (node (node (lf 14765162636) (lf 8855301933377975222302) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 5239505895649074839560) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1153052357631524902) (lf 1925283) (lf 1925283)) (lf 3522871)) (node (node (lf 2751782921) (lf 8855401018067335692328) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453641) (lf 972886380290555912) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 1062968273274765392) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 963869282075697204) (lf 2617319431) (lf 2617319431)) (node (lf 925741) (lf 8855355985369596788782) (lf 925741) (lf 925741)) (node (lf 62128917192781) (lf 8560226076996030562318) (lf 62128917192781) (lf 62128917192781)) (lf 16443662547)) (node (node (lf 5435924489) (lf 1135039060579942512) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651925142) (lf 9298059838636526469184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 7305658340891777351716) (lf 1728715) (lf 1728715)) (lf 17248952545)) (node (node (lf 319523) (lf 9298239963929923944478) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 1152999579059339272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1153035866164822072) (lf 16443613413) (lf 16443613413)) (lf 3211591)) (node (node (lf 92919941079177) (lf 7084360466799689891884) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 140751984984072) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 1108013066178445416) (lf 139104127639725) (lf 139104127639725)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 918839882200670272) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 8855256909476329340980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 7674584206371291693076) (lf 1728595) (lf 1728595)) (lf 134706416615604)) (node (node (lf 12147925125) (lf 7895981169550786134046) (lf 12147925125) (lf 12147925125)) (node (lf 4362543145) (lf 8265060189303468556360) (lf 4362543145) (lf 4362543145)) (node (lf 6510338079) (lf 972891879727824932) (lf 6510338079) (lf 6510338079)) (lf 3277077)) (node (node (lf 125906229502117) (lf 7895990182247599030312) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336097181701) (lf 6125057697579801018376) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257831) (lf 7674737355146901635140) (lf 15638257831) (lf 15638257831)) (lf 3359063)) (node (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 9002686724887965515788) (lf 1679563) (lf 1679563)) (lf 9298240007367613317292) (lf 1008913529518686238)))) (node (node (node (node (lf 1204359) (lf 107213927120940) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7527082325669036064814) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 1153035863212032012) (lf 130306960662733) (lf 130306960662733)) (lf 1958063)) (node (node (lf 909820592747806859) (lf 1135017070347386952) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1098979476296319124) (lf 9298167918430513791028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441748119) (lf 7674584207470803320854) (lf 119311441748119) (lf 119311441748119)) (lf 206716105818168)) (node (node (lf 1543675913) (lf 9297969747952281223198) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558540946620442) (lf 1135024762163740756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942147) (lf 972886382303821862) (lf 942147) (lf 942147)) (lf 3211559)) (node (node (lf 127005338427527) (lf 9298023796645367906344) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 8560117987306438590472) (lf 15503794375) (lf 15503794375)) (node (lf 132506789159081) (lf 1044953874094161990) (lf 132506789159081) (lf 132506789159081)) (lf 3228009))) (node (node (node (lf 9463472261) (lf 963865983540813870) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 864786791604420654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1153012773601722382) (lf 16040730767) (lf 16040730767)) (lf 141303419363537)) (node (node (lf 96217938911367) (lf 138551552344148) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091735) (lf 1135007169977679926) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687688) (lf 1153030366324899862) (lf 123159866687688) (lf 123159866687688)) (lf 139104597410012)) (node (node (lf 10551960982613777399830) (lf 918821191039942686) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 8707493781512778776584) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 972885284000137272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 57727112241161) (lf 9298239969427482083368) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9002902895471056437256) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 140751985573968) (lf 68727060930637) (lf 68727060930637)) (lf 3375481))) (node (node (node (lf 2617434119) (lf 864791194952532022) (lf 2617434119) (lf 2617434119)) (node (lf 925761) (lf 1080959575597416494) (lf 925761) (lf 925761)) (node (lf 7583965257) (lf 140751985033230) (lf 7583965257) (lf 7583965257)) (lf 1108019665060905138)) (node (node (lf 1543675923) (lf 7527028273677414498334) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 8855355995265201438784) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 9002758795676143108132) (lf 6510321741) (lf 6510321741)) (lf 141304224686273)) (node (node (lf 1466531) (lf 7527046293573482151976) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 7674512142180183867400) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 1098997068683182136) (lf 16443547813) (lf 16443547813)) (lf 3408201)) (node (node (lf 101716168319113) (lf 8855247897879028072492) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 9003083039456151584776) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 140753327816812) (lf 132507057823917) (lf 132507057823917)) (lf 783713201077731358))) (node (node (node (lf 73733) (lf 963875879145463872) (lf 73733) (lf 73733)) (node (lf 64324987297813) (lf 864790090139303988) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 9002839851673342902292) (lf 16309182611) (lf 16309182611)) (lf 7986896951)) (node (node (lf 5838725143) (lf 6641611579735509680158) (lf 5838725143) (lf 5838725143)) (node (lf 101717107974313) (lf 1080973869248577608) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401457348688) (lf 9002947946860493013028) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 8412526040113556504708) (lf 6715425583125804515368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 972867688592605192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 972891881875308612) (lf 16577781959) (lf 16577781959)) (lf 3539287)) (node (node (lf 15772016811) (lf 8265042159511796252716) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 1153011673955860492) (lf 1663115) (lf 1663115)) (lf 1648379043718709294) (lf 1135014319085289502)))) (node (node (node (node (lf 1335435) (lf 1008913530458210348) (lf 1335435) (lf 1335435)) (node (lf 7449468943) (lf 8855247898978539700270) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 9003056020057410568204) (lf 130305886822541) (lf 130305886822541)) (lf 7584211053)) (node (node (lf 13758472331) (lf 1008918473160097859) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 864791189650931766) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 972868789043773462) (lf 135804116164807) (lf 135804116164807)) (lf 1007723)) (node (node (lf 153933104447496) (lf 8264961087021922041886) (lf 153933104447496) (lf 153933104447496)) (node (lf 12752142506) (lf 8855446079352376918102) (lf 12752142506) (lf 12752142506)) (node (lf 1990885) (lf 8560226090190170095654) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 8486322021408760414342) (lf 918826688598081576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 1153022668803866632) (lf 15503909063) (lf 15503909063)) (node (lf 1080992019110232232) (lf 1108004268877463622) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195245))) (node (node (node (lf 10000375941) (lf 1135002774548742190) (lf 10000375941) (lf 10000375941)) (node (lf 385065) (lf 9298023799943902789678) (lf 385065) (lf 385065)) (node (lf 16040648847) (lf 972878684111699982) (lf 16040648847) (lf 16040648847)) (lf 9445818464107210014928)) (node (node (lf 783713206178758790) (lf 1135024762163740739) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 8855446061760190873654) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1153035863883120662) (lf 761931) (lf 761931)) (lf 17181884654)) (node (node (lf 12819095703) (lf 1008893184392724510) (lf 12819095703) (lf 12819095703)) (node (lf 1581247) (lf 6124958618387998687240) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 972886383511781432) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 31338833158153) (lf 7379481350381815316524) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 8560226073697495678984) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 8781713142954398154832) (lf 68726792233005) (lf 68726792233005)) (lf 3506553))) (node (node (node (lf 10134560903) (lf 1008913531129298998) (lf 10134560903) (lf 10134560903)) (node (lf 3691405331) (lf 9298122879135705120814) (lf 3691405331) (lf 3691405331)) (node (lf 15101206733) (lf 1153051256509267982) (lf 15101206733) (lf 15101206733)) (lf 7852433461)) (node (node (lf 12013723795) (lf 8855193846986918133790) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 1080969471202066496) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 8560118002699601379364) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 8855211866882985787432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 9002677715489687502856) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 8781695115361749106744) (lf 7047274535) (lf 7047274535)) (lf 3457357)) (node (node (lf 828755251310133384) (lf 819749695819005996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 7674485122781442850828) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 140753864687732) (lf 139104127590573) (lf 139104127590573)) (lf 864777994370547742))) (node (node (node (lf 110512261111941) (lf 1080969471201902627) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593222676) (lf 9298023803242437673012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544200348022960848916) (lf 9002893894868871446548) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577880279)) (node (node (lf 100615985488019) (lf 7527055295275178770462) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 9298239987019668127816) (lf 105565532897460) (lf 105565532897460)) (node (lf 193520556802128) (lf 140751985213476) (lf 193520556802128) (lf 193520556802128)) (lf 3359007)) (node (node (lf 88859811120685952419553314) (lf 8855247895680004816936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026932878649893058) (lf 1153011673687425032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161893) (lf 1153035866970128452) (lf 7584161893) (lf 7584161893)) (lf 3318163)) (node (node (lf 3020201997) (lf 8855355984270085161004) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 7674674273965792755724) (lf 42336231399437) (lf 42336231399437)) (lf 132507192090799) (lf 878307491728326696))))) (node (node (node (node (node (lf 286727) (lf 864785697394393132) (lf 286727) (lf 286727)) (node (lf 130303739125901) (lf 8265105209906579554348) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 1153022669072302092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194287)) (node (node (lf 109962438189190) (lf 918844280247222339) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702322573477) (lf 9298077846437966217268) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1153035863748902932) (lf 65426780905495) (lf 65426780905495)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 9297942726354516951070) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 8265105227498765598796) (lf 499763) (lf 499763)) (node (lf 17248821465) (lf 972878685722312742) (lf 17248821465) (lf 17248821465)) (lf 3178789)) (node (node (lf 96218610196615) (lf 9297978760649094119464) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1153051260133146692) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145))) (node (node (node (lf 1089541) (lf 1135014320024813612) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 819750795330633774) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 9002677718788222386190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194665)) (node (node (lf 13758734477) (lf 1135019269370642508) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855654) (lf 8265042165009354391606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 9002839852772854530070) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020088513050138345532)) (node (node (lf 1220749) (lf 864777995511398430) (lf 1220749) (lf 1220749)) (node (lf 8389107765) (lf 118760410144836) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 140751985229862) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 22542605918217) (lf 1080956277062533160) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9002893888271801679880) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1153055658313941062) (lf 16040960235) (lf 16040960235)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 878307492533633076) (lf 13221798021) (lf 13221798021)) (node (lf 368681) (lf 9298059828740921819182) (lf 368681) (lf 368681)) (node (lf 130855441318030) (lf 972886380693209102) (lf 130855441318030) (lf 130855441318030)) (lf 1153054011597586640)) (node (node (lf 5435940873) (lf 1135030259721961539) (lf 5435940873) (lf 5435940873)) (node (lf 135801968320663) (lf 7896107289032050409536) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1153052356557783062) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249050865)) (node (node (lf 1843393) (lf 9298122870339612098590) (lf 1843393) (lf 1843393)) (node (lf 1564847) (lf 8707502788712033533960) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 8707800052675719594040) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 7046766601) (lf 8855220876281263800364) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614601) (lf 1062968268442927112) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 1062977069904658536) (lf 132507057873101) (lf 132507057873101)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 900825489529700416) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 7527091336166825705524) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 972859992816402452) (lf 123709085556937) (lf 123709085556937)) (lf 138554908754148)) (node (node (lf 5704687637) (lf 7084324430306089467934) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 8855446067257749012544) (lf 4362543157) (lf 4362543157)) (node (lf 1810637) (lf 8560181053094384680996) (lf 1810637) (lf 1810637)) (lf 3383707)) (node (node (lf 125906229469349) (lf 7379481348182792060968) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 8559964864919107715080) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 9003083065844430651448) (lf 16040927463) (lf 16040927463)) (lf 3391829)) (node (node (lf 1044936279962452104) (lf 7379562415175108132908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 972858892767887372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855504637150434525356) (lf 1153055660864077932) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107212987596830)))) (node (node (node (node (lf 1335429) (lf 918828887084392492) (lf 1335429) (lf 1335429)) (node (lf 129753983303820) (lf 9298167914032467279916) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886871749) (lf 972886380558991372) (lf 130305886871749) (lf 130305886871749)) (lf 16040943791)) (node (node (lf 13624254603) (lf 1008916280780783688) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 8265105214304626065460) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248573974) (lf 1153049057888632852) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7986815033)) (node (node (lf 963870386419851410) (lf 7896017198347805163550) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 9298167931624653324364) (lf 516147) (lf 516147)) (node (lf 827459) (lf 7674728331454972461094) (lf 827459) (lf 827459)) (lf 3309861)) (node (node (lf 127004935774343) (lf 7896071247040891846696) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 7305739390291907379208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 8707800060372300988486) (lf 132506789388489) (lf 132506789388489)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 918829992434565166) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 9297978763947629002798) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027415695) (lf 7674584203072756809742) (lf 14027415695) (lf 14027415695)) (lf 132507192107241)) (node (node (lf 96217938911371) (lf 131948912214083) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 9298077847537477845046) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 972885281718435862) (lf 123709622509769) (lf 123709622509769)) (lf 140754468897004)) (node (node (lf 1302559) (lf 9298023791147809767454) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 6789032397843495747592) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 1153055656166457382) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 7046766631) (lf 9298122875837170237480) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 8560181037701221892104) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1071975472529522768) (lf 1941613) (lf 1941613)) (lf 3309941))) (node (node (node (lf 4764803079) (lf 1008905279020490804) (lf 4764803079) (lf 4764803079)) (node (lf 532521) (lf 9298077843139431333934) (lf 532521) (lf 532521)) (node (lf 6510223437) (lf 9002947934765865107470) (lf 6510223437) (lf 6510223437)) (lf 16577880275)) (node (node (lf 663565) (lf 6715371534432717832222) (lf 663565) (lf 663565)) (node (lf 9076626847213796245654) (lf 918839882737614912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14765670602) (lf 7674593222366639472676) (lf 14765670602) (lf 14765670602)) (lf 17248952513)) (node (node (lf 1351843) (lf 6420241649148895789096) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 6051198663690790535176) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 1044953873154637880) (lf 15906676933) (lf 15906676933)) (lf 3260743)) (node (node (lf 101716168335497) (lf 7527082324569524437036) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013061) (lf 1153049057083326472) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307900154029) (lf 140753059381352) (lf 130307900154029) (lf 130307900154029)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 918841539252813888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 9297978767246163886132) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 7674674278363839266836) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980596)) (node (node (lf 98966046916740) (lf 8264916051025648255006) (lf 98966046916740) (lf 98966046916740)) (node (lf 532537) (lf 8855355999663247949896) (lf 532537) (lf 532537)) (node (lf 6376054815) (lf 8560226089090658467876) (lf 6376054815) (lf 6376054815)) (lf 3293461)) (node (node (lf 125906229436549) (lf 8264925063722461151272) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 6789140484234552836104) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 972886384317087812) (lf 16577847527) (lf 16577847527)) (lf 3408215)) (node (node (lf 11611234443) (lf 8265006130714777223212) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1153003977374351372) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 1080950779504255006)))) (node (node (node (node (lf 1335431) (lf 963864884029186092) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 810743596075876398) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 1062968268711362572) (lf 130306155323533) (lf 130306155323533)) (lf 1974385)) (node (node (lf 1155085) (lf 112155823800387) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 9298239976024551850036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415303) (lf 972867689532129302) (lf 135804250415303) (lf 135804250415303)) (lf 206716105719864)) (node (node (lf 3825393685) (lf 7084369466302363254814) (lf 3825393685) (lf 3825393685)) (node (lf 1564851) (lf 1080987063388209236) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 8560181054193896308774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 6715398561535624495238) (lf 7527172394363048755240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 8707691939896383438856) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110461640) (lf 1062968272603676742) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260777))) (node (node (node (lf 10000343173) (lf 1008901980485607470) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 7896071250339426730030) (lf 4362461229) (lf 4362461229)) (node (lf 16040681671) (lf 7231952417295469838350) (lf 16040681671) (lf 16040681671)) (lf 141303419347177)) (node (node (lf 10671480967) (lf 1008923970718318659) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 8265105215404137693238) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163400) (lf 972891878788300822) (lf 15034163400) (lf 15034163400)) (lf 17249001711)) (node (node (lf 10551960982613777399822) (lf 7896125284738862252062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 1152998479547695112) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 9002893914660080746552) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 3825541157) (lf 6641611587432091074604) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874249) (lf 9076689871766028861448) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 8707908152260916215888) (lf 68727060930605) (lf 68727060930605)) (lf 3408249))) (node (node (node (lf 4764917767) (lf 864791188510081078) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161132335144) (lf 1135002771931168814) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 7584096337) (lf 9003056021156922195982) (lf 7584096337) (lf 7584096337)) (lf 2007157)) (node (node (lf 10134659219) (lf 756691604454309918) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 9298077853035035983936) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1153012775078117412) (lf 8389402717) (lf 8389402717)) (lf 141303419248833)) (node (node (lf 1351717) (lf 774711500521963560) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 972858892499451912) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 1108004267937939512) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 128105521160357) (lf 9297969755648862617644) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 1153052355618258952) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104396091597) (lf 1099009165458571374) (lf 139104396091597) (lf 139104396091597)) (lf 810734798842003486))) (node (node (node (lf 335881) (lf 1008911880586788928) (lf 335881) (lf 335881)) (node (lf 93089501971846011145191444) (lf 7896071253637961613364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089988771729391762) (lf 1153022669609173012) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986798647)) (node (node (lf 5838921751) (lf 6715398556030482104350) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 8265105225299742343240) (lf 106115288719529) (lf 106115288719529)) (node (lf 193520556818524) (lf 9076734923155465437220) (lf 193520556818524) (lf 193520556818524)) (lf 3473689)) (node (node (lf 1368103) (lf 7084360464600666636328) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8560027915313891016712) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 8560226106682844512324) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 8633859947400709554314) (lf 918828887621337132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 1153012773467504652) (lf 15772246155) (lf 15772246155)) (lf 1648379043718676526) (lf 774711505823563816)))) (node (node (node (node (lf 1597579) (lf 1080958479508570156) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 9297969756748374245422) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1153049057351761932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913489)) (node (node (lf 112711552835723) (lf 1008918479804039244) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 7896071254737473241142) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1153012774138593302) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 153935386165268) (lf 8855256897381701435422) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362575925) (lf 9298167937122211463254) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 9002947947960004640806) (lf 1876163) (lf 1876163)) (lf 3375413)) (node (node (lf 8486322024707295297670) (lf 7896125290236420390952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 7305793433487435923464) (lf 14430036103) (lf 14430036103)) (node (lf 1080992018976014504) (lf 140751985492038) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3244397))) (node (node (node (lf 11074117765) (lf 1135002771931029550) (lf 11074117765) (lf 11074117765)) (node (lf 7583686697) (lf 7527172397661583638574) (lf 7583686697) (lf 7583686697)) (node (lf 130855844004038) (lf 8560117990604973473806) (lf 130855844004038) (lf 130855844004038)) (lf 1153054011731837160)) (node (node (lf 1006739465) (lf 1135024766928781398) (lf 1006739465) (lf 1006739465)) (node (lf 135801968418983) (lf 9298167919530025418806) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 1062968269382451222) (lf 778323) (lf 778323)) (lf 140753999085758)) (node (node (lf 12819095695) (lf 1080950779504394270) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 6789041405042750504968) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 9002902921859335503928) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 57728185999397) (lf 7527055302971760164908) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 8707800026287440527368) (lf 119310502125765) (lf 119310502125765)) (node (lf 110016824881924623630434348) (lf 1153051260938453072) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1080963977066709046) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 8855446057362144362542) (lf 7717969971) (lf 7717969971)) (node (lf 16174948557) (lf 1153052356020912142) (lf 16174948557) (lf 16174948557)) (lf 68727329169461)) (node (node (lf 14161207443) (lf 9297915704756752678942) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 1135012667535818816) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 1153022670682914852) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9297933724652820332584) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 1153002877594271752) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9003056044246666379320) (lf 7449927719) (lf 7449927719)) (lf 3490125)) (node (node (lf 1044936279962468516) (lf 7896026213243641315372) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769540) (lf 972855594232954892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307497500845) (lf 8781713156148537688168) (lf 130307497500845) (lf 130307497500845)) (lf 878307491057238046))) (node (node (node (lf 92368171745412) (lf 1080969474624847936) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716973740197) (lf 8265042163909842763828) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 1153029266679037972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577880247)) (node (node (lf 118208171532435) (lf 783713202218582046) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857256) (lf 963882476215369804) (lf 101717040857256) (lf 101717040857256)) (node (lf 123709890961617) (lf 1153049058962374692) (lf 123709890961617) (lf 123709890961617)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 7084369471799921393704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 6789149491433807593480) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258185) (lf 1044953873959944260) (lf 7047258185) (lf 7047258185)) (lf 3375457)) (node (node (lf 7315234853) (lf 9298077842039919706156) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 972878683977482252) (lf 59928820162629) (lf 59928820162629)) (lf 16175194343) (lf 92364614426664))))) (node (node (node (node (node (lf 1106053) (lf 864785690951942188) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 8855401020266358947884) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 972885281047347212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175194287)) (node (node (lf 109962438189188) (lf 109956800512067) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702322573461) (lf 1008905279020630068) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672326) (lf 1071975468502990868) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1112522164304265398)) (node (node (lf 118209782145159) (lf 7084360459103108497438) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 8855401037858544992332) (lf 499755) (lf 499755)) (node (lf 17248821457) (lf 8560118003799113007142) (lf 17248821457) (lf 17248821457)) (lf 3195173)) (node (node (lf 127005338443943) (lf 7379562412976084877352) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687899719) (lf 9002758780282980319240) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 1153052359644790852) (lf 132506789404873) (lf 132506789404873)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 864786796906020910) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 7896026214343152943150) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 7674521152677973508110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194641)) (node (node (lf 918828891447050372) (lf 117653516222531) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 8855337975369133785142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 1153022669743390742) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 114852565098911132447113276)) (node (node (lf 1810581) (lf 7896071241543333707806) (lf 1810581) (lf 1810581)) (node (lf 8389107757) (lf 118761215098907) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1153049059096592422) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 57727112241189) (lf 1134999473396285480) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1153029265873731592) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1153056757825585222) (lf 15906726091) (lf 15906726091)) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 900827139937992756) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 532525) (lf 918829987132964910) (lf 532525) (lf 532525)) (node (lf 1712209) (lf 1153030365788028942) (lf 1712209) (lf 1712209)) (lf 1990771)) (node (node (lf 663567) (lf 1135030264486920288) (lf 663567) (lf 663567)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 1153055655092715542) (lf 1810643) (lf 1810643)) (lf 17249050849)) (node (node (lf 15033958558) (lf 8855446048566051340318) (lf 15033958558) (lf 15033958558)) (node (lf 1564831) (lf 8781289765007005958152) (lf 1564831) (lf 1564831)) (node (lf 15638241477) (lf 8781587028970692018232) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 57728185999369) (lf 9297942734051098345516) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906183) (lf 1071975467697684488) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 1071984269159415912) (lf 132507057873069) (lf 132507057873069)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 900825483422752832) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7896026217641687826484) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 8707538824106122330132) (lf 132506252353741) (lf 132506252353741)) (lf 1135041812513980596)) (node (node (lf 10182981059645083369476) (lf 7527046288075924013086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639465) (lf 9298167925027583557696) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 9002902910864219226148) (lf 2072797) (lf 2072797)) (lf 3457297)) (node (node (lf 125905424130181) (lf 7527055300772736909352) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 8707538817509052563464) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1153052358839484472) (lf 16577798375) (lf 16577798375)) (lf 3424597)) (node (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 7674521151578461880332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298240007368015970476) (lf 1153055660998295662) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 963857187447791646)))) (node (node (node (node (lf 1597573) (lf 918841537910636588) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 9298239971626505338924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 1153030365653811212) (lf 112713566560397) (lf 112713566560397)) (lf 1958119)) (node (node (lf 11476787339) (lf 1080973869248479299) (lf 11476787339) (lf 11476787339)) (node (lf 828761849185206420) (lf 8855401024664405458996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748167) (lf 9003074038853966594068) (lf 119311441748167) (lf 119311441748167)) (lf 7852597305)) (node (node (lf 963870385950048390) (lf 8264952079822667284510) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 9298239989218691383372) (lf 516123) (lf 516123)) (node (lf 876647) (lf 1153029267886997542) (lf 876647) (lf 876647)) (lf 3326245)) (node (node (lf 100617059360903) (lf 8265006128515753967656) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 7674674271766769500168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 9002947965552190685254) (lf 132506789388457) (lf 132506789388457)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 918841538044854318) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 7379562416274619760686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040730823) (lf 1153011674090078222) (lf 16040730823) (lf 16040730823)) (lf 141303419363565)) (node (node (lf 10671480971) (lf 131954482479188) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 1008906378532257846) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163414) (lf 1153029266813255702) (lf 15034163414) (lf 15034163414)) (lf 140754468896988)) (node (node (lf 10551816850382935736334) (lf 8265042151815214858270) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 7674476113383164837896) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 7305793459875714990136) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 31338833174537) (lf 8855446054063609479208) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 8707754990291166740488) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722712141) (lf 1098997070293794896) (lf 62129722712141) (lf 62129722712141)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 1008913530995081268) (lf 2617368583) (lf 2617368583)) (node (lf 7583834153) (lf 963865983540953134) (lf 7583834153) (lf 7583834153)) (node (lf 7583965261) (lf 1153035863346249742) (lf 7583965261) (lf 7583965261)) (lf 16577880243)) (node (node (lf 663561) (lf 7084306415907579953182) (lf 663561) (lf 663561)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 972868789983297572) (lf 1810525) (lf 1810525)) (lf 17248821441)) (node (node (lf 1368227) (lf 6641602578033813061672) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 6124985639985762959368) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 1062968271664152632) (lf 15906676901) (lf 15906676901)) (lf 3293511)) (node (node (lf 128105521160359) (lf 7896017206044386557996) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 9003074032256896827400) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091621) (lf 1071986468182671468) (lf 139104396091621) (lf 139104396091621)) (lf 3383707))) (node (node (node (lf 1122313) (lf 105558753960000) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 7379562419573154644020) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 972878684514353172) (lf 16309215443) (lf 16309215443)) (lf 138554908639412)) (node (node (lf 1237015) (lf 8855211861385427648542) (lf 1237015) (lf 1237015)) (node (lf 466985) (lf 9298077857433082495048) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 8707800041680603316260) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 8412490009117514285188) (lf 8855220874082240544808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7305649318299359805448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 8560181070686570725444) (lf 16040911047) (lf 16040911047)) (lf 3424599)) (node (node (lf 15772000427) (lf 8855301941074556616748) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 6789140486433576091660) (lf 13758980235) (lf 13758980235)) (lf 1648379043718709350) (lf 1080971123556745246)))) (node (node (node (node (lf 1597575) (lf 1008900885470511148) (lf 1597575) (lf 1597575)) (node (lf 3154436111) (lf 7896017207143898185774) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629957) (lf 1108004264985149452) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946281)) (node (node (lf 5167751181) (lf 963882476215304259) (lf 5167751181) (lf 5167751181)) (node (lf 1098979476296204436) (lf 7379562420672666271798) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441649815) (lf 9002749780780306956310) (lf 119311441649815) (lf 119311441649815)) (lf 206715971502136)) (node (node (lf 3825393673) (lf 7527091324072197799966) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 1135030259721961556) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1153030367398641702) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 8486322024707362447522) (lf 8855337967672552390696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 9002839845076273135624) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461608) (lf 1071975471858434118) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 1080959579020197934) (lf 11074084997) (lf 11074084997)) (node (lf 385069) (lf 8265006131814288850990) (lf 385069) (lf 385069)) (node (lf 13624729743) (lf 7305739393590442262542) (lf 13624729743) (lf 13624729743)) (lf 141303419347153)) (node (node (lf 11745222791) (lf 1080981565829988419) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 8855401025763917086774) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 8781587010278994346006) (lf 778333) (lf 778333)) (lf 17249001663)) (node (node (lf 86441664369572064459407374) (lf 8855355976573503766558) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 5460875831733246869512) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 1153029269094957112) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 2751766537) (lf 6715398563727063498796) (lf 2751766537) (lf 2751766537)) (node (lf 12101424440460528091144) (lf 1153030365385375752) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129722466349) (lf 8781695128555888640080) (lf 62129722466349) (lf 62129722466349)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 100061195821110) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 8265105211006091182126) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 1153049057485979662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 8389566549)) (node (node (lf 12013707411) (lf 7895963155152276619294) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 963875879145603136) (lf 3825655861) (lf 3825655861)) (node (lf 6241820749) (lf 7674674287159932289060) (lf 6241820749) (lf 6241820749)) (lf 1157563658807279808)) (node (node (lf 88255274414894044227608610) (lf 7895981175048344272936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 8707529810309797806088) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 140751985377336) (lf 7449944167) (lf 7449944167)) (lf 3539273)) (node (node (lf 128104447385737) (lf 7084369473998944649260) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 1153056753664835592) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104396091565) (lf 140753462034542) (lf 139104396091565) (lf 139104396091565)) (lf 878300893987373086))) (node (node (node (lf 598025) (lf 1008911876090257472) (lf 598025) (lf 598025)) (node (lf 93091568025198314593337364) (lf 8265006135112823734324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7305793440084505690132) (lf 64327135043605) (lf 64327135043605)) (lf 7986667575)) (node (node (lf 47832447049751) (lf 7084333437505344225310) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 8855446071655795523656) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348688) (lf 1153035864822644772) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490073)) (node (node (lf 30239724216359) (lf 7896017203845363302440) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 8781388844198808289288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 8707800059272789360708) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7231952416195958210572) (lf 1679437) (lf 1679437)) (lf 16175194347) (lf 783718705078321192)))) (node (node (node (node (lf 1335443) (lf 1080958476085649452) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 7084369475098456277038) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 9003083041655174840332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211049)) (node (node (lf 11610988677) (lf 1080976068271767619) (lf 11610988677) (lf 11610988677)) (node (lf 65424633258007) (lf 8265006136212335362102) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 7674674279463350894614) (lf 135804116164759) (lf 135804116164759)) (lf 14020088513050675347548)) (node (node (lf 153935386165256) (lf 9297978755151535980574) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362575917) (lf 9298239994716249522262) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1153035864956862502) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 1384489) (lf 8855355982071061905448) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 7674728314962298044424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 1153049061244076102) (lf 1925227) (lf 1925227)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 1135014320159031342) (lf 13221601413) (lf 13221601413)) (node (lf 532527) (lf 900815588623450158) (lf 532527) (lf 532527)) (node (lf 114362766901390) (lf 9002839848374808018958) (lf 114362766901390) (lf 114362766901390)) (lf 1085498367919587536)) (node (node (lf 122893) (lf 1080987066810892384) (lf 122893) (lf 122893)) (node (lf 135801968418967) (lf 9298239977124063477814) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1098997066401480726) (lf 778315) (lf 778315)) (lf 17181884606)) (node (node (lf 104464276177038) (lf 1134993975838146590) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292319) (lf 7305550239107557474312) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 1153030368606601272) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 57727112224777) (lf 783720898799976492) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 9002947931467330224136) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824868412175078228012) (lf 1153052360450097232) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1080963973643788342) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 9298167915131978907694) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 1153055654555844622) (lf 15101206729) (lf 15101206729)) (lf 112434676543674628493180980)) (node (node (lf 14161436819) (lf 6420241643651337650206) (lf 14161436819) (lf 14161436819)) (node (lf 3825655849) (lf 8265105220901695832128) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 7674728330355460833316) (lf 16980386013) (lf 16980386013)) (lf 3449251)) (node (node (lf 95119098552453) (lf 6641611585233067819048) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 6789077433839769534472) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 8781713129760258621496) (lf 7986798663) (lf 7986798663)) (lf 3178833)) (node (node (lf 1044928033423917192) (lf 8264961094718503436332) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 9002650696090946486284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127393965) (lf 1153051262549065832) (lf 139104127393965) (lf 139104127393965)) (lf 918821190502998046))) (node (node (node (lf 109960357789828) (lf 1080969471201927232) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 7896125296833490157620) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308434414017740820) (lf 9002902902068126203924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 135805995245751)) (node (node (lf 118209782145171) (lf 7895990176750040891422) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897448) (lf 1008918473160163404) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305049) (lf 1153051257985663012) (lf 15101305049) (lf 15101305049)) (lf 3440927)) (node (node (lf 88859811120682653817520134) (lf 7896026211044618059816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 7305658325498614562824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161865) (lf 1062968272469459012) (lf 7584161865) (lf 7584161865)) (lf 3408225)) (node (node (lf 59926403915789) (lf 1008900880974118956) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8560117989505461846028) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343) (lf 1008913530189774888))))) (node (node (node (node (node (lf 1138821) (lf 878307491996762156) (lf 1138821) (lf 1138821)) (node (lf 95119165653132) (lf 9298122878036193493036) (lf 95119165653132) (lf 95119165653132)) (node (lf 100344827939109294114947084) (lf 1153029266142167052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958123)) (node (node (lf 9597722763) (lf 109964249694280) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 1080962874132299828) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 140751985082388) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 7986913385)) (node (node (lf 819742003734659206) (lf 7527082316872943042590) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 9298122895628379537484) (lf 499739) (lf 499739)) (node (lf 1153045214430691536) (lf 9002839861568947552294) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3227941)) (node (node (lf 100616656707719) (lf 7527136365566029725736) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504451858498) (lf 1153012773199069192) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789404841) (lf 972891882009526342) (lf 132506789404841) (lf 132506789404841)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 864786790463569966) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 8264961095818015064110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027415751) (lf 972859992413749262) (lf 14027415751) (lf 14027415751)) (lf 7584161873)) (node (node (lf 1171471) (lf 123151745450051) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 7896125297933001785398) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270018969750) (lf 7305793441184017317910) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224719085)) (node (node (lf 1810573) (lf 8265006123018195828766) (lf 1810573) (lf 1810573)) (node (lf 1564735) (lf 118761215451216) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1153051258119880742) (lf 1925315) (lf 1925315)) (lf 3506487)) (node (node (lf 3825541159) (lf 8265105207707556298792) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874311) (lf 7674737322161552801800) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 1044953874765250640) (lf 16040943787) (lf 16040943787)) (lf 3457393))) (node (node (node (lf 1105927) (lf 98961684193332) (lf 1105927) (lf 1105927)) (node (lf 7583834157) (lf 8265060175009817395246) (lf 7583834157) (lf 7583834157)) (node (lf 5436448841) (lf 972891878251429902) (lf 5436448841) (lf 5436448841)) (lf 16577896691)) (node (node (lf 106505) (lf 1135039055815114819) (lf 106505) (lf 106505)) (node (lf 9076653869361651925158) (lf 8855337980866691924032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 6789149506826970382372) (lf 1810635) (lf 1810635)) (lf 17249050817)) (node (node (lf 303139) (lf 9298167906335885885470) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9002650693891923230728) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 9002947957855609290808) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 101716168335525) (lf 6715425585324827770924) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 1098997065461956616) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 1099005866923688040) (lf 139104127639757) (lf 139104127639757)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 900827140743299136) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 8264961099116549947444) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 1153003977911222292) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 138554908754100)) (node (node (lf 12147925139) (lf 774706002963824670) (lf 12147925139) (lf 12147925139)) (node (lf 466997) (lf 9298239982621621616704) (lf 466997) (lf 466997)) (node (lf 6510338135) (lf 1153030367264423972) (lf 6510338135) (lf 6510338135)) (lf 3522833)) (node (node (lf 99517413499013) (lf 783718699776720936) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1153003977105915912) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1153055657374416952) (lf 15638257863) (lf 15638257863)) (lf 3473749)) (node (node (lf 3154485291) (lf 864785692092792876) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 972859992279531532) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 1153056760509939822) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1008893184392585246)))) (node (node (node (node (lf 1138823) (lf 94568939421740) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 7084360467899201519662) (lf 129753983254668) (lf 129753983254668)) (node (lf 130305886871693) (lf 972891878117212172) (lf 130305886871693) (lf 130305886871693)) (lf 16040911023)) (node (node (lf 13624270987) (lf 1135017065582231619) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319140) (lf 8855446060660679245876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415315) (lf 1153055654958497812) (lf 135804250415315) (lf 135804250415315)) (lf 206716105818216)) (node (node (lf 963870386419851398) (lf 8855247890182446678046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007679) (lf 1008923970718318676) (lf 1007679) (lf 1007679)) (node (lf 843843) (lf 7674737338654227218470) (lf 843843) (lf 843843)) (lf 3162407)) (node (node (lf 127005875364007) (lf 8855301938875533361192) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 972878683709046792) (lf 14430052551) (lf 14430052551)) (node (lf 128108474212521) (lf 1153035867104346182) (lf 128108474212521) (lf 128108474212521)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 107214061338670) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 7527136368864564609070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027382927) (lf 6789149494732342476814) (lf 14027382927) (lf 14027382927)) (lf 141303419363561)) (node (node (lf 11745222795) (lf 138546787287107) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 1080963973643927606) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376776) (lf 972886381230080022) (lf 14564376776) (lf 14564376776)) (lf 140754468831452)) (node (node (lf 10551960965571011592206) (lf 8855337962174994251806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 972854494452875272) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 7674728341350577111096) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 57728185999399) (lf 9298167911833444024360) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 8781541966586139164680) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 1108004269548552272) (lf 68726792478797) (lf 68726792478797)) (lf 3277175))) (node (node (node (lf 4764852231) (lf 1135006070465912884) (lf 4764852231) (lf 4764852231)) (node (lf 925737) (lf 1008901980485746734) (lf 925737) (lf 925737)) (node (lf 6510223433) (lf 1098997065864609806) (lf 6510223433) (lf 6510223433)) (lf 16309182643)) (node (node (lf 1225023080049508360) (lf 7379454321087469649950) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653868811560468630) (lf 8265060184905422045248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749)) (lf 141304224686305)) (node (node (lf 1400995) (lf 7084324435803647606824) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 7305577260705321746440) (lf 17248559295) (lf 17248559295)) (node (lf 16443547845) (lf 1071975470918910008) (lf 16443547845) (lf 16443547845)) (lf 3342663)) (node (node (lf 128104447402121) (lf 8264952087519248678956) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 1153051256106614792) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823949) (lf 1099008065946943596) (lf 132507057823949) (lf 132507057823949)) (lf 774706001822973982))) (node (node (node (lf 4899020807) (lf 107215269298240) (lf 4899020807) (lf 4899020807)) (node (lf 64325255864357) (lf 7527136372163099492404) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 8707691946493453205524) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 3691241495) (lf 9297933719155262193694) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 1008916274136907848) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348688) (lf 8781587017975575740452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375385)) (node (node (lf 8412526037914533249156) (lf 9297942731852075089960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 7674584199774221926408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1153030369411907652) (lf 16040911015) (lf 16040911015)) (lf 3490135)) (node (node (lf 11745452171) (lf 9298023798844391161900) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 7674584201973245181964) (lf 1925323) (lf 1925323)) (lf 13503521126143666995246) (lf 1134993975838007326)))) (node (node (node (node (lf 1204363) (lf 1008900880973979692) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 8264952088618760306734) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 140751985016844) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946257)) (node (node (lf 11610988683) (lf 1008918477656555596) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 7527136373262611120182) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 7674593214670058078230) (lf 135804250415255) (lf 135804250415255)) (lf 1024123)) (node (node (lf 3825377289) (lf 819741999237611550) (lf 3825377289) (lf 3825377289)) (node (lf 1466539) (lf 1135039055815114836) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 972891879862042662) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 8486285992611741450374) (lf 9298059825442386935848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 9076626821371245559816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1049465172316979368) (lf 1098997069622706246) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 1080959575597277230) (lf 13221568645) (lf 13221568645)) (node (lf 7583686701) (lf 8855301942174068244526) (lf 7583686701) (lf 7583686701)) (node (lf 16040681615) (lf 7674674275065304383502) (lf 16040681615) (lf 16040681615)) (lf 141303419314385)) (node (node (lf 11745353871) (lf 1080981571400237142) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 9298122883533751631926) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 9002947939163911618582) (lf 761939) (lf 761939)) (lf 17248936127)) (node (node (lf 10671546511) (lf 9298077834343338311710) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 6051171642093026263048) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 7674737348549831868472) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 7046766629) (lf 7084333445201925619756) (lf 7046766629) (lf 7046766629)) (node (lf 12101532530700077023240) (lf 972891877848776712) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68726792429645) (lf 1153049061915164752) (lf 68726792429645) (lf 68726792429645)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 963870381587324982) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 8855401021365870575662) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 9003074035555431710734) (lf 14027432137) (lf 14027432137)) (lf 8389566517)) (node (node (lf 14161191059) (lf 8264898036627138740254) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 1008911876090396736) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 972878685588095012) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 8264916056523206393896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8781316786604770230280) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 8707908139066776682552) (lf 7047274567) (lf 7047274567)) (lf 3391821)) (node (node (lf 128105521160329) (lf 7527091331768779194412) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 6789041407241773760524) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057627309) (lf 1108019663248212084) (lf 132507057627309) (lf 132507057627309)) (lf 864780749256523806))) (node (node (node (lf 110512261111943) (lf 1008913531800387648) (lf 110512261111943) (lf 110512261111943)) (node (lf 93091568007182266614972436) (lf 8855301945472603127860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879364) (lf 7674728321559367811092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 13798700558169410289718)) (node (node (lf 84023517546408279781031942) (lf 7379481342685233922078) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864792845495992488) (lf 9298167929425630068808) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 193520556818512) (lf 1044953871812460580) (lf 193520556818512) (lf 193520556818512)) (lf 3522841)) (node (node (lf 88858040197222780681601030) (lf 8264952085320225423400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571875973) (lf 9002749773083725561864) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 9002947964452679057476) (lf 1908841) (lf 1908841)) (lf 3440987)) (node (node (lf 3020251173) (lf 8265060173910305767468) (lf 3020251173) (lf 3020251173)) (node (lf 59928551710789) (lf 7305739392490930634764) (lf 59928551710789) (lf 59928551710789)) (lf 16175194347) (lf 864783498371137576)))) (node (node (node (node (lf 1597587) (lf 1080971124496269356) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 7379517380278345973806) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 1153052355886694412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211025)) (node (node (lf 13758472325) (lf 1080976073842098252) (lf 13758472325) (lf 13758472325)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 972878684648570902) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516)) (node (node (lf 153935386148872) (lf 7379562407478526738462) (lf 153935386148872) (lf 153935386148872)) (node (lf 8389140541) (lf 9298240000213807661152) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1044953871946678310) (lf 1925351) (lf 1925351)) (lf 3424565)) (node (node (lf 2751782949) (lf 9298077839840896450600) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 972885280778911752) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1153051260267364422) (lf 7449976939) (lf 7449976939)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 819754092724666420) (lf 11074183301) (lf 11074183301)) (node (lf 7583834159) (lf 8265042160611307880494) (lf 7583834159) (lf 7583834159)) (node (lf 130855844003982) (lf 1153022669206519822) (lf 130855844003982) (lf 130855844003982)) (lf 1153054011731837136)) (node (node (lf 5435940877) (lf 1080987063388209219) (lf 5435940877) (lf 5435940877)) (node (lf 105015642742935) (lf 7527172407557188288576) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 140751985098774) (lf 778267) (lf 778267)) (lf 17181819070)) (node (node (lf 1581215) (lf 8265105202209998159902) (lf 1581215) (lf 1581215)) (node (lf 1564855) (lf 7674485120582419595272) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 972891881070002232) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 3825541129) (lf 7895990184446622285868) (lf 3825541129) (lf 3825541129)) (node (lf 110514274869385) (lf 1153035862943596552) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623227781164) (lf 1153055658985029712) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 1135007169977540662) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 9298239972726016966702) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 1153056754067488782) (lf 16174948553) (lf 16174948553)) (lf 139104664576181)) (node (node (lf 945853788350218387) (lf 6641602572536254922782) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 466999) (lf 8855401031261475225664) (lf 466999) (lf 466999)) (node (lf 1843421) (lf 7674737337554715590692) (lf 1843421) (lf 1843421)) (lf 3482023)) (node (node (lf 125905692598437) (lf 6715398561528040243240) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7674521149379438624776) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 9003074058645175894072) (lf 7986798631) (lf 7986798631)) (lf 3211601)) (node (node (lf 8560118005452542083208) (lf 8855256905078282829868) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 1152999579327774732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368016167116) (lf 1153055660595642472) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 918841536971112478))) (node (node (node (lf 900812293645844612) (lf 1135012667535679552) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025331) (lf 8265060178308352278580) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509764628) (lf 1153030366190682132) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577781975)) (node (node (lf 100615985488007) (lf 8264925058224903012382) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881064) (lf 1080976068271833164) (lf 105565532881064) (lf 105565532881064)) (node (lf 17248821469) (lf 1153052357497307172) (lf 17248821469) (lf 17248821469)) (lf 3490079)) (node (node (lf 88859811120685952352403462) (lf 8264961092519480180776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 7674593206973476683784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161833) (lf 140751985475652) (lf 7584161833) (lf 7584161833)) (lf 3440993)) (node (node (lf 95119232770189) (lf 1080958476085788716) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 8707691942095406694412) (lf 59928820162573) (lf 59928820162573)) (lf 132507192058031) (lf 783720904101576748))))))
set_option maxRecDepth 524288 in
private def p26602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bda73bc0c1185539ce73b8e7319953c8678c874c9ce739cc679855d8292157402580c118563c843a687790e2a3ce40bd8297053e084472e8c909cef031c5f785691eaa335473b8c911e6b044479a4f218aba0e22739cf211ce53d1620c837c9e433d146658f2119d13d162b2814d1e8a03046158ce9022a324416184971ead3d1e2a28f469eaf04dc0854f21818e3c845f78cd51eab045c79ac12318d13c860638bef018230ac2b080490292159479a8f1d19ba3d5c790817b04223d52790c0c717de0d5c38887170f7a1cbc39f874f06de0e2c24081231cb63c827aace5d1ea93d5e15b8f559e02324278ec35d0a8a0f3401e837e9ce7337c674835f0aca0f147394f099e3a3352160cf090e2d0aee15d82c106313d4e397874f07163d4624084ae9e9f1ef43c585129e9b05340cc4f4b8ace0ef42a285969e930a243344f338a8a3cca765c55f1d953d1e1de85929e8b33540e68f43856a06627a0c355004e0dba799c35d1e653c2e78585de9e7f125c7314f3d8c8e1a9c3314f3b83e20c62799c0411e653ce60a4856102f93c1e7838cee9e6f1f0c3be84f09e6b008c0138cdd06ba1514799c3cd06fd3cc614b84810d093b7e19e8ede9e5f3c5c2564f2d99d23cae67a8f298a0612ca793c4971e4b3c5c2584f239cb633c2790ccf108ea31a278fc3df09653c7608a8c909e370a240754f198ef21c5278bc50319e93bc677886b319e53c5624884ca9e270e24788cea10f193c3e10b817a9e1b1784785c5250cc53c26397874f07113c1e3598cf48e8f0d7c1df87469e0b12cc1c784ac9e07153c7554df786ba37da780c1111dff031c6348efd82462fba778c29f1de13bee2ae848307150b3602c808085970b2c18982cc9df300c476b4ef182923bc277bc49507393bd60048005020d3bce00281089de31564028817c9ddf0e3c2504e2f80d238ba776c6010d7138f61a18e3c8cdb043c53c83251391043e18f831b063a274a085c10f0022042a333c3e9087917a633685190ccd17962f485170bc93bae23184db08493ba632b865915b53b9e220843b011e02e2772c55302e13b8e32386649dc303e406c8edf85260be26a2c33b0589350606981088c2b35046a286151a853b762a58e1a9a1f155c2ac8d0e9db7034c0754ed9810e02e276bc08701493b560a6819b8ae6066a769c3371c853b461ae84db07011c963db87249d9f0d742a983809d9b053c0f580209d970a6c0be4ec9802614c2763c56107130d5c1c44dd79bae1a346a94ec586ae01541c54ec3809201545d84ec184ba0c6275fc6891a953af60a6856f0a613aee06d849108e53ae60e5856f00b6065a75bc0571d2d1c663d687189d6b160c0bd87890f191d76750875c9d6707a41134eb188ee3abe3e287658f6e1d92756c611017210f2755c35d079e1d1e01b837e8e1f0d5c0a4870f0e8e05f433a838a9d530f342c94ea78ac616523dac7c50d221b7636e87b49d4b134c34e4ea386aa0db2750c7bb0e8d055e0a381568d3f1a5c34f4e9f80b201f274ec1db03c6060c03e469d8d2e1a7274dc3550a6a0eb41b64e998c92132a74bc1e9011a02e274ac3450d7d3a4e34186bc9d23048419880ef02613a3e19285b90d4512e63c187850e6d102619c86cd0d7a15ac26e86af0b460212202c40509721022746c6cd1d170ce435f4e8989d60484078812f1d0f122471486fc9d0b138435740858d5a1abc32385490a61020e042800501053a0e02c80829d0301041bd4e7f88de10bc2514e7d893a132a378c7b70de139ee1a186c09cf315141bc4e77829a0acc0e681989ceb14dc0ab46eb867e1aea36cc6d90dd539ce249839c9ce3023410e80b89cdf150c2ca4e6d89be0512735c265063139a612e82c69ccb04dc73280b89ccf01040754e65802e0422731c0d3021939861ae838108ae0dfa3cec7bb0f39397e2a9804306f91d0e3bc87429cbb04dc083801701711c163de87049cb7191c3424e2b81aa0c62386c03f051603aa36dc6db0e191be671586f89cb3136c1f484590839395e0ae80209c8f391c37c46e38df21b8c3bd84f49cab066c2b785730d81394e2b981989ca305340cd4e4f81b2041a726c0d3020d392e3088e49816e08b2723c7cd0ef5391605b8e4383d208b2720c6790cfe14c271fce2d09e938f630886be9c7705342ba819a9c73050449a4e378d861b2c5724e359c6a1b143648b0c9c6b2c243618b0a8dd31e84374479b8f5a1e6a719c6470cc51c8626d841c8dc31b843904e318f7a1cfa717c57503311da63e687689c5b1f043be4e2b8f9a1efa3b7c7850edd38a636e876c9c4f1d0c3bc870a9c4b13842114e238e7e1ef43c74e218d2a0a6c3474e1f848228b270ec65706461a8270dc5a30bc1386638f87b70f89385e0f482288f4f15942c9459b83d2176c0af82088b33166428a859a8dbf1b7c3d34e15829e054418c4e1383d2082a708c5dd0d61383e3718723054938366fe83489c17056c103471d8f861c72704c36106c6132a703c46b08f5381623584889c0709ec6ff4e0184ba37fe0f483189bfb1f043994dfb88d2132a6fcc6e30ed212226fbc54f06fd37d638187898f761c3a39cc6e10e711b5e36b87890a2537ce03681e09be3034c01047c18f861f026f7c7311bdb1f3437c46ff8f0a1bfa6f5c12109d20cb409844f987d6106a27bc4f9096a13da6f4c3ef0875) (q (ReplayFast.packedGroup 6 0x5fe1ae8e5e81ef13847084053862e0c541634003869a337c07b80551996014c001819d02fe070467a8cd505663dd2001cb6f00a60164160807b02fe3cb41cf834d19be0d5c2ab864509020e1c3a687790f2a03dc02a8ccb16de014c02c82c11ca633cc3438cf10e921ef439f878b0002000c01b803119ba2fbc29a836d0802144a160c34d19be03dc02a8ccb00a62dbc0e582c119a919161a68cdf01ee013c6158b6f00a6016437681370c8a01ea376c34d19be03dc02a8ccb009e30ac5b7805300b204dc7328181021519160048108869b2dbc0298ce9078e12547924199893e15c415b8e5a80a72dbc648834d00b6191466a811318d23da46488ce916de0f1c0cc805319bd1a36263843e8c8b2dbc1a681cb19d21a3432280f68d1b2dbc674834d039632440298cdf0c8b0f1c041434d9922332c028819919d1020601b83bf010106665b780f719ea0f1c79440f796de05fc66f80f703320e7c1d18ce919ba3c0c67886871e4d066667480f70d1a335478d8c691eae05fc66f855706ae2dbc3768cf30d0e33d46788f0319ba00b40cc8ccb035619143878cef0f761cf43c6836d1e56160c1fa8ced0c263d8a0ccc0f70d1a33545b7817f0d0e33c467a8059029a072c15982fd05f6064c0cc834d04fe15bc7b946ed9eae1a3466a817f19be155c5b7872f199606ac3228f06858305fc7918ce881ef05fc66f8b6f19223c04634811319aa33a407b839f0746337401b8f0319ea140c1a8807d028a015c09e83131dbd03de6488f0118d233a47ab811319aa034466f8b6f0582332c778872f03961d2c67987a109061bb467a850306a20bf414b80f71e2304ac0a24f019e020e7c7964f0199223c0466582c11eae33a2160ccdf058233d2780c68d1e023352346c17f19be155c6748f2f1e221a32780cb6f03961cbc7808cf28d1b3d5c0bf868d0d163dfc6788cf319ea3cf46764f2f9e5e337a739c54b1ce5380619d8e009e7f034c7bd4efb806e01ea778cb6f0e5e33cc0e5805b02fe337c2ab835707163bec2408c9105663dc2397c05b03963d0a160c17f0aae06ac3228cef05823bc238bc72f0e2d3cae0d58f2a9e372dbc019817f00b2034c78d8cf10d0e33cc15b8f3e9eff07047954f2f82fe155c1ab838b09023cba791c68b19e615cc24b82c31e453df61a081449ef70b0c0864f7980663a7a7abcb6f02fe14cc29a8f569eef0fa42104eb580ae01f2322c149042e187475a451399ea33b428985490d4e191433142cd806e0f3c16642c182fe155c1604f7586a20bf27b9c319043a11027b8cb6f1edf0434004807a9ca705341618e529edb13242544f65829a0ad42b981949ebf0fa421d4f43829a3d0a7acc77d0ec71f0c3b14f498ae60ad472d45ad87de177a2cece990996036c239421b8292086c0bd451382fe0d5429a836d0a26160c1fa859d0c2616b467685491e910dbe1aa836e82fb05240be419b80ca0534161819a9e4705fc3468f229e7b152479e4f378aae0e22717c14d1c5d3c5e05780209e1f0524787476d890a130c3b687b70eed3c060bf868719e233d4144835105fd2dbe6748f1716dd38be1598e2e96df2dbc6744eff9e6e1d8a5b7cb6f19be012c0bf83ab0aae0d5c7b681c31dfe332c7808cd51e5e12041c5874d0ef21c547ac8f389e27155c7894f019dfe332c5b78cdf009605fc1d5855706ae070c08a8c911e5e125c2408cf31ebe0e2a77fcb6f1dfe33547808f6519213d0e2b98f429dff2dbc08b8efe9edb05fc2bb81e31e0232440ee8f6516dd3d9e10183189ecb0acc03280c1185604dc72e8e4f1ce2088c18c4f279e4e33ca78bcf171e093d8e2a485a31e931a9c2ef4f478c2239ea795c6230b053bde0338ef69dfb0d7c033849f07391e663de87989cef0fa4265479f8f5a1e7a0bfc17f19d11e9638b872f0f491cae09b810882ff05fc1cf8f2a8abb1f34395831082ff15740bf8063185601740608b6e99d7159c7a3417f8aba33ac66f8efd1cee33a402d8ccb00ae30ac10a80470ac205240eb83d91e9205fc7acc29705fa0d4467a4f579d56337273bc55d16de3d5c02f8e769eaf3244780cf0116dd3c261a88e3c9dfb3bf47844f53833a020a77ec057185601646488cd5022631a405e8efc9e132dbc66a8f0900be30ac08b8c6901763bf278cc5410b4618ac2f1455d99d615745b78f1907923d8c7ab8c9119aa0f247b34f198aba2dbc6758f6519be3d6466a8f6d1922073c6658f191ea601f278cc56100aa0524003800900622fbc05e8c2b026e02e40838ec704220a5c78c874c9edb33a41ec8f679ece01f27b5c14d1c5d3da6019807c9ecf00cc0898c689ecb3d4c7b1c1d701050dfe1ae837e9eb33d4c0414f55806601ea7a9c3d919d13d262b0805506ae3d4c38b4f199e3205fa7a2c4c909413cd6018807a9e3b00c403e455d99d63d6479a855c9ce70d7401e8f448abb337c6748f49018e2fbc0608c2b00e639cc7aa8cd51e3a33cc2ae8ccb029a15a40cb819904460874155c2ab06313c762998f1c9e9333a40638bef018230ac0398e730a663d5466a81cd199615746798f1d9e3a337429d8cf10c8e3d246348111192204dc24b82b702153d8615b82fc84fb09f418c4f5f9e423b2a7aec3e9087d3b2e0a48eca9eb715142ca4e7380e639cc7acc0c717dd39ce7398cdf1e6b3cd46488f5799d23bde2b3835f078a) (ReplayFast.packedGroup 6 0x18cc2ca505f8c0a08a282ec0371fb5416e2b48594a0b337d40bd4f93836e3e4a75ec5a31d79415e38a874d071941561e685968f471d343d1503789d240da829c35f088541461968348a09f03c40974f238aea01a479145c38b86173c298504d86c60d7c251504b89a638343514e1d88be0e3c05b8e1ca0930ca415083490e4a1cd2823c0fb02020082822c4b3094d410e0f7822ca08317342e08530a07f197c3308530a07b148428a8668a077391c27b46e78dce1e1a1cac585072a0f6a7c2c54f1f0a0dfc81cc09f025140de09990359c8e13ca7b6cf6d0885362622d8f5c9ae735cc5dc83a51b1140ce1d083af171540c60c0822aa05f3e1c21e502d891e132a352c4d91f5a1a92815c4e50d5d40a62a88170a04f0e6c221422f8c2208ae117831504551e162688e3f0f0940960f09023a02e0762810c1810595407e364901d8c06404a80dc66f0d7940660c080530451405e2a38170a02b0b8c7e4501386861afa0cac57303294046269873aa01f11bc06f500d80c2064a805cf6b08813fc67f887c4a0130fc40484fa18a923e842f1500789b21a8a802c0d71cbd400e7c384aea00319347d24fff812a101a7fec18104513fee35982c69ff30d342204ff7899e13ba352c5b909b21a927fac4d90f093fce32a86909fe31d9423d4fef831a35127f6c67b0d023fae2e885c50a613fa6191865b0d413f9e3bb87b89fcb15fc6a54fe382b60a327f0c15b03b13f7e12e82909fbb17a46a84fdb8a960dfa7ecc18705893ece26b86911f661a827ebc4c9084138661918e190d4104d619884eb01ea19d409a82a51fab1c9437e4fc389ba3f0a7e9c195056618342204fd18ade06527e1c6cf1f853f3e103854d02dd3f3635382089f97056c1474fc98cb21a427e3c3990a613f1603080209f8717543574e199c3209d27e0c7c10e753efe1498fbd862e08227ddc31504113ee626b86550d413ede3b284769f6b03cc1524fb38dba1f123adc75b0f913ec63e286dd0d293ebe32a8dce9f5b1f1c3ac84069f57081c0f685de9f5306041134ced836600a21e4c3c919d93e8e2a18fa29be3017c6f84fa78ac205ea7d2c0d504d13bf60308efc9f47158c31785948a7711d429d4bef80c22fba7d0c5250cd13e7e01d816c9e47154c0218f229f3b065c7008f4c9f3700fc2a8828b02dd3e6601e837a9f2f0eec1bd4f958a9e0e027c9c53700513e460f983189f1f169c0f94f8d81ae0e1a7c5c5250a2e19a2717c1c71c5d3e262a9804306fd3e1e24684ca9f0b01046fb4f83886a132a787c55b1e1d3e0628084b2850f0a1c0b745f384de3e022f8c5430b2514362f8850d0be53e0629e81589eff0fac2d44f7b84ba0b227bac03d18553dce2b38f71878a165a7b1c575032d3d5e31383a70b053cfe0268df51ca53ce61ea84b2805300a40fc81569e5f014414c817c9e5b15440b74f2b8e8a1b6c0ac4f2980aa15847874f2780ae3c72678c56319e13c9601a807c9e473d340cb816f1c0205b278dc55302dd3c361ea80829e0f154c0b64f038792020a77dc03500f5109602b8efa883f107c26384249e03175c31e4efd844a3bc62b78e5097df08945f74ee5804203e405c4ee188e2193406f4edf866a0d4a767c4f30e5a1df2763c41907013afe2b981969d77048c14a4eb983e214c2754c5a71d2702240f94e8f89da0512746c5630a8218ac2ca4e8187d2106a73cc33f063139d602c807a9ce313743544e658f86141a156c2ad02191bb675086ec9cbf192c1c34e5d824e132a72dc4db083514ee29d836e9cab0cf409e4e53842a05ea71dc0371c6f15141be4e1d8c0a1102708c03719eb017403e4cf384be037a678c62f0b2501fe0e7805b00fd1d861f4841c8e831d843a04cef8a963dda676c05d0f9933a61f6809099bf1cc41a44559809a08542ac817a99bb14d42c14cd58ada0e72665c6ed0e9f3c843a5404f809e1d3a38bc7170dd932462a5837c98d3132421e4c2b8a8a0dfa3a7c6ed0ac2085438bc74f0e2e05ea5f7c56f032d2dbe2ba839c8f9b159c1ce47c3898e10f23dec0d31dc11676704859c8f6f010c76747af80be39723d6c05f1cc91ea60a68e548f43019479f47978d0e3afa0a3c1471ce91e1634b8e8e8813102474647838a8a3aa23bcc6c91c6d04b6090812c8267048409946a58d2e1a920aac14702a905660a3815886e30d541b84135824204d2098c121026104be090812e82ef05240bb438b86ae0e2a0bdc14902f505e60a481788e771a5c70e46a18d2e1a821c6c35707191a8e34b86a28e531cec39447018e761c0237bc73b0ded1b9e39d86e68eef1e143c1475b8f0a1d6a37ac7850de91d363bc874c8eb31ea43ac47538f521d4a372c7a90dc91c7e3db871e8e5b1f0c39647578f861d5a3b9c7cd0ee51c8e3e687228eeb1e843d747618f5a1d822d0c7970b41130e3bb84c28ee71dcc261472d8eea130a188c72d06211eee35385491e191e5629285e08f17016479a474b80aa3ce239fc14b1dc91cbe0a68eb88e1f0d8c75d46ed80aa3b1a322c35d1d01144e1ae8e7888e7018473841f3829e07ca0cbc14d032d06560a6819482e3052c0b8416f829605ba0b6c14b02d9064e0a6819286f70d741bd438186ba0e021cec35f073909a60a88268870f0d8c239437d86ba0df21bcc35d06f10db60328e52869b15c477e42c1867e3a4a159c0691c75))) (q (q (ReplayFast.packedGroup 6 0x3d1a886c2431319441617490af1c064412885c4e302514426378811ca1871a048615107830602c4115510585a23fb417890eca2070fa421d8391071e43042659083068a1b043258684a203132421d50ff8452432c11650fb84ba43ea1f6c3eb07da07ca87ec345028915c673d84cb0ae2192c24c8684a1f70d0c340867b1d73385475c8318a1ef08f412289c09e870cac7a150ed848a0c7c4ee89fd0652383451650cb80c23d327f6c24b048a255a701d0cb21da380c0a24e638c020cfc7f686c09c0743ec319860108be21cc43b83450d82380c7f682fd02b643dc83d8441071e0e4c0cc82ad1cc60a4a87bc0ad016643da701c601068a1b0470190f4a1f7180422f8e3d0c8228d42c890f984722632876d0cb10e621dc22f86010c7a162c2c88585028a0d1487650f385fa056c0ee50cba1960514300845f20c60d1465b86c10c6643e409e8441056e3d841c783930332056c87950f99c2a02b405980b721c20bc40ad90f79daa077403c80212123097c0738f3d05253d0e1948a269c0738542e885c51c06385c0588f432122049c70450f58686390a879c7bd021943be1308318a1d3146428a8684a197180487490cb0b1616442c2863720c643bc0a250f1863238540f68530a1df0d1470a90eda1ae1b040f685310cf60bf2831c36120c543ae0b4820ea1d3117c31f50e79c123b32872c01702194386125823d12d542be85786d521c1438e3258530a1c32b8c71e82411469437e02b907aa15f42bc86c90dd8b560c7c168823d04a2432452d82f106862ae4701832906921ccc3e086a309b24372701c1e91c06081a86ec0a3161142be85790d8a1b702340f950d984a2091450450d7841209ee13d8318a15f08f412890c9215e296a86ac3450d81434e0918292a1a3183c29850c9849609444d650c38cf614c2174ca751522430c17490c8a197117c31e50c7996e0512174d0cb0c060d0c18f8e1705d2431c86942e985d20b6c86850d386920ca412590d194ce06044bb4f7f83da3dfa867c3291c19433639c8348a19709144e750c9847a285a863c7330f823ee454250c589d604ca861ca7504a22a3a860c4571eed42fe051820aa17b02a443350bb8146384a85cc33d063142de07a84eb026142d60ad8cb50525401e2d89006a167058c0f150b183de3ea2857c15b215142b6140820c8bfb048c14645f78bee17f429850ab88be1902854c1e9041117fe1c784a68bf317e42ff85309e270e84789504b863e412a839c4cf08f53d5e2ab8f569f0b153c7c24cef87d233ba82ac4e71c0914f629e9072a09f13ac8274e538a8a4152395c05f0e550ab606c82ac8d33013472945a18d3216825f4c4db17d13e9e02a8fa69fd3135c7f44dd780b235022acc1ab0ab11a2e6eb86870d16354283cc54d20f141de2a790769e0f010c78350a789ca1ab271dc3d11c752dbe0348b6e8e7f010c39f50a58686183c0c28e16a147141423350a18302351284fc3e908b210fa84ec4db08ca141a7c2c37909c63e1284dc341016e04f284cc43b0996425e2b88499073933be677841ca123424429882611bfd425612f8c96a12306142ff8e16a11f1b2c74550898daa38f272ac1031ca941f626d84590a0d3a1e74381309f8b10fc26385069f7b13ac07881309f530cec7d44e89868a1af265bc6011d2932d618b815b0411325e114822d010e3f12612cfbd051d28b618f8fb890c728b419c834310c64224562907d0c02118431f4a2d86724224562834314592fa61f48459084128b6364907c90cf03bc09648638672422456284df06724224562834310c6118483e486386860ce41a2891f067e2a540778be9145a42448448ac520fa219c43186c91dda141c24984970cf219fc6f4853120822b042a48cb715912fa651690910672423c55f9089158a0cfc54a8345123e219c4318343088a113456386c91dda141c24984970cf219fc77384411bd214c48208ac1000a17442a48ac901de278c76b8655012a2fa2516c339211e2afc8448ac5068628b41a2891f01520cfc54a8327158613ac07a81330dfa38a4612844d158e1b24776866f091211ac5604c25867242447448345123e0d0c51680a915860cfc54a80f521122b140858c25196a41f410b86c9192e3bb4849c0611da93a261a28339123e0d0c51680a915860cfc54a80f521122b14282850102161ae43378c271d1210ac6fd509186720d0c8484cb78caa32da847c33921122b141a1834507d2136c22c908f1fb61d8484190918c0241f2841d083087d423e22c84db07d20d0c1a28007000a02e421f86670d6e33548178506a11b01047ed508b8bba3a12844c34506723a3a843c6e30265421622d8f76a1073b64031843aa1030a340738ecca0ff056c0f1507da0fa08f41208ac6a0fb29041288a2ca0f70d1409e5079807608140b844158816105426542a9838e3d0a153c2a906160a9a83bc041070141d602c8e629e171524785507384e20562838ce3120d93cae22b86669c4f14fc713453b8a7e00bc29d471780aa1c5a713c02f1c4d14ee29d82711e5541be017853f02ad3b2600a8ec89d47060c1134e279d46389c0ab47178ac21c5a0a3cdf5028d3b1e2a5803d1d8d41b629a8ea29c7f38fc351506b807641aa830c54120c141ae2a6820502d941a66fa8156a0cf37bc1a44f6380d23d8a832c5610719418e1af843aa0c3) (ReplayFast.packedGroup 6 0x5ac8ba85ad0daa380c0ad887310ee450489c91b103ba161c2c6862f0c6614c486a820f0c8e048c85a51b1958a01f40198031006e442c1078acf15ae12cc31a844706ce35c28a0c31704be45028d6c44d080d45d62d6917506a208e4127915314b546ae74b8318a2eb0bd44b5835105ea454c8df5121970e067c5bc50f98de2046a840c201063116b60b585ad10ee21cc87c88ff02b6448412e8187051a03a484051218b5a05140b585ad21f223fc0ad9175224143e62d690f902b607640a29175a2ea05ac439887722fa42060ad9080a1f305ac2d688ffa1f228d22f8d129027916b68dc88ff02b616b412e8187051a4684091812501ce439c70545ad82b60d4c15991ad03c615a4728806123623f2c14691ab2272048c10786330bbe17c422b85aca363056c8d681e3062e32d470586330146048c7858294a35b056c0a6805b22ea39442919081a32a382c18b9080a27b3abc34e512183c615a48908e5091ff44f48dc8353235a23fc12e91b112d601cc2df831908e60bb459d80bd165546c68d88352a387131c22148ff832601948d8896b144e23fc03982dd01de2d728d2c6370c5e11028d1c24f14b544860309120a27b46e48d1825d234a46e48d1825d00ca03e40cb85210a46145418c8ecd02ce44f28e0c3e9088546fe1208239135946b602d91aca3730d4c8dc815b03b2076c8ba815b23823f2c14685430246039c705820f0cc6053c0f586330a4214ac8df51c1a2ea054418b825f196a382c2a086330146025c2ef85270a3e46fe01080770b2546f602c81068b5b10f433385aca3770bb408e51b986a646c44b5824f0d96296a8dbc5650d8146d674b8ed9041546ce7d98a4ea363090411c86cb135946be1c7843aa35b3d5479a807b02ce0a3418b8206a2eb056c019803122e946ae0b48543051d46a602b807b234f001c05c51a5859215cc0cb80610279468e0c9900d224146860b380e90519465604e9194a33f01d4562519d80b204328cdc05f1d2d30960b48c24a2fb01648be4f6f80b23dba8ccc0090219465e0c78228a32b048c04b91050519462e0f48183218a45067058097228143761898315051a43260918e0a9dab078c0ed805b1da93f660ed8ef180b63bc274ec0ff1fb12bf639186ee82d70d1c8c5816b04a22c7a304c3430c1105ae57e81e9231605ac864815b21ba08220b5c26b02d62bf40f4918b2192056c1048e0b0146027474e85410bbe149c29485a3212a464e1a18dfea193462c86451919dea39d28c7c1e90b7546361a08dfea3172bf48c4c1e9230f05142ddc3410b75461604e820695fb2bf411e8a5ca307040c164518181de0a928bfc601215545d67058f43862e0a3257ec26b02d643847a182f102b6097414680e1063e2bf43e286f1047a28fc175916780ea047a57ec2f104ba3f2c32986a10d3e136426b85ab15fa028c8b34f4385d63d0c18f83490e661f0411e9174a2fb015c09e517b867e1a0c7245179867e454a7b6c0651ed945de05184e31eed45d65168a4ea2e731a4251517186520b641a4516f868a448a8b6c317052545ae18f86a0a2d31a0c3604e498c021b022dfc5fd063116ee3028e488a1316fc28485baa2cf056c10751658c1e39ea304c60f0c1242ba8b1c3e9084643047c4516183e24442880d1010945440e22b9102a2bf0e3c1ee40859c1202128aecf4721fe15cc114515b82c20a328acc1610529455e1a1860f045215cc86a51278cde3d1a891d127224643528aac6a70529454e30086be9d0b174c742505980a241628a8c6012105453e1c78440a29b0e5c253509586260c5c84a514b8c06116c89a51478c0a451a8a4cf89098a13242115147816e36228a2c1512209450e07682c8a2271844889513983da0c62885c0a3221544a60599128a24b015c0ec50999b120fa40599098a22b0ccc0994f17816a3c5a862c25f1bfd02ae05880aa9f6719547d94ee184be039c1488ee10cc540e607490389fa702a419990c48e5340347e942e98e521f2a0b5c14502d60ba40cc911522720bac89290eca27f37a422080ad03e544961a2860121aa117c831913f224a0c6470a81ed0c02117c8a186471f9643828a1cfeb225e14c28a0c09d004144fe1a28e150c02435489f91258b0a449289fc261062e117c83186851fd60e3c1048de902d214c289ec663051d17f60ff85fca24b0d1489290e0a27701940cb51398c02051486a845f20c643dc22f833f04ba385418c8e6303da44bc86151378cc60a42722c0e701d200820b5d1150686180c0b58e44a26b0fa42718571087539160a282eb1c8a43b2899c317045105ae88a819905d2117c301816b028944c619682eb20ce3ef20b5d0631e8e09741a180b7213610fc16180ff01f20fc411890fb029e0084074816b051944be2c5863ca25b0c5c1408206a2570e1c2655129815a0082893c19b0f52018483d512582b6076c0f180770f51445688a911ca2473bf43d4912180ca04f288fc0f302354476128823d14b53ae618b8eb8a2370c5c14740ab8156008288ad11521b1414e1b09052a2332acc0788918917b22f44608530a22f16cc4fb51158c220514889c3431c8944461f785a8a20b097c01050af9bfe3854130853083330ba48578e03220a0664156c9eb046a28d20ccc45f028a180c86a80b71c3a426c220822b00ce06641568f610f42071c149510f8c8e)) (q (ReplayFast.packedGroup 6 0x8aa4c6ce3d0321147e292851f0d091de637886fc81f31de407c8e40902b00840f7831881f309740c8816b131a09147f68145103220548508e8701f1263612e89eb10ee21cc121898d21423a1c0a280f99d3a04dc07c90b100413906720877902d6436686c89eb04922b8a720ce41062e1de48c381909ff715cc3424fef941609145724e419c821de40c886031c2a0c640f781451fde0a4407480e7024a3824055802120f601941154fef8322180c86a831903de38543238e330a3614548ec868501d2039c82380ab02793df643b8245103139063bc8f7d0321087e359821e9a8b07bc804477983220cdc3bc825d06a605ac6a28291051e03a4073814b06960c640f78e41004206347fd89fc9c83206412488c09a8b1de412e8191066e0d4c6a2877903220cdc0b58fef221e09747a390fb23b203a4720510f829e05341144fef8a56146c3314e4184ba26b407391d902da198c0c08647058d27f60c68fef00be08aa4d6cf1723d51de60c8833706a605ac4d68a0b0ef2092458f4779868e1de24d6c1910c220d2c0c88337221e27f44d6831704c238547208249032223048ac4e41a2ba06424d6c13f03220cdc1a5910f13fa385479d8291051e04944d68163224a39ec7048e40935b05ac4d649fd83220cdc09f816b0c22277416f88eb01de27f432a8ca31aa2042c24b86c0a21f0644308834b221e064473d866f23e60c9416f8fb304922c4a892c10b224a47ce1248ab8a24b12b412482df128a03bc64f510f83220cdc09f816b11d6277407782df0662443c12a8317045a08a40538173025a3f54150510f82d6064419b834b221e26b440c8e150632198c0f78e8723b21544073802103064494115416d851a47640b651f1a1de08a40c285308bc315342f05159a3e20c5c12f822d1e2e03a48ac51f19d0e3cec148828f01ce058c78b8531030a08aa6a2c6b30632087e10f82c6843b08746a250d18c16434207fc0ff01f200828f7c0b7213647b67c78065044d47ae1159043031a00828f4c0b72136410c82349ada3d2255c12489aca3d3090c1278a089f1f08b4113856f1e9902360468f8ea3cf0d1436091dba0f6127c22050c989ca40ac86485a31d2906460b591db032143de83d84410f7a0e3c87b51e5a3c603a40188128a3c742d403e503989c640e284cd09921a9456e2c890aa855b3d5479a812883230ab40b5814505ea06427dac6751f69438623784ca9d0f03a48ad42ad82d60ab474390e0a1f343e437e50e182d6270415690e08dff1b2c0a242ad82d61bfc36582aca3c3194c0708e069f8f10fc22083ef1f8d225e44b889b0041477e70484e3113547768ec8f9f0519476e09f82aca3b30a342a882908dff05ac37f82aca3af117c25951d587e2110a87bc06702193a7619e8e9ca173097485c42ada1ee0ab237fc33906a50c4637f8310a3a70c947dc51d183b6078c02d8e5087db0fb418c51c989c2174c35851c580be041a8dcc2ed00e6047a8dbc05700f5460e12e9182a1c3092452d50af8de20462852c33922a53a1e120823514110d2e19c86cb06a5080619c820083772dec5b481bb1705080636591528323064411a823912ad06464b58243138105ae0b5820109ca064435885d90b923a1c1a190a51c1242ba13fd11d21c10646100815b069605ac74390a90d4e06447be827e832305ac100815b1d0e42a42e485d503d2081c330865f069646dc0a283411c2a064412888c0a36f21dc43990a50a613a1e743911d1d0e0d2c870ca3504822b8a7ddc563236d3a1e0b585fd8baa1b0c81545bf89d63a1a142c60723890a0e07f80f921cd0806100834b1f76380417e42019f760d2c0b585fd028a37fc70a84e504020a1414181291c12064627285bf0b9207a48e690c50156465481f8191044d17f67dd834b1ef916fe2fe85bf21bb0c5c14182088bfb083c1458128840313943588201062e17f48dc82948bfb0a042fe42018632080414750c99d123a542b580849f770d2c47fd0e111fd17f61028128869705ac1a582f51f760d4c0ad85fd0d4e446c86482948bfb0d2c17a815b196a08242fe820e9f77056c17a90dc9ecf3eec1a9434ba3920d440b591c9069609fe27290a720560a2413f8f670251473e36885d5205544860399120a39305ac8e48337239547360b39184a3971b1c1a951c982d647248e586d1237e25aa8e5d1c902d625ac81585d5237d47260b591c906a61b448c551c982d60d3c81585d523154716306903ea34719842ec86aaa31708e48d1517589ae1a72888c097012143f60df81c3035234120b5c16b067243f27cec3f708ed16b67f591110a6105ae0b585ad238a45d40a2887310ee462c7ce51c58b5a471471e51c780e62f2c0db8b78a38b0d448ba814d0b5a07a41a991c502b6382c0c18209232a028c28d85270d96177a8e2c5ad1c0216b48ba81e921ff18447a3857321fd46e609182069f3b07a48ab8e011f3a432c032907aa3630e8c5d351758b5a45063088e169ecb10e42534e03970e06ac5e546bb84ba0b122d6c5ad1c061aec0a2816b0b5a380c7b282f122dd3d9647f86bb85ea0bbc7b28fd106a21aea86fc0750239380e70191750289380e0b59175146a08e40b59175131a380c51a824122a62b8a701c15b22ea1b5470190b503ba161c2c6862f0c66435465a820f2272048c7648647052542d602c90de9c07) (ReplayFast.packedGroup 6 0xc4412e83190c02435433d8e150d861b2c1de88070bce0b444f784f90a2f3d2483d44f9826e436c89485171dc10ef61a2825d0632180486a86810cf63854271845b1b12382484c913f21b6170c27c83bd0c793d2607f83f1088610fc22f834c93df03a44ead1d9226d179e30090d50cde27ba28fc4e709090c4630090d5068a385436184ed062207c405b909b20a63d2416890e520ea43a428f800f0322179c25686c30d960b7c5508a9713aa02542dc8c129e93180418880b720a6426c0f883451c2a43542768f4921ca41d400781910d1a12b405dcc39171e02ec5fd50e5a13602dc30090d500120014074810d1c3a127c2218441098e18dc09491e5233e00ec0f14f498c020c4405b905321360d1470a90d50d960bf411681ef0c76441c15490e523d200847a487bca1cb18043658311016e0bf486a863b220e0aa41a2822d062e426c337800901d20434149849f0ca61104869c4451fcf3f9c3484311868a385430090d506220fa4271845b0876132c70490990722192c2e191028623180486a866f0d960c4416f89ef8d861b2c8698a39046a27ba869d0d313ca279c2258ff31fcf3f9c27b50d3864a434c7d98a30a1a708d47d989e6a17b26dc1928a38a0eb127c8ea9046801f003c872468d8c02478c83a845f0d1a04a2352c5b9064a1a92403c829046a201a7eac52b0a461a12188ca1d046a2752151d2670279084e1098e3d21a509fe8008318842744949308e3d04fe3a2c19c83530c0e183470a86bd05a20bd4337926b0426090450b8a5d064646ca109ca5b128a2ae4547831104260cbc85e82571faa0a8a188ca5b128a2c7c55c8a8f065e048434b8323062242f2892c33f23f2497a88cd125223149ae2728084a4770cc491d4e1b8a82386a90fc2df02392c5690f8b151521487e32b921ea45f11cc15d4ec9a45e3b2429851a780ae469c03e52698a9a05c239fc73f02e2153420d5267a4aa0c62932c0bb1821498e92c91c4a30b05748c25261827e497e71e827ea4bb0d1470a90c899970e7c665525b856e0be292ac2bd24a9496600b80110171438e70490e309953b26764801b0171495e2168e8aa4ab0364929c64d04d145661989158a3d703bc8f552518ef204b2927c0651c9d49360d28bb8a47316cc91c524b816e0512924c31b04e9491e01f8206a48b0d1c0a25243863e1a8a920c46d099548fe8058f1ca47b038c703523b8dfa1c948c052398cae1a7a85fc5d7217d460612b82d5230148de1ea8f688623095c18851d18a2a15348e8514ba29610fa91ac007002e03aa88bc09d02510ba61748b0b141616d458f42e985d216c488b42e985d2282290dc15d243519a62a78668a467057c0ed523180c23b62917c019002602e2916c33f243a181c360522b8cea1a42914c5c90bb2430a913c611242d489616a82a4a44712b424b9200a44316ac107521f8caa2a1290ec53121861834360521b8142081a90cc64f08de09a2169c2d323310b1e13282c6a42f060419d8e16a42b0f0c03e521388e21942824c2572091484690680cb019a2cca907cc4d01822efa906cc11018e2efa824c2d32091482e1338318a413196c26b80e31c312c5632c8b14a40f0e3c1f152058646401a901c14b029a076a900c431027947fe0ae80a1041d47f61718348a053076c81481e0a2d30cfc8b451fb866a47e61798352a3ef196413a51f5807607628f9c4e10ba642128f8c6c3196d08a63088228a3df06047d4822b043f0c5c10f422184423ea2899c12f01da408485086b3226547ae19887231bda0a840968173014e089a110c31721410236110808c83ef07dc2ae5029806a40a28eec54702dd43d630890f4a3931b2c71e51bf8a8e083a37cc6f90e75467e84d836d0c7546661948348a2830cdc0f49140a16f0cc485b518b8f7e1cea8a0d0ff228145ce1a091ee9e37010c78d515981ea13ac1528fd5026144d62a18664a1db0cdc1a950d98012004403d4f2d8416082401d8f2ca1a746fc8c5896a9d7306dc0da8b909c9719bc152416b97f22e3405d8c3681f305ac87680f921b126361a08e4a902b42d40ef4191a016466405240f99d72263407c819121da05141a08e1509ca05ac8ac91c90d6217342e0862d220e434c8b9812901d2039c40a852b226945ce0918160a1a70d0418b825f045a47c400690d282c30c6414981ef02c202928acd0ed01f2064475c814509ca197c3309134a1f71394704834104ba3cec70a8661207e43ec30790d4a297110c1c78466a26b38242dd4eb9a1da47aa2d2c5a5088516ee1a085bb0c76061475c50ed83223fbc07c50d39c1202aa858c12323b9402e007800501493fbe3638e3c8b0b117c2c2839107bd2b3e77a8e9e8e4f184489a42e98b722c220f8c0b721360fa43088f47087e470422b834c83330e3c8b940f982d603e40cc82ef05e245620ccc16b21623fbc0f880f9216209ac0cc919f05a205ac87641f1a16205ac7f790b1028a03e40f886d505a2064430190d50cde05ac8a5909b0c7603b40b982e9048a277415387270dea0472174c9eb153a2b3c15382e91fe918ee05b900a83e303e485882fd028a06440b590d9016e451c2dd860504560c5c0f881cb039a071c5a4863b017a179c599854921a547ae0b59158a30f039c80751599fda443688689eaa24b03cc077893ea16303e41a8898ca01718141154e41a016)))) (q (q (ReplayFast.packedGroup 6 0x35e2426c0f910990abe300843a85570abc15552918a6e160a947c3250b66134c351528d806e37da2c0c5810afa23620abc53902ad3d5e29b81b71ead055e0fd81b302ad39862a98e60a517016c03d528981a61caa143c03f050d3d0629a83b11e811d3e3a78ec4a50f159c0f052858ac2067c34c8df520dd3e960e880829c7f07ec0ab44fb89f63e1a224c4490b6238fa140c2811f4949fe22980a924fd4a0e2eb863ea5030c942d98e3ea4ff13a42699086a4fb03bc74882d521f149ee0e48f34a4f3366c5e483a51afd3b162b08ec4a4ef376423a8c8695d7113c2258aea851f0a3c1a95275800636fc1378d489dff133c2738eff1c0d45ae0778331198d425626f81289fef1ed48b543f78caa136434b846b09ce3fdc3bd877d0ec61f0423b86a10d3a0c1c1fb877284c3098486890948f731b44742476f8ede1ee2939c60d087549c618d91fc9fe33fa432d8ff0a4273d2c7405161899e134c4d2453d805614f26a2c0af1a89099e13392128c17182c8b0526f804a000a64bd10f192d3b9602f8ee49c7f134c71f526d9c8a45141494f1f9e0a3c7a612c5431849499e5cf83ad1781498619286a08bcf02a42f3525f865a3ef28fcc0651a8144560549114a3d3030405e80c5165947960918312a3ab41dc88d4b29819a032c5944ccf80ce0e725edcccf09e90c4e1898b41018e2f6a8d9c36d094134660de81a31a31266626884cf13312c06580919f019a2d022d6c53103da16b28cfcb01188d440e5cf91031781347e68f8bc103562e02597c51507390c4e05e80c1165d0a3e189828ea32b0acc72a8b6e8d4b02543525187802e0024052516d833e06d45bf51078296441a89fc4e50d6144de1ef835d06e614c2895c7b707bd44961d88d70a1fb43f46bd83a51b21448e5db8cb302223202883c14f0411441687e8b9f22070e8c5d450fd87560ec46b5506d89a2133c5654a4589a2133c52240df9c8a451406f4e23976e32cc08a8d3e99bb3374711906ca1ef031c5fd50e5a1ca2edc0638c0ea1cf150c2a3828ea1cb03340658b2e9a3f06a40e18d1ea1b7134c2678adaa1a72cac0658b8ca16b1b7434947f38fe609143fb5091a07e1ac25bdd0fd212206ac0e08b7aa12343f45c181a71721106e270841a84bf097c130912aa0eb4514148828f02963912831c4e30835414e0cd84a09d7f052c75f504d89d21b8c09747ff848a08f43ff503584ba0cfc1624ff989d240d4097472980c21ca27f3c007000a02e27f0c44b157d3f565168a449d7f05340ec45858b0a394273cc333145d391e6c38da707562eda394c7291d7e0cfc3604d058a960de23d1c31305250b1e19f867b058d17b63d185ec999f391c0984cc789d240d409841c584ba39e20ddc4e709e506be66781af198e06940de81ba835f333c0e281af0375331e5b581b1198d333e6678d05034206e40dd4d059a0a068c5c84ccf99b2333c0d68b7299ef33dc7ea81a5037a2e027eacb710362333267bccf71782068c68f4f6f8a9e198a7b0c39d0a420e1a7a4c6551d493cf624c8f829477134c268893689f313e451d4ee189a613445694aed889e2bb2706ce15220a0c62580c0c1018a2eda51dca3b047208d44a74a3b936e090c4b049ef8a42145433148298bae116c8bb4807898e10ea3deca2d063e38322ddc23d0b751bfe274832d210d1a3629290db21dd179e19990368b77113c2258a3a8a2f134c26884cf1601037e0948021098a037a0b0c4ed02c21bfa154c4c9088505860b082a90a2e179c36186cb0f7a16ec30090d5068a3854829907b20ea3dbc85a868d02b646522ddc3452226448c7f0860121aa0d1470a905320f641d488984ed095a19bc2dd880705be0bb44bd4807987203045c745bb85d616ea3fcc2910c8e27523dec1610552145c2f383450c02435470a86c309da04dc3de880720c6475c82647bda1d23b847ea91288bcf0d1488991230c02435436582fd02b6179c83d87bd03ba478c22f90f71e7a18f23dec6370b223fe22f3c15b068a385430090d50d961fe40ee86371f7618cc2f39063196a192c89480e70c8e1ef406f47f9868a385430090d523c6075c22f90630c7a42448944517855205841a28e150c024354361825d0cf6145c18c80b30ff2252c4ea47f9868a38540b0825d0c02435433d8681063244e415485170166444c33786c30d960b44178894b0b76097430087f91cc614c40b482930ca6150c869863c8ff320a411c87f89297039c09290e68b7708f41258967077a25ba188c77709ed0aa60b0860121aa03a40b3809d040e0c5c1498f3d041d05861a28e150c0243543658311016e426c829816120ea145c87482a90c0202dc829909b21aa0d1431d919f045a1e842dd83170c8e0a42154d09b1ec216ec31d910704c2191c15487a1052505863008311016e426c0f890d5068a1b0c3658009000a03a44a5810d21ca127c1688f610886110411684c7088a0c5c09481610ca643543378fe69297097433d82b713dd145e30090d520a6145a27cc245047a092c4a5431186220bac27c4807a252097c8c345e7868a3854300863720c644a407385e689f3180486a866f09f20c422f3c6c30c02163431985310cc60fbc8b685a889f31b0c11e8245138a26f41dec31f1f650c461a28e150c024354361831104ba19ec18c83bd016e426c0f79053056e27bc07f43bd868a) (q (ReplayFast.packedGroup 6 0x17478e4527892a12ba291c45907d2184473d8727213e10ec3408683016a0e7228dc2e110851046300909887ff00341058209010e395a1fdc3390d810d862f2854b08390d7e17382eb12e50d2e76386690d610abe006854d1d7909d60048ef2802b005413a8c0f07f6301213ac3ff080235c200acda918260ff46be400d8faa0054276800d0289006e22984f6801b00341a582af00363a5200fc33f0d7d006e42c8015827e0d7c1a58275102207a476983370ffa148c00f80150a56006c7a383191c124abc9178269082232d47a6435f8696149c291851b06be0d842958ec908851046293851b0822177a1b1c33506c5208e1778e68903f0ce48e54811866e385a404c6c71d151fc6188928e86c70bbc7bd4275a55e207c00683630fe2111413a84f70efa1f0422f88091122474c4434363903e09d400687f1088a13dc3be87c1105e208c40488110caa0d8c752482f903e00343f8844509ee1df43e0882f04922322417d28f064a3ee4456482d86a2078a406c4d309e51ff640f82af00191fc61af834b06c210ea1b1c45706c51fb61d383b317351f8e8b680028fbf135c23580e31fe10d2e1a587d5903e003237fc1b5033e06dc5c1452f99f606ac669435d82e2078a1a5c2af06961fb400686ff06b90d8e40688c9104616d4451435d86ba04fc3ef881f001a382428d852b255e198c3fe861106ba0d7c00f801506c61f8c35984ad0952041c076852f09ee1df43e087d5107a1fc4054904c8fab3ee47f4812506024aac66387d48fc7382440f800d0ffa4abc19c86bd0cde12b416084970fc621848b587f08fc714bc28d852b0cc613dc3bf81250dba19543488c8f02263312297c82f0fc50d7640f885906ba051440f87df1d120d14911435d8036207c42c835d1af214bc28d852b1c1243243318dbf0c220494437847519051fb63ef84fd1c111f7e43b813f103e00343f684450a360d7c00f80150a560d8c308834b255e1ff433187df09d213d43bd8ded105e20b442692a0905b1114293851b0bbe207c006886b105a22dc1fb889e90d722ec7e9883c905b207c006927f105a3eba417c8ad10d620ba43bc81f0a3614ac1ae88590c22382495781250cc635fc93b886e90d749fc4584859a55e1b523f6c81f0fda0d2c95788590daa36c23f6c13f00351f7e293851b0bbe1fb43ef87f10fc616c47d74859903e003437fc4530dfd213694d84a2908b045c631482d905a16c441e4843a4be37bc828481989a645aa3fec4cd1c111bfe225889e80370d7c00a836100363ab421d466b88a62baa277c3ab17390dae0788cc6855f4abc1a5866b055e13ba13ac39f04e90abe276835f06c20d8c157860108864a640b08137096643f4251889111122112157c7fd06d60d7c1b0860108860abc05384450dfd1ff61b5835f002a0d8400d87f10c02110c0b080b90faa3d1c17186570cde3fda277d01d06be00541b0801b09dd12e625c83488fb705848a947918d8645e2277c601088632dc05c436b86d60d7c00a83610036180422182af211e116c43584d10f2202e43ed8e3d09d21b0c0b084ef1102210c3f4cfc10ef91e46300908f055e116c43584d106d632dc36181611102210c188873a8e371b747f947198b2201f2335c4d309a2228a332c0e324f90dae22282ae8697138c70442af86be0d84157400da55e00344264275896643f20fbc11f0de21cd41a4400d801a07da129c0eb025100360068877118a22f4958836106ba094c26684d91136175c953425385c6195c18f873b1c321f2c18590cc83ef3df4006c51b001a04fc426826b04a620640b8836b03ee0d2c45e41f78fd20484462832304d61a5c958851b003e005429582d105e6199442c81070cae095c19880ef04ea32540fb871a86d7090c3fe4253909a230445e884d027e0d1c0ce81f504d61fa446286132562146c1af801f002a0034295835d003622a433580eb0cb6442c63e8c79112e0d9c1b5888b0b2232242ab85830f221c641298211015202e461148c1802a00343fe807b00e609ac46292b10a36007c006852b115219ac075865b16b122f646092b504261b1c426826b2562149c28d852b0cca231432b91df0bbe22f464681251c11477e1fa91dea56b094443b52b39bfa4142958c8a901c6213276fc2ef1dbd456618f913085af095c16b867522b1334666881a916ed4abe2728e08a55b32d47e5486f905e08f443752ab84ba0bbc14852a9863e45c2953c0a3084522262698889110e1df43e08fe8911306ec44452a581da044409e80a7019d4a8e26f8506a53f0c74898529d89ba1b142834eb388ba0f6a40fc4df1c112036406889f0b72207a406c5b10b66203271fc3371d6514e629c8e3ea4f307ec83751ef83f64a12882c48317cd440e19f91eea1fb00341cf801500fa4a7c1ae835f220643f4882835d06be440c94e90fca20b18dc93c5103a53e4414951863722054a8e1ae835f24f1440e1af835d220522f629385230a3614ac45e889b0b622312882c35d06be441494e8bc0a5430d7c1b184a0a53f0d7c1ae929f173e2ea41d08bb6a53f0d7c1ae929f07520ebc6b5529f86be0d746b883a51b0d2f6e274833117b54a761cf85230a36164a8d8c3b123613f8e12e8fe2a4ff0ccc93f522584ae489294dc683020d4a661af836108be0aba94bc4bd09e94a563be84f686230c443e452938a06) (ReplayFast.packedGroup 6 0x382435e4219825613b40a2899922c21ee426789a31bde09244a9419f867202120a7c2650ca1053622784531329021636380851011052e07b85dd0146442c7cd820e82771b0c742410783d242fa00ec4b909e500663628c88801731ac00540138432316c10a8d2880170f6c883819f07b6006470a8327003a052c2d5814d0016004c2ea85d7047a20e4415831f09b21a8c12587cb0fea1ce41a482d10e32076200ec23d106900660cf83db0a5214740a7813b0146177c70a88250026007400c833f1c4a214408387d7028a03bc05486c91851053e1ed814f0296081a0cfc3db0a52147409d9107029e052c10380a31c1a177a0a8c19f036e349209dcc6b1c4a054200cc013003204ec05c47f382c203e20a8c15102890f6e1ed8c6b0fe6092c121880282a31fdc7e18151203e1ffa3fbce1506861fda2ffc4ab0bfd21ee1c78c788fef054411e8347106905460a1815116d6385443d8241068620920a8c14f0296050c103880302a2090c3fb4b6b8d9e2daa0d2cb7d034a2eaa751d1090efd39ee7b290d4916f0bc445b4e578d9232da722c31f219e1a826ffc31f05c64acc39d4cd98d924272668ce2d03751abe357830b241121ce2c8917e904313a4748480f979232fc0888c86900313a4406452d8a06429a1edccd119b237fc0a883db051214b41228801101e2bac410881b8d8a429a296cc6b1c890f6e1ed8e1502a231ac005801909ca04a405287ff10360d0474286cf02890f6e0a88cd9048a20044108aeb101d09f61ee81d707b505466688dff19b231ac4288e5710e6054413e81410fad09f607082d1029e0cc4077811b0dde37b409680a9104a0d0c13e415198d6395c439814118d614742968151029639b409482930cc631ac3628b6b1035395e2768e45828a38961a28e149bff33646688c6b05f133667128c6b1006336419d8e4499b331ac4018cd91bfe391611a88249c4b31ac3ff881b067637fa706c3431bff05340a7905e99b331ac40d4cd19d7e480c635800b002601f42c8881a993b1394094481b903621ec124880298d70ce470a42198432085c61841b5836a334238cc719240506d60da819f1709206e12282511035318612b920897b310b425346af8d5e3fa25b5c00b00323f0c74280a48dd7118c28346af8f961ce493845a98d063d1a18ac5c10d7e0c5435784c70b510abe44386ea845b0cec0f4822d0632098c13282af012e02740104b298c061b0245bc1811cd109868f48b29167e031c5ec4205840a2d7c64e811718c108161028b51022a31aa102c11302222e320e1c8b703860cdc1a9826116d608148aa4b6b866e09846ff90dd227d098645b83371bfe38540f48b6b041205a401d826096d7070c45b8205052a152419b81e921de198a45bce01066e37fc0f48e0b040e059c5b588b7015e3e3a5b5c1e9040e0cdc709854d21de385444b8ed300c220420e1c1e9066e048c8968318836706cc0e181c1037e2dca0e1c1b319b2070c5b541b383663ae264bc22d221e02aa55ec38f1e55277e833813090b71a5c26b872c81b303647068a9f10b608f4122824b1452277c4c08c97157a38340a24c9783d2081c0ae8d45016e0d0411682af2416325a06ccabd1c1a03640a24139889e13da06cce0d153e216c7128139026e08f4122824b1452277c4c081e9012e0274113886b0306043406c83189c4b383454f909b1c892af67068a9f10b6389455e86c51cae3222731c0ed0259395e1a18e45847a28a2712ce0d153e0c7c5578a2d0f961ce40a0891b05d64142706c13f1236050c55c8e2513be13a470686c7157a134c19284f30efa1f047dc8aae9c4b04fc48d8143157213a4706834f0d8e2af426984f30ef61df46f687c1222a1cec5148a6903d243148e68aaf0caa3a942d5820b0c2221da70cc6111da53836706813f123613a470c84f70ef637b488a8e3d1451386642d844508962aa427183e906723a2c3068e3d0d7a181c51490e3046a33bc05189de9c1b050c55c4085810a1af2704c67f0cf214c26f8c4e9222937be1f484e50bba03dc05190c11f0a38926bec38f09450abe0f482271c260abc1034cc783d2025c0579008998b1b3419c86bc992f00844458ea2992b11742834c8fa1f204c2613d1a7184d323622e929c9913137435e80850d7d31f632b82e31fed05f630686070a61009601281a3009241a40be4c7998d23bba611c1a91e1d1d761d384550eba3cda042c56b0d5e168c0424c058b4615b42984b83899e13ca5acc375013e1072575c31f1f7237f495449ad87de181c21f48c9807a3b1c1c0854f0d6100360068df084c3003413048c5801a41d2460c00d24d922f600690f08b5b00342d648bb801a424245bc00d2289037e00680de9163003470648ad801a3912454c00d245103fe00680fe9147003490e489f801a48b244dc00d1359225e00690d0850b00341424891801a3f1a2fbc00d0bed17c600685f09117003478b4889801a44a2055c00d015518260068608910f00348614881801a398a43bc00d192d21be0068fea8bf300342fc486b801a411a430c00d2081170e00685c290b3003481f484d801a3b92421c00d1d99102600684088a6300342984021801a008241ac83504a2209241ec4d71fe120be01b837a8ffb1ff441789cb0b622742417c5b90b662a023feca8313a616d454947d580fa19a601981288a57))) (q (q (ReplayFast.packedGroup 6 0x140c35487eb0afa3ac23eec6a90ea21f72405c6a90ea2202c83e87dc90171aa43a8880b0fbb05043ee480b8a0a1aa40a0840906aa0d5c3f087fb0fde106c3f5857d08a23232354c751103a224c3548751103a22743fd88a11f860914405481d9b121b2440e4d89903a04ac6c48b59a13a0fa422c84db08120d541ab8f87099640bc10a8d6f08da18142fb91a70a8a2d645da4d8988122074257909c911f0fa422c84db1c7a36248a88fe71cb233bc1bf481d8d523cdc6f7824510391aa6309857d111e140428184510d51223e204888e9d633ac41aa8357042a36746b785630f053ac61f484fd0812400a354c35506ae363c6bc8ceb1b6d106e1f4846509b6174c36791f308361aa46fbc03d1bed223e03a84510eaa14141aa83571d611d561aa83571f5d1bde37b87548ea3223c3a84faf976e361c7088d70911f1b24447846125453e7e3228f9921293ac65e48d7f1c22366a653c35506b63fa432d8eb098eb0d541ab807507692e6e01e9094911f223c20484ae911f0fd43a88f9b173610241aa835705d6221403a8447076a1d5437b916701c24252442c88f0ff622125cdc4091f321804364901d08120d541ab8e950d72125c2498ca708c2048c2208c75234e04445cd483b815220ea7cdc6c9103640ac2a485c11f1f3824776475184a210241aa835b06ae22344558f3700ea135440d84470ca60ed423b87630ea12cbe1bd8379000a2cba7bfc3791a0a153c3544f3791561fec4634c8d9b4e361c6758d708cc70d0c00c4409991a198c20481410fde00641a18f369efb0c0c2ea4f37847a1f4241bc83722262072646c663081205043fd87e08cc7050c20481410fb11026331840919191dae275812106b60d6442d876a8cc7198c20484df1929198e331840906aa0d5c36686c910fe231c22e8d9711720e3c6c38d6b089a22841f4821506e628b479b4d9789d6497c37e8e291dc91db618f90508ed71dac772466388121db42758663065a1b246cb82511155365e7be8f5e99bf0bac3de46638d9a0d541ab8871071e21b432a8d6b1b2e153c71986630c923bba3b6c6cd0a0a337c3b68f7f222a413c748882710e216a44294f7f82420d6c1ac86fb10b621b23b6c69702420d6c1ab8359014e02a44138f470c2219bc220909f071e21a443884d90ed9337e34b840902420d6c1ac831f065a08f466f80a705d644c41a487310ee613647bf4cdf865a0c7c0998ded05d6337a7bfcf7f0d66184443d88309eff110484f838f11293df6128823d106e1ef42d482db10b93d7e12888b48dd7136c3754f37a35e1acc7774a2d88da05f2452c3ef1c111fee1aa835b0caa135c7588a2c8a5b092c3fd40f58cea0cc407a85be881312ac20487630a5a2294795c4eb1dca1dc43808019064e3ef2452c4ab08121d8c29684eb1dca1dc4380925f114a3bce0a1886c914b04841ad835910b6050c43f452d86aa0d6c452852d1172215e32a84d708ed14b629684d5112a050c438850321160914409440989561bec3b58409096a3b9445284d71e55102637d84ab06aa0d6c77984eb114a102445c865508ee1d943e28a2d028621c2204c6c5081238f44388831065a006419f80a910ce215a779c76b0df6048477288a51de63cae45c8e9110ae3c5e19f80188a5b0d541ad84770ca614b2779c35506b60d6434b86551f6e130a772c35b06ae03c4243447d88fa12dc23f4025853e0092771c123248e03aa766c15f0b1a078a765c0ab02793b262b384409d7f058436a4ebd84ba3f7c14982f11f3d2c2e0f482630412384c01d802095db2bb4585435f85da0d7a75ccfe9107a1f2425d877717051f3603187cc8343068476543d1806e0f446154cd786760bcc80c4ccd8672138400545a588b2199a2d1c0f914f506b60d68b8f0346335a0d6c1a1035a2dc20dccccd0372340a10ac4591ebd06de2d185a482ef08540268176810b06dc0ac400b801602120cfc00b033d0f6e00583da855f002c1574c05801630120bec00b02f938260058e088033002c00c422d801608b21ffc00b07fd0036005800c9183002c46045ad801616b245dc00b11753ab6005913681bf002c06f48ad801622b2712c00b24d522a600588a881ff002c07f47cb80161f2a44fc00b113d225e0058896850b002c1424891801622422fbc00b0bed17c600585f09117002c445488980162222055c00b0155221e00588869103002c440486f801621ba2fcc00b0bf121ae005886a90c3002c43045c38016170a42cc00b10b12136005884c8813002c2044531801614c2010c00b0041386e0b08cb69c2b13a47064d898c023622706c453250132260af90a898f3060c05a822a98db3dac8d94c6b89c21ac2612c1e1006a076a15fc2bf05720c62611c6a71e152dae131900e8f6b134c32b87b50e752d665ac83ab075214046db4b599b3a0ecc2808d8e965307fc15d499980120014086441f841e3c6c20f495398da04445c7421f867e087a0c8c33b0321228e2718b588a370c6c28d489b875a46c2428c05b24f520e60248c22862b1b0c18a48358c56386a415c0331ce920961a18b2890470cd441148038a863b8a3ffc5cb1efd0646887889a801f003c0c8441188b610423fbc34321fd16b62fb85ac8feb0c8491c47d7863641223e5c33f11451c662a091d08bab0b7c7da452985be447a28ec541184912e6198918087b7) (ReplayFast.packedGroup 6 0x23522fac45309a6092427b88e90efa1f0439d85f512151f464a18b1d08a61f4412789aa8fa313a419b84f70ef637b47488ab723f6060417987cfa206029c89947b384021ecc3e887cf10021dec6f68df114ae093c4b447cf867213a4269916b0f260d44400877b0efa37b43e08df10e76295c50a8e0d137e056c51287cf03891e4e0ce835323f61e4a3e8c8fd048225023e7d11b1e86194c09192210d391ece52c824116391eae07080ed05de097414891d91c660d8a3c9c4d312fa200417a877d1f8229923bac4d30fd220023b9c36323f2208a3b8c86f16151dae91d8e908ecf00241c34755838a0bbc443816922351d46363925c8db33ee47168b828cef0e7400883868beb0bd40e145cd85d60072296d0d5087241ea28fc33f0d06142a288c6d90f5513563418362890b181c1ed447985de070a20dc33f0cf61b0218ac5f50629103e341882488130e3c1f484570875100e22b83e9157a132c451846f11110d6e17086ae86b321ac09e435790d617c21aace7b20f50d2604c809f00410c3e2a18541227d0c1e1cd84a28467138c1f48457157a228c8d7805f004205f40438cee82633e0c254401b8262102400d830711861024272819f10ea08cc26a430d8d060d5c8b44233881213940cf88750bfa1b0c80e8817046620ca184c6c3205617042e68f8e860f04c400d8307099a133c184819f10da14b428f4309899e22ba183c3090262006c1aa830d061e21fc175830709d21fbc12888c722f632dc0b0885f109e0ca418d91fd0e661d8c26188ae861f04fc3f7876722d60c3c42f90370b5220ea186c4e5033e0c24186834886af10cc254434986b60d641a487d9024213a4767830f206e02a441385a922d6214a1a4c4e506aa0d6c1ab925d0d8621f422984f70efa1d8c436840308ee11e4434865301c244fc64e84190826103c6b88f871ad10c36175830709d209441a4830d0fd50d2692e86c3048a08f441b430d8bfa1b0c80e87cf04661f42184c131003622e4171887106120bac1288307116a13a4361925d0fc90c26268889502763d7a171c4e5033d006e20483091166006c438830d0ea9006e20488b3061a1f941a2801b05c622d43ed884886131dc4186877106920c243ec848508a61f843a8841a86131444184876a8a231dac34d841b0caa1d8c3d9851105823a243378691027e0b7c4294511881204fc75f88408a1f0d14341918286931dc417182eb0ff6134c34d825106921ccc39a87370f821b743bb924309ee16ac22288471e6e143c30081610cde18e42bb86928a1f180477690d502c21f4a1a4c31f068e1a6c8b88349064e143c341885d0fb620fa287c4090a171af436086010da90b8e26985110a1e142c32b8c7d05c61cec722867704a21f143e487750dba1ddc3c9869509ee092c22785828ee310243b8401b861a1f9400d877d0f824a3c11e8813222620c23b8c0f910960c24453476786b60d6409084e91d9d1cb623780fb01ce33ca201c4d106aa0d6c1ac872d080616ac89f865308ee1d467ac84f68e5b1d5c94a430d89d20c3228fc4cf09a2224a186c12106b20d6c34b84d30e5a1df4406430989ae329a183c35b06b213cc186877b06120c1c3b9413182621d443b387710fce147c436480589a6334439d451f81da03cc405851f09a6224c457852d84a204ec455451f89ce215419e8805108e139c1ad835709e61dec3b4851f0cde14b2405c4e706b60d5c26884f30ef61da428f866f10da2154402833d108e14b67bd82f10a59201618d82e106191f9e098876701e21f82186c35b06b20074186830f1d9d1dc6078813f0fc11dae09f886c8ecf1d441ab835b09ce121c714877f09ee13cc26984d10262224c457813b08a622aa3a8c1310812229a380c4e51192327402090770702152c89f46a98636038c17081f6890b08043f5413182621aa424284090ea21c043f34751827e1d44380c4e70e022e0a3a8c4090ff621d2380c77d0ec6106a242c40906aa0d6c1ab88c30fde139c2678b830ef61df43b48763090a11e433780e31d12213c09f8ebe8d531aa42738481099e1394204835506b60d645c184ad0ef61df43b1847908ee03843298129227e3b1c5918b210ee51aa627284090fce49740cf86c310ea135612888be8987038c3a8413188120d6c1ac81211b2e13ac0788ee50ed61dc4714870102620c3c26184cf09aa21d446188990d8e04ec109440982861d9c20486a910e205043ec876b1e5621fa3b3c6a91de51d5609f87e488370d541ad88568813050c354840906aa0d6c432886d0eaa106c43f84d70caa11dc3b287c50ece21f422388691052498440247678d521024228886488371d54354840910ca111c2288869083621f23aac7550a06202c00286a90eaa21b4204886506aa14043b3887f214e3e1403a8b9d1e3a3da464e480b8d521d54436840910ca0d541ab85010ece21fc8158fdb00ea35a45ce87dd873601f23b3c6a9081221941aa835b09ae19543b384768eab050c3ee86a90eaa14142308e3d10fa090441347678ece1d4c63a47dd82861aa420488650fba21a466c845110f91f760a186a90812111c43247558d52102443280750ea91d4632c847c8d53094420487510d52220c44687dd0a063a1444247dd88121aa444686a908121d4466c88828d5305043ee880b0a0610243548b59095d1aa60a087dd1016)) (q (ReplayFast.packedGroup 6 0x17b476248b585ce2982459c2c105f2359a457cee914f219545384871868a13b439691130a161f6c341835710e20b7c455ca9f048228721abc097013a0d5a438c871068a1f6c31684ed0daa14ec285462d88a6112c568453b8cf23a540be81690d0619bc1a284ed09ee1dfc37886dd0d22194c107854b0a760bf488d82068a771cb40ce862d01da125c86f811b1afe14ec67c462d8be2480407480451b6201e425945c5868a17142e88e0907b618b486a48718e5a0d14051903910e217c2453c2df12f522864278082913b0c5c856489984ba0b3a2e5c5db0b9614c2436c86d00411c368ee8f1b07c108362ee80f70e1a083244ac0c5017a3042210c41d211a1082027cd9b1a46372c0d5804e9127195423d488f990632e40898d4889df35cc44d84ef1ad121a604b8868911b027442f8312910b11bc1318131024a403a441c88908de21fe7c184a284a71314237825290fb399c01983e086830d04765456b81c63ae2211c3e9099611b42378e670846176c2e58531073247042b584a690eb09bc67c4873977e49946264871820204dc435886d908633a2263c10101f6210c2634869813a21aa227c44f1fc1131e07d886b01d6025c09484c7012121960f4918490bf027442ec0331939215e0758021012e327242ac24112c1214e2368650909f02740ae820e909711b477742d386360b4a40bc097102d21261318318908f017490a4841847a284a0bac175054120fe1c783e090770b5463047d19112040443588430fa120de7a18fcd05291f9e0ad8e0b041e1a9c88d47e18022001407546cf822231ca320c113197d002e27083390015035600b80d51f21174e25683128b83303c05e8c468017060c27084e5001513860c184e10fce1184367902b0b8218047768e250aca1902270c7e10fce198c0c1434b8ba644fc74284e108b642141f48e811d3205841a547e783061f9c419d1f10289205e04e80208fcf205c3f348318cb2038c83948278c96036c1c3481d868607a418c91cd196a431487785d9112e325a40bc14522261f82172c07305ca0472409c5d90b9214c2405d25d02891fee178815b04ba07147a18e9d2342252a3fac65901c649223f4c33b1ff91f9e3f487e68c9b385c15dc2bb0c9a3fea3f4c24504922b7a3f3c7e713d11f863f087fb14651f8611e87e08f2b14643ca46e387d23d1c72f84ca8a4713a43718df08557181423082ab0c81060e0c1810d0a462b84128823d163a407c52c4523828604320c1c523030604343fa901f0fd105be88580a30502083428c90ef007e05ba140c0a322160c64140820c8307060c3fa834303d20c643088f470c9a43d470b922f1ff51d9e3b3837e8ff7094452b401b80363d3a36bc01b0dad1fd6086852302821fd411e82eb0f7a29323f4c2510fd11fd6196832b11f91f5e5f48fdb1cb10aae87681e91da620440e685690556432a2d9c5b12359148e0868143021a148c80f85230fae16ca3f7c0cb17bd1f5e5198829046a27a23dac6c9111d17d636491528b6704340c18523159a118449286010d921afc19f810b153603bc16f8cb9194a111c17e88731585148e08685f50f6a2b7c22c85b307d2116426f8ad50fae19543e286dd0a4618447a387270996228c84f866f11161a4406d80dd05a20bb4850898a8b6716ac2d9917713d11f5e22c8ad509ae3fa43518a73064a40e44f480a3221645dc6638e59115a3f6c05a83930b491ed656f8acd0b62113408685f50f6a1f5c56a86550a061f966dd8f0b1b7d1f5e08684df0bea1ed456f8acd089a141c56f8acd0b622b5432a87d39b52308c6d647b58a0a38f2357c50117911a7e28285011afd17d62fa8ade8d0b135c885917701c216ac89e847a8beb0904519418382820436086869f16362b7407c8a8b05c21abc587410d8f5617d43e987e5048a04343da417383d20d04412860322ae0c6470b864d05761a12086c34109a602dc84d9147231e1814076824b0c76410c4aa81730306060408689db001e266406982d91c8a1f5c0948653139a470c4608e2f11891fae19e828302791ed61a28e490fb619bc11e8a1505d61ed23f4c24514091f963e982450fa617d43f291130fcf094450247e584a208f452b47d38f56134c34f85f50fa61f948a3918f159a27a42258ff50b7202543e387c90eb21ddc94b84068fcb134c56f8453222627a4706928f0b6612f43e381f10eb23ffc56647d38d3e28cc3e987e184822b7a3ecc32f24491f4e2fa869f0f560d1472487db0cde1e4c53947ab8bea1a7c57087ab04a22c72141c0ff05061f461f891108f67133c58847ab95c2091411e8a07231e29623c9c2e70f691a7e09f85f5828a17d458d80f9127e2a2c3c9820116321a7c3df87230f56093c4d347ab81f22a2c3088f470cde12e455992170492280a34fc6570646401c3fa869f1606280c2d590ba8f2717d452a820104822c622fac2010f661f442fa879309d2134c8b587ab08a6383427a877d0f823c243ec84e909a6114c27a877d0f8238343e98e01049e1cec4ba47d3849e25523d5c4d313522ad403984f305da1df43bf87c10de21cec08e91b90f562a323c9c4e909a60cdc8b5879306a21f4c2298e0d09ea1dec3be8ded0f821f3c3ecc9db0e76070c53247cf83021f3a3e9c4e909a62ad4279818122061df405387c11ff21cec0769035151917d64a085f5049e) (ReplayFast.packedGroup 6 0x128a0cdc3c300ba0acc5124199831601ac318863714ca13b40f082b323ae110c1548f450336128a0c5c4ed00d601141a78a6508ce06641ea83d3105a078483f815f08ce0e3c3d48065031625ec25486b31c120fbc8a5419989da01ac233838f008a0d3c532809104160f5c03b80790dbe066409185df054646f4727846f063212840ff8ed4854703ec42182a283331f9c0cc46df869e1ea40ed815b02be1b7c0ff83190546393a36fc1b704a607b470484a0841713b4035846701220114532820b062518a641681d90b123942105c34f027e082c03281d902b607fc18c925512c1066609f895d193902461c784a71afa1acc154406b89da0664048806a8bbf056c41b439785662b52048cabd096501ae03586cb008901ae0cc84ed096602442ef8aed030e041403b839700d5177e0cc84ed0bbe3c1458d45df8122066453285df008917ae895882c8bbf125c24a84ed09660d3c09f85df07b201dc727831903fe3f6422045df873e1b1c076819d09020fec2f5820b00ca07840ec857702b6145c2ef84530896036455b8aff10762c322efc5e90a2e13dc52c87810efe1b7c36e85df0cb2363468d8e210e9d177e55b88530c5216c41208a1a8417393c3d4831903fe0762048c19914ca011427684b304c20f1c03b8079161e0244105430d8d0612a41b18252841710f4634830c8123125c07e89691046014c42b8091041626a42ef4b0f833213b42598261078e2c3c58dc44118d22c4635984a8961f066427684b3008a2c3c1304395840e082c73587b707292c3e03b813f1c9a04a43e1c38f0f85066602286cb03310a8e151898b09412c0e1ee83e3007a163c1c04aed902e048c56fc0fd16d52b7672888c295ab4a1c46141998b820e3c0b381988b83110421e86b31e89053e33e814e83330e6c0cc8f1d0cd617020ccca6515aa21ec0cc915f03361edc0ec48c383c2230c0ec4ad58cd6467a561c1e103b2151c6784ab781b245ac4874a5989ee1df43e08a590a46242439d893c90a72a0c5088a8124fe241a1f9c20f040e176c18b88d510a605f41fd41bf8d66129a0d4c0731c05069e0d481bf034d06e644a8c4c835b0fcc0d681b89567114c5864a9b8732158c21d46cf8d9e3292546cf6316f50d66030805703c1022e09e810100fa0d6404582609517482c2984a73871e2af43db83e094cb0d440224a5991f62f6c5114a57949a36cc30e8db8949b18643118db494673eac1074195827a04040ca81e1144b076c0ae807c832b066c8ca84a083270acc8068fd1032606547b64a05940a2d240638bde940f2f240608c50940b030405e8b32834f069c5bf43f3835a2e02048c1ed00420fcc0484a0384c227a60918204836f26a410581b70bbd276e3358204939b3b6402f839b094d26fe4b6852311b10a1e10389a9050d26ae92c8fe701d526a6105854d040d269e74c9134934b39ac2e5496192c20c624c5d219063102460108817012125f626984d114951f766be87dd094525ee2369219117925d6229844b149125a607e8843057d259e04e8fe704c1258690c84a1094a0e6c72746e188a6112c4ce427381c613c413986e10f0d25763f08e4c872b18d41ca886e92ab4384445494b820a03f43e848bf8bee0e6445f48d58d66235249fc251047a092c4b649258c1a05f4485c5cb21d523f62fb908291d3180420448d58ffe3822464c68306a9231e8a4820e9187151c2c9452d892614b245fc3e908b610ea45cc46d0b59107e05091ff083d221601b8c9090db10cc7c348699d2a0d14900485f87d210ec677817c8fa321b404d80208b930f8c1ee85518a8a0e020b3c167221506a65c681a91a01131e89c8e088807138c201442180be39321abc4e9210d05ae4b388d3134a49fc4d1416789c6028c1f48420808b13b40228144826328b4265404586ae17f48898def008a114c225862d017708f45244045808a0d5c272813120f6395443484c711660be442f80bb1e2a125c86a842902d504c627b87810dca0d5c6f78701008a059c27284ed014e02cc09b85510126027440b80cf110611bc870806d026210ac78f830f1c11154602283570aa2327409b834509ca45a434188850c1a04c43e8846d007e204c1074551826e37bc380834502ce139427688b305f2154486a81310c1a480423682530a6234fc42f830f1e3d154633c867f1c12204c89f8551041d059e2e48f8b227d0116276814506ae0d143968def0e021f4404e816701d2217c02247d18fa217c245accb3254a3202459c2eb116521c6128823d120117b608280fd0041171616f89128a770b7c50e435789da051443882eb06ae21c41a284ed04a2142c2f6868305f222d441485c50c0219fc33c85ad22261a0c8b7866f09da210429d84f7088a112c8978aec8a771dfc36e8693049615dc919853a9083195c32a8840916b0d14276850b0d060be436a8e951aaa123c24b907b240210dc6a484cb0896138c5408b0d0ad62bfa29dc23d12de259c2b5895c86af21c4175834509da142c33c87db0daa3a540be81690e5a0d5c43888b504a20364194820f0b56176c8258b0d089614ea45ac34522d21a0c72a87fb02062fbc44c42818b960a02438c34509da21c4457850b0d0617b4459c2df116917b688983450a161a0c8b782f90bd212044598d511a0e1b5435984b31e0a184c2e28d63073e34ec6af859f0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xc0419886a3156229ac173827282bb0574488893d05ce038c32c827682bb1cec75286551211033e1c788071bd204a470480930b1e033c03685ea8123114c22580d922d624d2047c045038616a47a3833703d213b418c90011c3202d44c68e4f2282219433f8679050201f423389da81171a0c411406b808a1b1c045808f08be05bc222806b08620fec33782ed09ee093c11c877f14a21c6c52f406b80d6022c047804506a20d3c0b786c702ba01cc176818b01220a8c34183d507a63dec5cb8b910bd21a1c5ca418b88ae117c1c7819303161a0c8b48105036e18340cb80528327117c0c99191035902460c9809107aa0f4c5bd41ad96f63eec2ca854707a606b20b5c31102d505be045808f08ae117c022844500d6057427b877d0f821b1c0b5c16f137e05ac0e0852312ca06d44b741c191a2236c0dac5b11e91069e2a091be832b3d5477d829482df134410c88d0829f030462540a18a8a3a9a03dc05700f5023e04780a100d6015c022807b858a01ea050c06b01160e3c0478c6908821f0c35984a90f1620ac094408f8142023c022834f06a201ac36586c7057e069c5bd8fbb0b2a15042a18547036a45dc2258453161a195457f40a1808a01ac36586c70142114c37089b113460fa432a84e31bf61a12050c08b00d601141a786cb011e0d441c7815d0142138c051917710be1d842368414829b0e3c1f1915f1f763d6a050c38f0382081409189ab225a0c6405083df1f7614742ca40a18f6e4752047c04506a2022c1c7806b157a1f0c2208c6904c2023c0ca862f1d4e3a342b18fa30a3a151c35886b3095244ec0d381b508a6112c58686571501023e0458045157a0d4403586cb0d8e1b8409f82bc81170114276814d01161b446f78466811701141a7835101160534218844500d6020c27686cb22d20fec2cc90a3032619bc33c867f16f6172c8b080a1029e023c27b877f0dba1a3c349865302de138c05182a922c6446a050c42f026e12cc73f84a31112028446341c19fce1ebc8cd805f1d8246d476c8fce829b011403580830d8e01ac04582bf008a1b2c2cc81c1029a0d445bd41c180d6022c15f80450d960d440e081a704150afe5f78728841716648b0814f09ee01d43bd8bb91bda16042be8df112d907061a8813709da12cc711408b80d6020c02286cb011506561a88b7b03663d8c0c98c6903162ca4254408b8116082c851408b80d616640228351011619ac0a68a8d0ccd022e0358599008a0d440ca81c9038201141a8806b0d8e022c15ec1c904c2280c16f818b130626044af927f119507260e48c3685530b7c1738970839303045c6419597720304624408ba2c209840498599008a0d3c09e80a3233e13dc24a877d087a1d5c1f3808b007a13bc4ca89970b66264a0a7c9630a46233a047c5810a4615f44b6406b80d6023c02b8045069e29940ae91a724b23adc8da8ed9071e382c1039081057a1ebc4c581c8819f13dc37380ce811f01ac0228a6509da023c414834f029e0c1c0a7834f0966066c0ca83948337040c464414f8f5e053c20483e9071e115c05184e31dfa1acc939841d03c21e0c253414f89660aa2047c08f00d601141a78a65029e3b342c8835903c20c3415f8189033639ac18c886f04c60ffa186c045011e053c2c8882d0f6e29940f0806b06b216120a7c08f00d601141a78a65029e0c1e09f838f057b06547f38683061a48c4165419580be466c76c91b51cd626a41039081057a227a0a7c08f00d601141a78a650f5e06540ae814f02b607640308628829f0e3c92c89ab029e3b64030835903b216242c781ff12f60c640e4d2530951053e1298c9d0952424c33f81e10b1e053a0aec13f0089053e519815b12f612a492984c6811f01ac532804509da12cc0478ecd060e053c15f815d027e1fcc0e484c908da23f4129415d82ba20b40e4858711710afe02f81371d2e46d415f863303c10c1e022808f09da12cc035834f14ca1ebc09f8ecd24b21fcc183897b1316161c1ac8e96860f129418392532355023e27684b300d6299423382a9011e0e5625982a922d21a0c7b242c5827e3f9a047c05f026e259c05c8969011e2b54561843a85530e5c3d784a7212607842b288c28393128c25283990cfa16b20c5c10515d903f6481901111e101ae532804509da01ac07e818b0552028c88581c900660f0c4a5830c855303f455e820b01f90a8e8b4868317b1082e27680a309660c4a0c5c0fd00d601140c5820b07aa0f0c03b80790fa204fc885846f1c9a128a105c18b01fa011453284ed039312cc05183e90392442c2718f690846132c813846d1249072674f8f7902ba47fc90d85dd1e8617a41f9418b81fa2af40c54195800a0574314418b81fa01ac22d80fd14ca13b41cb91c115861acc2b78add00ca411207ec06b008a2994276818b069e065410583d5078601dc03c8aed054618d41ca820f062e210c0e480fd05890a8e1518c9d0fce3b6c12987dc854706dc18680fd1085082e25990a30c6a18c4427807d1d3e017415487dc832b06540a7419b862e07b4164867d0a6106561c7819507a620b40f0815d030e25a4576830c832b06542c78199a2d21a0c425817c832b29cc416414fa1461b4431b8ecd0fe617a40f081890b5a11b40a7418b80d613b40cc8f39008a2994035818b0c6e0664318834f08be066c1548195159e) (q (ReplayFast.packedGroup 6 0xfcc0158353138627142d884f70efa1f04752865513790ffe01d835307e608d4268852300560ffc09f88ee87ff04fc27b877d0f82134429188ed0b623a941fdc65511cd0fce100803a87b725247fa88ec87af45ac515439586720e521e1cff513610efe2d885b511dd0e5e2d885b513c10e5604582ef1ef6183489d4357a0a6128a1a9c2e300750c3617587f4860f13642d9416186a206ca098c13102c1053611e814c858b189452642ab8da60aaa042c53701090afe19a8ec085730ae492742bd8056002a154c3bf1c210a8e02b8f34850f07a47d44281867622da13ec32d13bd09ee16f922a84ef0cac196890084e7134c139401d85d60cb4269831f003909ce18f85cc84a745ac54b422d90b21ab20cac4d1099e2bfa06ac5b1248500ee01d8e8e811b09144e240458f0a3fd42dc84bd1f5900ee01d84ed0a3e065201dc34509da011492e803b020645a43418e5506aa4804303808d0e02035478f8e6b061e1f2a105d2a901b107ce33086aa832b05c401d84ed218d05c60158161005604c20b0c14d146e09244db414d848208d44f6413d95a209244f2413184a208f412289c28167083c67a403b89da05140b88161007502b64568c9c807704c40b8813d09da1b541a2916f016602b41c7802b09ca1a3439680d50e0222b44448253193a15dc7dd830f007607cc2ca853103b243546f482d10cde111427b90b50efd04c60b8816102e204f41c784ed00561b541a2916f20f613943808101045a05340ca820b07c20ab410781db10d6058c1f8813122950656220843d07be0a141f8819500f22312116c4e51f760c3c0f9914b114a43520f9c6071e3222ea0a6c4ed20f61b54272802b027a0e3c0b8834522de040417e81f30416111416880ed0e020f84036814c8417125c78a842921a907ce2728441087a26b430683f103e622ec458827b1e32083c0ee417189da051417c813d0056082c0b840d589ca083c77c8889193a43841f780d48417117c1c7860121aa37a4704858b0c7a1c6427c417184160be409e84ed00561b541a2916f026e1394380822d1f760c3c2ca817103b20f641078882845b1394059822d04a70e3c1ef83e1086210ac81690d4841741ec09e838f09da00ac105845f0c021102105c10105f20e3c36a834522de082c7dd830f0b2a05c40ec83d907ae17020b8c171007e00ec64e420b89ca0be4105822d855a083c81481db24d244fa105c2f903c213e209ec4ed028a04f40b0820a841f00c442e420b827a08b43178637041e13b410584b32201082e17c88b30a5a082c69f422d84e602cc107802b09da094c1169093208909ce107907a84a700ac159839b0459083e3d7813d02c204f417c8101005618041a2916f0d82476c31b820e827b13b40a284ed08ce1b541a28253027a139425983550d663cf4880425389da119c3d786d509ca12cc2e0849b093e132c21990d4845b0be410741ad9f7606b210ccac1159215ac536420f89f2076c79281e0841716ec22740cf83d2033a0e0c98b099506e62b384a0832b45f40ca41b78d16371a0d6c30f0b2500962af802482bf442c051828680d73c847d3402b805601ac71e402b82be01140d6813f235200ac55e815f010606b6035802b035a115c0519210835b00ac03584ed014612cc0d641978c4636ea0afc02b008a01ac19c86bf032e176c0af80a3041d06b65e480c7182d00ae022806b00563a2a0a6cea309ed02466de8cb9182236dc68e80031f26155410b905880f71634298402b805601140d6807b035a00ac21b843100d601140db83390582454c35e8197029a0d4c17d91a3091e145c265813f024e024490641b7805606b45f78439086201ac02283390582454c0cb835305f619ac2cc816900061f8c6db8bbf1b1e0eac0dc41ad805601ac02281ad036e015c21b843908620ce435e819706a607042a5827d091e132c09f81271d2e26a20e0c057027e46d20dccdb71a3a363c68786ed0e2e1e341209290836f00ac02281ad027e469a0d6c02b008a01ac8fd8efd087210c40d681b70b1e065a0dbc3df0f6e07720d6c04500d642940d68563008a00ac03591fb086219ac2c981a702461ebc0dacc83197204445df41ad8056011403591fb1dfa07740af8197867212120b5c16b241d00ae022806b214a00aa0b5c0cd018a2d220a3c8950fde06e2015c04500d604fc16083390d7a18343038e250056051c4ba82390dc1051e28b816b0472093c027c90122d60362015c04500d6183419c86bd0c0e38941ed866f06a60b0409f84ed05ea065c01581d70b1e119c907402b808a01ac09f82c106721af4337860d0c0e38941a982f5032e0f6c0af84ed009e049c0158ef1241e10a4265848f140d00ae0918127033a07d40ee81ad0006313468e8db7190615640158146835b119c214807721c2205a0cbc453089624d406c885309d21daa027c06b008a0ce41a98a050e5e13b40dc925708ce0f541cf804f18a1064e25384a11dea094a0c5c1e90b36486c0c28a8b111505be21b8954819f0634067831882bb38fc0c6822c82a7017c72740cf84ca063c3b8408f8cb224f2035c06b1e8e19fc33c80451c3202d405385a9228218440f4898d0d8e1b2c19b835103860c64140898b04aa393c9299001011e35f428b809109ee1df438e87c1019e10ac1ea83d321c220b409381531c2616ac0ae84e906ae) (ReplayFast.packedGroup 6 0x464c7008e6b04c602ac8ab88131e5a44fa141c2f10d7509964fe88ac84330bc47ef40d589a203543ed89b284070ca47be91708313097489c818881fb25248898a5e813b00ec0c14095865649c200ac015009e112c268803b01fa138427384f70ef61df43b48757013a47c4101909b1e8e03b4337848920aa13044f38095080e16d456c42038076013c00a80fd09c202748f88130813b13b404e80ad8daa38f4098409d889613dc3be87c10ec6139c2688e1b094a14dc8088ada802b086407e84d1057a112c27384f1009e0d1401d84ed0bfa444c00a916f09ca497404e860d0c0e1acc0568285000e22ec409826721de22242f8919d0406174a056c77d0ec60be445984ad1aa6340c69f82a70cea10b4233824f199634e204ed11308960af42fe84d109ce13c43bd876921aa19bc04e905515b20904518409d81e622aa00ac04f2226086407e84d1057a112c27384f10efe1b743c086e50ef61da41a2803b09da202c2728701095a02b430686b305062c945938d71013a005460786a710260fe413284c70ca10276049809d012e048c3f5884d11690a9e53b853715b10a0e27284312402223414140ad868a435420d866f0d0222a489f8653015a097433088bc815b1a441738a7120aa044c77f4007800e001404e80ac843303f426882bd0896139c278877f0de21dec3b48723009e00ec27682190daa3a243379113077e0f5c1e18a1d0a7603cc24282a70916437c38b43d7954203cc7028ada8787112c12083f715b10efe88984ed0daa3a24337877b0ed2161425687fb1b62160443480ed20a9086626882bd0896139c278877f0dba1bc43be87c10ef61c8c1a284ed02e6386c285866f043245bc17c88b3093e0af43498577078640441df8aa0878729840798485023a37cc4b942199c3613b444088af095a17a46d6845f043201d45e388a123c50efe07987d881fb04fc027c4ed028a0b8c10084d10076060c22584e709e21df43e0804f01fa0f6c22783bf09a2112c27384f10efa1f043c283fa81fb134422584e709e21dfc378877d0f821dec6f68fd306d603c485b830101fa38f41a883c3049211244f085b30b16256a1e1c77f0de21df43e0877b1bda0fcc2c583d704860f0a1ebc5b312b103f6207824908922712027c2e301fa013c78481c2809f03f4100804f07ae2524120890287af080407e804f09a20af422584e709e21df43e0877b0e460f5c22485b106020c0c34e86530aaa09042ea88f287af0af422583f71275013e26882bd0896139c278877f0de21df43e087630ef637b47e9836b01e20c0402783d70b6625bc1438a528b6701cc8dd404f89a21124350804f0b5b194c2aa40fd867200ec07e81e9232618443268f4681fb080426882bd0896139c278877d0f8216cc07e85ad048225222d6c4d1057a112c27384f10efa1f0412085ac8b67134415e844b09ce13c43be87c10ec61dec6f68fd306d60c042d98a1b0a6e294a2d9c449202228622d6d011121d166e3638ede8b170ce43e790ec8b0b22bc2f484ad0daa37620bac32f02e9160656c8a31047626220c4c25d067e0bc47e588590d020624734456f867e1f6a2aac33f04ba0c640f5913905de46843aa88c506c60194734449f893e283a29bc659247910de0f784368a5b1c8c2ea428784ba0bc40ad828d23c23f2a055c86501560a1a06ac9c301aa2712105c31f0892082a291c251143113d612e82f11d0e03fc85044c788d23b3a252c9c90f0a29e2058c1e9016239ac2e8886f0bf2465a113ce2b01d502c60f4833d1c26025c0678319044e02c4585449f900a28e216ec0f1023905d616e8174890b03cc0f1445b854e175486f848b065e1c5a227c24911dd063e0c78810881f270c7fa8a5e833f11ac418416586660daa03cc24513ad00ee0cf803b09da01e40b2819e872f0ca41968914833f13b40cf814484a73b841294377865209ca0f1c07305ba04720cfc13f0056078c022819f126a239422984f70efa1f0494782e3126d067e0f180450076067c22984e90056011427b877b1bda3a441bb85a900750dde1bb8e0d072d067e0cf84d322d616a4554439785c62aaa1bbc8e51d22275a0f1d1c900750116022803b09da01e4022816582ca00ea03cd09b0b523d1c30880b723ce452c07d8101093e125c24e846707de0fc40108e0900f231b4117407986ee01e42c783e082cb209433f86790c06103c80e91c92136386c05b849f05f2110c8e191a507de0fc431d853110d60db40b281e3006219a2190c2df0642095c07191f685eb0bd4876404589da05141cb803b00564724022824900560e5c171803b2392011422584d109ee1df43e083bf11de0fee1fd869c808b112c4768095008a0b8c4a4439789da051401d844f049200ec015844f0b520b8c27484d1089613d43bd8ded1d221df43e0839713c21a7432a89d8889f472426884e9089613d42d483f288770bcc21d842b0862132c24e8cd6887706047d48053030208ac11084291cf910de19d8ec0883b13a433243f38ef637b474880d886a73ec439d403b86a600ac20e89bb00760fcc524897509ee1df43e0928f05c6292a219c453096a28ec81d9114833f067c2728b0c8847114c3f8441d86a600ac1f98235048227e20cfc19f16190d4e225835287ff1b2c160435386a60fcc1ff841d012a01141248a5e808b1344022441d87fe))) (q (q (ReplayFast.packedGroup 6 0x12ac8af40ad8bb2150c358409d8bb23222038c33b1091007669a8c0307fa352200ac04f003a01e41358015001e00ec27684e110660adc0a28071049a0944125823d133a2074524407181e6139c34d862d15a219d416f84f7032a1dec3bf825b04b21da437886dd1c0a047408d869304f601c42bc865d0a22039203cc2e3003b013c007809d00f2007456982511c362c3200ec00f002a13b401d810d013a007426981bb0efe1e1c39c92a90dba09ec32a8aca80f313b404e8144803b139c5558a97101a1dec3c38ded0e72007411e8a21152e0adc0b98078813b04fc276803b021a005400780ad013a04f4273916b02b902b604e8aab122a134c0b288011ff228843be80a70f82080470c80ac803b007404e835d1bd64aa448a415d813a245449b89310cea0b7c702876f1fe504f625b82a7147502b655580d9251e275a027c04f0076002c00a800f09da057405688b323e20adc09e83bf14dd04f612b813d032b03cc2738ad10c5a19d427b877b0efe093c39187690de2116a0aec00b0ea21b1c085809d095a32fa027c00f009e00ec005801509ce05740ca8a6306ee2a0a0cac2030323095c09e404f827e00ec0058015001e013c0cf82d7040504f619482d30a5a1cc2056c00f002a00ec45980ad013a04f4531890703130a9c25b916a827b04f41cb851b24e2245439882570a5904f649082d7152d02b6553893314fa2b3407784e9063609f204ec0f301e22452027ca63120e2064541401d84a6248200ac01d067e003c04e819104ba42e402781f3027a02b487d918d1e7607bc89f85e30a9a0a4c07480e7002902b61358131047a02b209ec1f3031204f2027c04f032a145c01d809d09c206ec3be87c1001e13b4844823d0459013e0ca801d0322145c01d809d09c206ec3be87c12172003c11f822d009e07bc27a824b048a254211fc23d032908b67ea8a4a832b00740c885170076027427081bb0efa1f040078ad31c362b441b687fb049e261a0c8c09d003a003c01d81910f22138415783bf032a1df43c3871d0e7208b49388285061608fc186824715fd06560dd84f708a60652157ca6f15961964071862d1dfd0936122823f84a227e2055d19304c602aa116d271065609445244191813a0074007803b09da13840ae822d07e61e1c39c9089032108b60ae822d03221cdc28b8777037508b60ae804f045a09144fd422d900a09144e5419183222a0c04a8a4a8323139c4028273065628420aeca6f100a2b4a04ec13f003b02740ae800f00760074272822d047e248449a8247032108fe126823f1c020abc267906d253e27ca157c0f109d213cc1b5877b065a1da456591271c0908fe1a08ded0ef606ec8368195047e2912126c24d159908b63618315045a1454157401d813a0574007803b078600744998921126e28ec49a81bb0efa1f049478191847e239470088f8803b13a41e1809d001e00ec276801d21120d046f6877b0a2e06ea00ecb07003a2b3204ec15d0b3605741e1800f013a064449b8935147606ec3be87630f824a3c472847911f224c4143823911a106461e1800f02ba0bbc04e83f307ae1dec6f68fbd06660fdc12e86111e8e1fe407480e703210fde5258a491c2a26ea1ebc55508f2194c1eb43f3837613dc2698ab287af1dec3be8ded0f823ef4180833312fa1a8452543c38ade05721a0d25f1cf23ef20aece8f05c6057211dd187201604220aec00f00760f0c0ae823b07ae00ec00783c3047605740dd877b1bda0d741a089070fbe24c21a0c1bb0ef637b400784ed21120d0211dc23b02bb060c0ae84d3161a28ec07884b709ce10cc229897d09ee3d1c3bd866f1bf105760dd877f0de21df43e0877b1bda139c0cf80f106d605948278301014e057452585b3133e0f6e179858a82bb1a8c40287fd02ba28421e1c00f0076080411d83c307af134c51d8ee10a362a0a1e1c1bb0ef637b41ae819f100a497c537423b960e2b3453e835b15f5067e0cf890683130f0c0f98ad104ba0cfc8c68189145e08ec4c341f38d860c5474a8e890bf619ec443886103e50936582833f049a091c4cd818913e90f0e85c86c710120bbc74485a70d02221c42c81f30a9a446a1dfc25115010abe2fd82ae86db2b4494789e486bb24dc92f8ad28683497c0b28a2e856f2aa41288a96854f0cc433a85be83c72bf40f1420b847a09144dd4203900a2aaa0cfc805126d043e456812881ff03cc0788912816318140c8408d8cb648f2027c33d0161005607f8340801f00541a3803b009e02348f8810f0262426c7a380b7045e0b0c3d0800f1939043e027808d23e2134401d8015068e138427384f30f0e1ce43bd87232226080c11e810f04a228a2087c4e709e608f43be8763015a14dc06ac25114a102b6125825112da1fec50c408d802a0d1c276819f015a067c00a8347009e0d14276850b0cde134401d84e109ce13cc3bf86dd0de21df43e08e1b021e0bac34985cd0aee0cac046909b0c7603b4161836d023a43a417c899900da0d72046c03b068e13841a28245011a201406a419f802a0d1c027834509da142c268803b09c2139c27987870e721dec3919113033e1b541758203047a112c153820b14550a9e2568db11aaa0adc434419fa2260d1c1a284ed0a1619bc01d84e109ce13cc3bf86dd0efa1d8c70d823d05d61a444208a53033e286a142c34503d2) (ReplayFast.packedGroup 6 0x62e0f483391c323d1c30888110ffe062c91787f6809f20144a4400f801e333400a400f827e0964027800f0402096c26985e70482243a12dca931222114c81d8df084b3080412d825904cb15ac80887c90eee200449d425b8402096c229807909c613dc3be876304ca39dc234883114a5099622984f70efa1d8c3bd8ded00f2138c6f88e7708d220c449e425b94be252419980a9027640da12cc45304a70c4480842478ef637b485b80d8847f15a416542378c0a42aa0f1c059021105d60f18174841b2a8420e8ada83df24f40f3c4e71706133c32c8f592479070e9388dfd2021037e26b80de811b135c0464151809e285a007c26b001d037606e824681230544048419f90fa03aa0c4c3170575061e46f880511dd05b61f8914a81bf196c7f48eaf08fd02be19f82ce807700ec2768145015e09ac007801503860d440e182f502c9035e27384e0815f0054135800f1c7a00ec135800f09da05141a8881f207202bc06b834304ba440c0e2818105020a0c0f7800d0ff1035e276803b09c605141a8881f04d6003c06f83e91e8e39dc371825f01ae1fe206fd03909c609ac00783e90c22061c2b891c0815f13b401d9039028a0d44135800f015e09740e2816d03de087c13240af89da00ec81c84e3028a0d44135800f07d218442b891c1030e02bc05a810b04be037a0c3c3e912a905460a8852e830b0ea46c84173898a3f5a0b2c1e902bd04e61228958821b09f412d40fd9966120c6c340dfa162037a07bc5890b1e14c2045c1e923d900ee01d8014808b011430c861d1b8501166e686231b8900ee13581f1001d00ae0c2858903c1005e4228b60801f00ac007804f000e00542738481008a0ccc0788fbd02ca1bf46f684b71c521dec2df848709ee19bc1c1844501ee0cd401d8363104609d40328109002e22c4177825d0902022c64e910b0f5a3aa4220408b899a442c04540f7808a12040858165099e134c078848109da12b465f86c7021a2ac2022c201002a139c022869b09a606ec3be87630f8203dc09c82ef02e6097419c84812216028c2aa91390ee627bc32380fc82e7097434d88e702e6138c070808b038904e600a84e709a606ec3bd87690efa1f0407b81390efe1bc43b1910b01c2061c2948916830f134c0b9413991ce096447040f7a51e0c940c34045890213b42568015008a0bbc66680f7129224f40dd877d0ec6113c143819f11b60bb47f2408b825227542928e92808b00542738ccd01ee24f448e81bb08d6094a01dc0e10666139c240816501e212dc64785bf05a219bc7bd91f91cd100ae005802b07ea0112015c08b001e013c09c804f007600ac3dc84e9222a37b43bd85e71706134c11a8a00827300ec66685e7048204ea045c00f009e001c100802b01160904476408b805600ec04582e309c60fa42658469031203dc192869703ce08dc49d891b1f721b6432a832f05be1efc3e287c9097e15747d986f10eca1b743bb8673053a11dc23d8695027216cc0168cdc831308dc4a441878db224ea0b8c4d30f65052e04380208277134c2678b1681ef134c267893c81ab0e3c8af855107c5013e09d820101aa001c47884e9029628540278a1b09a60dac18080f68297035450c800711e212040278a1b1c2a0af44d9404f81aa04ec666804e8277035400388f1141e013c19684e904e6286c09d80d50a46283a06ac007001e080400a8ccd01aa0af488584e702e20384279877b0efa37b43b187c1029642dc0c3817106d60c042d68e070d42294a0c3ca2b02e6288a0a5c90302e623ea086c0f10311035619c80d509d2138c276817122d613cc0a5877b0efe09746f687690de20fb4045810d1f7a0c040c386d9041a29420c3c4ed021a03c42d98186841b13a470a86d91379061e177833914a625bc82a866f0996208c7bd80db030e0422045c33904ba0fb415f82ef09c640e426a808b0d0645a40828473072a181c30684cb157a11b403e853121ce42ca0b8c4d30419052e51589b51c2a28a206ac9031202108c46e400f9d1e001e09f826902960354507817109c2139c51b8453001e13dc3be8763047e001c098400f801e28ba134c2010296035470d8a0e847f28e42698a310db205cc11f90bc848f193c134414b8296091c06a802b0016013c09f910b01c220a453b845309ee1df43b18def14f229c486d81728297091c06a8285027e47c43368a790296002c27386d914e10a16120823513a109f63678117022a319a13dc1db184a49a212dcb671732044c5ad425988d603cc33a848884a703cc33a8df90ef5091e09f8247005613b400a834507d2001c271910b0a16132c0738e5e849b0d1472a91690a1e1a0c081889905e22fba07ec90b0a61035611e80d501fa09144d985fd0a4503f611e80d5143609144d982bd063e139c07bc6d91425035607b823d1c36093415e84e701fa0c7c36c80d481fb386c095825101f909361a382479c3604c2106c4cf14a5052e01d88e909c6104207bc247068e04c41a58014800f001c2ee80f70146442c0a5865f0cc20d14073889d05120a2c3fd88bd041a45bc7dd88151085091e6f78014847f0384885422d847a2862104c0610881080e9338bb683e7353c64281171789067e177825d21ce165482d8565104506561818e0e82d307a41048e13068643140b4860910ed05ce235889282bb1f3421f413d88ba)) (q (ReplayFast.packedGroup 6 0x92c190825b0579083e2ad821a83e309041288a3080f7161c03d41ad9a5e34dc1d28b8c833735543208c86826f140c282910082070b64170841a8203070c1f640fb847a10ca044c13f08fe033c044851f01f2001c2f482f90c0206ec70e916f090a1222044c34503e204fc23f80cf23e21c0404484b3035a119c0cd82f9061234fc13e844d04fd02260f8870109ca0d14067838f0806040c07d8101026e0b0c78a81c107c2067c107812901120082161c38f07e221ac10783df07c210a424b90d4826f04fc09b91f109ca0b0c187841107de38247a381c28823132c5168442880747c409f82c32136070a0f8c403027e138c161841103e2070a244c48907b513a62e788bf0b851076120841c89cf163c2594487890e10d412182dc890f08d424344d38246351445644859a0e085c6b143ed890a0d72184cd311a7e0eb46a542c3819e0cd4161835d0612116c1b5847f0cde0c8c7d983ec8587092417a9113090908be19a84d309c102de84d80b71e8e0b0c11744d585e23f8a269c7df07d9133e6608bcb0222322a0dec615037a35743108d58837b18540de861b1aad06f630b86148363176c26741a38362344c0d18ce2836306f40d88cc889a30e9c5e044cf86e63baa266c0031a3249345bf418587660612224c2eb114d02b626e80ac849b0934277889b0fd90c7e1cd8393095d0a2e7c38f60849b13bc12683af07422eaa126cba1075235b205dc28b0176050c56840bb81760a2c1a18019161a0c7c1268b05226238e2126c4cd15520bac57f82c108920d6c3de822d065a093449a44cd95fe0a2c5758b0d0cc602ea075c46f01d5131e01e8e36832b3ecc0ca87b0898b136c74044bf897e3194650811716c912fe25f8c6f02222e4a25fc11502262d5200bc017193d12ee07880f3123512de2328642894b406c25c449f9f621a72245c241046a0bba244c433083a20ec0a8448784720b3a183c3070eb64812242c241053904ce6f684bb026511fe17582e7019e0cd223cc0f1057d11de2a2854b0c85116e1a28e48858b0b1452b861f0c4e376a197c2a70b620aca116c22d121e05041974007800e2c5222ac0070b45114e003875c889f001c88c42e9800e0ba2225c00711fd11260038e34886b001c4e04433800e2972211c007163d10760038a268837001c533440f800e2a8a203c00715390fee0038aba87f3001c57743f7800e24e21f9c00715590fb60038ad687b7001c52743d7800e2bca1e1c00716310efe003892c872f001c48c4395800e24321bbc007124d0db6003894486d7001c5724363800e2b121aec00715c50d2e00389ce8683001c53f4339800e2a1219ac00714e90cbe0038a8e864f001c5484325800e2772190c00714150c5600388ea8623001c4fb42f5800e27aa177c00714110b96003897685bb001c4b542cf800e255a15fc00711ad0af600389ae8577001c4d042b7800e1152159c007148d0abe0038a54854f001c52d429d800e28d2145c00716110a260038b12850f001c55c4285800e251a140c00715ed09fe0038af484fb001c5744273800e29ea134c007147d099600389f0845b001c547814314ee0994331822c84cb001c547814314ee2a4c19682eb0f7a2a1a033c06700b20f7a12dc605242d094e32280410fad091e33f9164844310d47c3408f811e242432a8910811f195c04741b7836e194c3cb868b1b91084e35a868304fd08360038fec8407080c1068da7075e35ea106c3b322490826003910c8393072406280cd167507be15982091ca1079e4218817040d070e003911c831f001c4bf857f01b1062e007860508c202d463c8e4081f31b5403c40cf800e03e203cc007042500561798220801f331c302833b019e385a003c00f00f2005400341718c220d0c8ae401583e2005206bc24504a223b2007c01500f2035c00791f11bde05c20c3c251048a27fa0b8c1f1026104ee7a3925b213503fe07f84e081af035c00784ed0f2619bc09d83450a1504ee06b87930cde1dd42b5800f09da061c49140d784d6005417380d700f2138c00784ed0a3e100c17c8411096604ea06bc01501ae07c40c5800f09c2079c11e8a5281af062c00780d702e207bc4a141718636146c19681710b99062e007818b031e24ac173801504d613b42f488af0a3e100c17c81bb896635420c7c00f09da147c106418b801e2b840f38ada830f070c193850a82771b546aa4079801e3a3a01dc33904b2183c0c7400f8076003c889800f027600ea027cf470c2220440c49192807701e40078fef0076013c007818709a6062c7a3842311be13a4400877b0efe45ac6f686f1138e0f6c341894d030603c42d9418b809e08040c384d30076003c48784e9100245ac3bd877f14d237b437883db12f216cc07885a90305061e01d8201152609244e9404f809e01e600781f100f1013e0078fef009e003c09dc18b00f1013e027845304a604ec0c1804f08a6003c0c388ef09ee1df438e85a9123a0c8449e418788a6003c17384f70ef61dfc6f686dd1042061c7a3866f1f922ac20c3c5a9001d04ee027845309ee1dfc378877b1bda09ac09d8249030d04ee173904f01820b72027c00f0402013c0c1813b09d23d1c2d4866f0ed6036209dc2651291013e100804f027606ea027c201009e03c4273800f0ef61dfc1238ded0de20f6c1728265136109660f489a51c25) (ReplayFast.packedGroup 6 0xaac1fb8245047a239c47d8fc3244e219449e891709b23914329808f0316331c0ad88c08557234c155824b12450aae46982ab0486239a155c8d307620fdc4698239055623ea1d8c24f12750ebe128893a871315b4667417b842205ec38a874d07110eb61d682dd10a90eb616e898e873f0e7c2c1436f873e0dba1c5c39f07150e261cf8388856f0e7c15b403b876e00ea1d5c3b500750ea61d8803a874f111c01d43a588a200ea1d1c3af00750e861d6803a86d30da401d406f80de00ea1cec3ab00750e561d4803a870b0e9c01d436d874a00ea1b3c3a300750d8e1d0803a86bf0e1401d4347876600ea197c57b007509662be803a80030e9c000420f866e0962026c04d041d0ca624e8826864f006406742c1830a08d42558378855f07a419b831880eb01d401d41c7a1e60be200bc0170581010e02182af01263e241dc83bb1e46071c69f80cd0651010e7c483b90776154c3a38b0100860aba132c26521a50abe7c483b90aa61d1c1dd90e48087010c2a983270701005e1578016864f01a4021808700423e241dd8f23038e154c3a3841702460abc19380168653010c7c483b907763c8c0e385530e8e01a40e48b2b010e00841c08417064e048c160432781b63e0a18ac4fd04410c1e110839c85bb092c16e42ed80aa415a0d6c03b06be0bfc04181ac85bb093c11c8a3685b30bac08e42c192a6005a159c5750ad208d2101c20307ca00ea157c113022a2d4a14eccf11d92164a140c54b1d5509f6124824f059d000615b84530ebe0004838411b823610ca0fbc32d03ed09ce92085c284d32e8c0668d7684cb03340638bf884c30bb422441ad835a40cc5c483a91a59093606280cb17ad06161f18185007508d61ef824d007508c61b3803a825b0d3c18c40ab8482025201dc12d028604b422a823500f200ec14e86c704620a0201dc12d015608d404a824904ca028c01d824104d108d6055826104d208d4414826484c34724096423190760fe2096c2b306c602ac22c816713c604b41248ac6816b0fa422c86111e8e085421f80b5212d04b6159826106c502ae11882b3025a02ac563826185660aba118c143025b0acc1b1812d04d202ac8e48094825b02ac04a827d025a08d4132412d85660d8c09f83bf0152115419991cf05021364118829d025a03c41ff83d6825b1be4096423188aa0acc1b180ef025a1bf443186cb0e4a1292055c231019e08c4139827d04c20acc1b186130b6202ac1404261846209f4309807908ce11341fc865909661f4a118c1430566387c16082dd03d2141418a82610c22110403483430461098618a82c10a0a0b641598abf15920b741938a6d060e42547b48260860f137c0498817060e0f9c870843d19aa10fa193c2dd198e07a426f84d3222e0d0c458431585b20acc55f8ac90282247c16e8cc709be029c05a8315212a024c40b832714da0d0c8624327a40a0c1c3df83e71bda43848278182862b0b641598ac905ba22b45368ac110760a74913824f13090b76159832685b31b14160c2b302862afc16085ab0b6240ac56442c185b20acc16042d982860acc55f844d0c260acc5648ac10caa1f942808dd11e163762160c86300310ace19482c102820c5415942c1868e0ca418a82dd058213848ac8245047a0b62160c31506521b247cd82c1047a0a745218aeb14790b7616e8315865e0ca480f834300320db4128831515f10db6128892e86bb175c25b432f82820ca622a832f053a095c194831b22e21cc439185d507ae0224922432f865e0cf61288094865f0fe422a879106b60a02193c24913c50c5619682eb0f7a2bc216ec23d04a2290216cc9b91f86290a159c23d11ed0abe43185f4832b0b7c32a81950d210a7614e8a950286103a153c50317310a761288aa5081e407c11e8a1e850f189c6ee4279853a046e08d869b050d046e32b832304020b9c16c843505ba067415387c50de21c7c3b2811b07ea442c070827922ce389c26183da8237080404a82e70cae0acc19784d9023609a42be849e8237080404a82b3089a1364135865700f20b9c1a882a70f8a1d94378869b07b617a4071808d08f6351c08d8d51055e11a41e080ed162245a216ec095049e0b7216cc2010492025214ec29d06b60f6a153cfe907b50a1e067848882e307a40b8420d85b208b20c8c191054e05148f88094841308341044191854e0a1c1fd836b050a033c193819101121eaa186c13f06290b8609f8394854f080404a4287812a070e1008f10812b070c04a41e5866204842ae81e523d5025619e82a705c20d7404a8287065249c43988723061a0db489384b8861b0d741708095050e0ca493887310e46095c2ea830c867b08f41ae430d81120f0a170c0cf0459025604a81c302890a2602f8d4081571b1c03c4095838602dc15380cf045a0d7404a87350dba1bc4399871d05c20cf40558289061a405407182550cde450c08d42ef85ce08b2055c0ab06ba070e03c86c707c102ae1a38145068e033c17f81c30156091417743e1819e08b41f083ed86a201e21f0c26b07c2108c32b82e704d6048c2f48c01018e02f40658b95187a351c02b92371aa10f862f48423045a195c1738c7101c60a2210ec31704390c261ae824922260bd20c2ce47030a13445d442d98cae196458b42c385ce0bb4172427f89b639da12dc0890289086e1b59089048a)))) (q (q (q (ReplayFast.packedGroup 6 0x396217854100723162068c0ad009200a421781cd03ae151c2a0819d16722cdc5a192790e061e742168111168902b6024858d005210bc01c854503ae2e940608c4080730d44282830f0da900a601480490a0a01242a085430b1a163c1b4858d076600a62c680790a8a012434f8029009214042738028805b339c93c8d9e8053163c014836d009207340eb85470a8206741308d1119c249e43818789107236546cd843118861a642af86b31b3100a602481cd03ae151c2a0819d00522db45be8bad029a49e2014c1cd03ae163c01480d1170202b42594029805a01240eb85470b1e1c0c0148f8116e100a602481d70a82163c299819d005e41bc93c8159005207d45e1826b166212cc01c8459246a0292068c19d0b1e075c02487890ac21a6402a8f0f1d4201bc24084af01a22d02016c049039a075c2a385410a86163c0ce8243005a03941ae8bb1170a2f3429c91ef1d861c0c5a387891e1e10c45e84243969e2d345a58b5500aa00bc29c91ef0e062cd43c48f0f08622d5a072c0e5009207340eb85470a8206745b68b7d175a14f40a6c7030f121e740888baf08622cf434c855f17661acc5da41118c32167c10b855b0bdd039623a802d009207340eb85470a66067407283710e7a1d143c486db0a7a2da402a85610d323c3c59b843116e903962c780490b1a0fd423380e50092075c2a3850116e103961fa858d0092163c23381cd03ae151c2a0819d0a7a1c0c3c480ad04c22e040fd80551e1e0534068c431178902b6280804880df01548324049839a075c19a85470a8a15042a1858f033a000c126824300de0444134839f0a721c0c3c48ea1009203945d38b7f16a203441d38fa723de11d414b8211167e02b4258808924c501265ce8d0b1ad201247a8830c8223090c037833503ae151477b8271173a31dc0888ca884e3090c77b80d101cb163c03a40d1848601bc2a3833503ae151412680030a82150c0ce8bbb177a2d445af853904e211d406887090dd20392121c547066a075c2a2824d000607342a0858f033a2edc08f8d171b5214e43818789107236ac21c8c470d32157c6d786b30485047e6b88bb706da361a037c11f00dd02b62a38335000606740eb8545049a163c2a0839f0a721c2c3a18533015a0dc2037c547066a000c0ce81d70a8a09342c78541073e14e43818ea1096601bc257439f878635d2037c481039a075c19a85450b1e01bc5d38b7f00aa0c32037c4810b1e0cd40eb8545039a01bc18685031b1d047e19a82d10b1e0e0c070857700ea00ec37b811e86d331ac233414d96822e045b89285175102b62a383350006163c1b481cd03ae15042c6819d078602b429c87030f1201d45d38b7f1f4e050c0a640ad8b1e0cd40eb8547015a15041e18401073e15142a1858d02860f7c0918fbe87bf0ee413443c39b160db45dd43a786da1d2c5bf439f965a0db4604426184c22f0a1a9c65706a50e363628e7086bb33941b68b76866b0cd42c6858f06ba0dbe1d380ba86bb15042a284450b1a0cd426280948417082c4f243358b1e0e92186c38d0ac22dfc1b68d0a85ab0b541b1839517490b565da83a31add0a9e7b58c6d09450a1e5e78d9f06da360a130c36d1b250936001926f005e2e720dec8b30379090e6bf8db107462f22113c4b5231506ae0c28505179206ac1ce8dca84432efc1b68d8e8413189414341c983d20cec70082268357363c2808d9a8207040c20382d50669062e15f82430619011e0238d3e82e30f0c10440b7835602dc011c023044211741ef40fd81fa36ba011c3df0786062c0e48171075a395c17e826124c6099401189e883170f0c0b88221075a1b243008e57031506ae0a0844a810b048c00b404781962fea011c261018a032c11082a7004630e41518bfa8047032c1ec83cf078e011c1268bf517ee2ff48db80571df614d4011803317da2f847ab878f1c621c141b780e30109011e1e383cf07b2031415180311e6a30cc61a8c3b2516011c2ab86270a6a30bc0d58f13073d0a9e0668b8f019a11140e482a72496112a110c08304c20d7403a83e103920f7c17e8265171a3e645c483a106c62e3c5c88b8b09fa08843e643e185fa0f84041850104c201d45c743e186ba112c104918908cd0d761ae83df889608240f4917302890d7622c835d02720eb40f482610106057c051826486bb0d741e143db931219544c8435d84c2020c232835d05ee175c20f81c909b60f7c03a8b8d07b62e2a1efc439242618f21edc38506c62e446158b8886bb020c23281c906ba0f6c78084390a0606121edc35d05fa18bc28e85970ace08521aec46506ba4a0c2b1859705fa14721dbc3b704a2092c46c43d788320f5a0e4c2fd04c207221ebc63304050ede1db892885af0b5c192426984d20f5c066836d1b190f5e5d883631779053e066814e85eb092412882f4878704e480f84f8875b24fc1d6411b823605421dfc0950916092421a43b9841a094445741398272092c127824313d904e609c824904a2253a09cc139131d0ede12788cc876b017479a42ed8ac20bb21d9c3510da90ade74d8741056d0c460eb8f0c84170c44128820b203e02ea1d8ca9f01de24a21d7cfe711210aae7838e5b20d61c820c5d1a908820f1c7e2408f87ee023c0a18922811f023c1d74107838a0bc488d408f811e24c4122823d11ce041c47d408f85d6) (ReplayFast.packedGroup 6 0x408c1ac40fb81f600fc0758e7681f70bcc0ec81811355035603a808b028605ec22f8095014a048c09381a1020a09241208aed086a10ec13e40a580da0c4a045c06d01aa47940a180fb00ea03540bd845f012a033c03682e3027e068477a80c1018e0904244845f00f20d3c04a80a5011609f2052c0cf1e8e495422f8079019e054c359816d0149054e41f8e61105902964018007055e02945ee40d5828603ec03a806d027e064c0d08ef501aa04fc0a180fb032606848e2846f02a6498c03a806d05c610c4215845f00f202541a881f3018e186472e8c13055e17920d0c07500da064400b819f88be0fb20c9c0fb00ea050c1c780cf00da0b8c09f8123024a10840c98d7d20021324237846d1cce26ac0cf82af07ba0cdc4d3843108be3cec003901305d2179407b83510586357a0c8c06d019a448a0bdc06d160103ee10083e901f6138c0a180cf027e01e403a838f08ae102445186b3032605bc4e640fb957a01d2007c2e3027e003c15f80fb02f60254120811b0b52013a0c5c3331cc505ee04a8249059d003e0bd82e3049e08e404a800f023505ee0bd80fb04fa02520bdc13f031505e65f48e7708b20fa472c87d70f2a0d8405a8edd075e1d9a0bbc23d04a2297a0acc151047e164a0a8c59900261e9a0a6c2d5029904ee09d8075176904ee69e8d9b027631fc0898cb100b23a7c78e8035181a339c13680371ade054428080cb1b1d0546067834104620ce209dc0331d6a02f66228123017a3032088c345064d041e1988866820703bc90f40fb88c2070a07cc4ab1929039678e87d480ab080402a814481a3018c11a40558112015410091f101a20dac10d80fa81a3080423f80cf01a2039419c87bd077a0cac337882502a1039602a80cf040247c42f4800708fe12b46a8845b0c0204ec15a8dd304f2085c69040d1819e080411740558402033c30981910d36022402a409d846a077c75687b680ab040c17c84ad000e3f72026cbff0196350c0638b9307aa3532016c0870ac201540bd80b8804b0e941b740138a82004c07c858d013a01e42808dd0802700b407c858d013a150c2a38025002601e422c854100f21aac1478f670a021ff443a8d54805b03e42c6809d0a8601e42808dd8802703942c780f9013a151c2a285410a8606740098d831bc633f401785f30e061e240168c59085e10c41438d9f1bc2073c7948d26805b067401682871b3e073c69385610d3100b60ce842d084e37840268d2716de06ec6e8401381f2163404e80e508fe15042a1858f0a8a151c0128013005200b40bc80f90b1a0274072847f0a82150c738858f0a8a151c0128013033a073c06881cd24f247bc3818da30f1205dc14c8cb11ef2041a016c17901f2163404e80e508fe11642c785430a8215142a38025002606740ac80bb080200b438187890f3a068421881a7039e3c9c5f98111183d069e2c7809d01f216342a185410a8a151c01280e5002600a423f402d805a49e41b68c2d17e23c9c5bc4159813a03e42a38179033a18640ac87110e0a49e4616843119fd05660bc80f90b1a0274072847f08b2163c2a185410a8a151c01280130c32068421881fd19fe3c9c0d38159183d068604e85470b1e06746228c2d06da49e45a48703039e3a8461880550342082c62f417981f2039423f85450d3d004e217842d0026073c5b78427085a05e430c8dd5037713ec23f4179884e025427d8a06802706741158013041a05e46698d2b1a5209bc0fd861913864ab411641798442090c2ad804d037605e41a6829b18bd090e6f28c5b0d1205dc6f38299069a330a110c7110e261c143cf9279022233fa106cd0d1882361408887a50099082e28a85190e963cc403741fd9b420db45e941cd8a0233e20ddc55b009a3cbc61440e58b1e163407c809d004a151c2a285411a6a358466d819d24f21c0c3ce80e5039e2e641b68d3d1aaa10b42138b6f1aca13ec30c809481cb34240888d65085a10c407240f9813a009419a8d490a8e009419a809d0a8649d42a28d790a8236ec2c680f9098a06ec7388003039a05643fe8ebb182107362c685430a82151c19a8025013a03e42a284c503764ab445982ef0482489c1288a0e837739c41478f671b7649d43fe40f9813a163403c409d813a140c07c4107852a0ee207cc09d0a0a02742a18541004a0cd42a385450b1a163c29984c50d9a0e3407c8d711b5a34fc0dd80bb041a08c40838ad905b62aba0ddc003033a07d4837870b0e861c1c3cd8d3f1b5a09bc0178da903760dc434486551b5e16f4359859f1b5506ee2d8823115b62a2416d8107156103e626286cd000601d46d48d71176e056491f8c0e813b163c01285430b1a025404e82f50d8e06ea04ec58d01f21b1c04e810081f300942a0858d01f232240e641bb819e001c124834b05ce06ea0e6c09504820efc28e811a82b310040fe820a829b08846bc40e59a7a342466d91ef187d03462808d22815b34541b68b868053140401440498a02355201cc2751d3d00a6357869f06da366a012c5410b1a075c02480250052030401c8bce805301242c6803901a200940568049005207340eb8547033a2e1c5bc92790e061e24026842d17a503460608025809200a4217858d004a00e462840258b1e1634024802901ca03440e68ef7085e151c29980390a0212c46168c311852124c0fd802518bd)) (q (ReplayFast.packedGroup 6 0x6600c80068327094c003413d827a001a0c7d293000d063634f80068313395c00341838fae001a0becf17000d05ee7cf800682df0854003416d8b4a001a0a9c5ff000d053e80f8006828b206c0034143998a001a0a0d29d000d04fe84a80068267427c003412fa0fa001a096cbe9000d04a67688006824f12ac00341258d92001a08dc6c5000d045e0a08006822b1b4c003410188c6001a07dc461000d03de22c800681d7141c00340dd8a0a001a06ac4ff000d033e27e8006818f137c003409f89ba001a045c4db000d021610481971b6d01e6238817c80e3001c75a803105523962032c24111e901160038f33173630aa01fc00709be05040f4801700f2027c0638065055a00fc84a910b222e205c03880071e9a0bdc0858515010a14041c082b2807f027c0f48123040e00fc02240658fc2001c03c805b00ca005c04f818d05ee42540458084818f001c04f8079002e137c06390952216445c94580cf01aa063403282f7010a12ac280837b0359035600380cf102e2bb42378f4d054e14542b485010581033e7b5806915d9031e06381e91dc5031e04f80790012004423780d3018e07247a640c78ae615d425440ab800e0e3c75940a588ba001a04fc00700f206040a083432326037415c8f47031218448098e430a06001c26f887e813b24842d88928812b2d943118b62811b140c003408b8a06043203cc1e900f102266558cbd08ea318a03cc343045101563318006809f1404003404d9cb2001a025c0070a0600aa022c1e91f9e384a015c007030a11140d540178286001a00ac5990026164a007c3e904e5001e02a80071e22001c19e837706120402003c0cf000e0b8409f82e3001e00ac005400f819e003c044825b002e00541cb40178112003c12d80790d8e0a14170883b011d005603c86c7002e0252007c12b028a001e03c8351069e025406782e3001e022c00a80ef009a3d1c337800704920c841a586970646095c3b581e5044d001e7a380cf05c6464c92a80070bd2328a007c00f05c6025406780178b52023200ac2e3012a033c045841b07f60924192841d2326095490483f2801f025406782e3001e0054120804f023500560c18095019e092416b834a801f012c03c8351001e005c1df80152042087435987e8801f003c09f827500b201f40f18263009601e41a8834f012a033c0968017077e060479d821f058e03dc13d82c507aa011200bc04b05c60254067809c801f012c1718095019e003c00b808b013b489c046c2410235005e007804b00f20d4406783bf011604fc0c0816d03c2076480b8275095a005a007c04b05c6060c078807906a2033c007813f16ba042c13a804d0302489c812404d812a0904067811a80970b8c0c18095019e093c025400f801e04fc1718183028601cc02682bf09d60af406782e501aa030409786fb0ec6023415d404d813a003c09f804d0216029404f81230321027e007813f009a042c04f8143033e01d2052c00f027e0134085809f01aa050c03a819f019a031c5f2409f813a01b400b8123014a02aa026c09d0286003c03a806d027e033c179804d022e029409381230342030404f8c20814b045c06a809d014a049407580c717cd02960638be2809b050c179809d001e01d403682e3015603ec052826501d61eb422f84e3244e1794174804c81f70bcc0a180ab019e0274007807500da04fc09380c11872027e3d69227013d03ae04e800f027e029414481288157027403680aa81ab02740a1800f00e60b8c0c1806d027e03b408a844f08f20bcc055c08521ed027e13a87ad1dae06041f484570e7e076204ec143001e12b2045c2e705be106a025c2e5057a1f7c15d402b850a1f7c047400f8286033c007802b0116050c03682e3000e17a40a784b307a6117c03c8095105a030462980c70c462f7483c8c56801f00ac0a182e3019e003c00385e9029d00ae0158143027e0b8c05380cf058601cc15f82e5057a0aec07192091fd220f418581330f7d003e0a180cf05c6022c03a85e9000e0b0c240800f0796117c1e083d305f634cc6ad8d3b0aae063c025838b0e9238c47a0807305ca318415e402b8286022c259802b013a138c1f484570812228c0b7409d8056050c04584b3013a117c2c88237028601b441687b71e3d027601583370286033c17185e9000e022c259806d027e01e41a88247013e04941c785a91e8e123c80082130cf2132c79d8473085603dc04e409f828601e41a88095066e033c045806d05c6031c0668f47013e125c43282e90bca12fa04fc5a91e8e18444458497201e0c5c10283d3085607040938c1d0c3a3062015c143019e0b8c04584b300da04fc7f389ab02360e3c01580ab08be164411a87b7070220b423b402b89c600ac88583e908ae102439f8efd03b207741a8859100f1022e03a80d50116050c036813f019e03ac07d838f0b5249647f3809f0e1a068408281e681f7022c2d480eb0286121a075c143019e01d406a808b00da0b8c09f82f3005603ec0a9816d03023f9c1c780eb06ad05b60ec81e1007e405a0a9c2f300ea01b40d08105018e054c76c8ed7030247d20a9d0e508be0ba42f28c1281f7022c06a80750286033c09f9227013e0684082919b1db226a40cc409f827e26aa015c2f3027e027c051910b135600ac107409f89c604fc17980fb15be04a41a4809f00c2) (ReplayFast.packedGroup 6 0x18fa016c027000232b46608347070a2d9c7088cb0804f00046568143025d0006013802d011600041b28445074607745b3856700e2079400a402781e600b400083d9025d000601380008173015c06840278c4e3302000c445042e330401683f500022d9c01382b6800300b4097802d07ea33042228217078e0004658402d805a32fa043c02d088a03ac71d854502a204a2016c02d010e2d9c1a383a31982144c6564087805a021c02e8f1d01962faa043c445196207741c28e3b198100b60a18cad01e60f641e38cc11962189c00083fd17d603146148057010e0a8c77c8117102e067405c802d007e43141118c9a82a301044074143879e0f2c65c80f3819a2d9a058c04f197d0206093819e805f00bc0408151028500be01c80830102004c0eb815909c2020c04081cf03aa075c0ce810b016232bc6558c9f192632641b1835f005e14fc65980f30e221c140ab8ced20de32ec5f381f5022b104c91f40f3810606747d386990422309a058c09b09c102863bc82d8810301a40278080813703c4079891304a2086a040c06901ba0722034c20d02f1018e176874a808734fc0468d48804302840b0802100c604cc0028393008601a41cd81fa80d3152c60240438a320dfa010c069014206740b08f4b02ca0dcc1c880f70332008423885310776010c0408b7b06a202c41f482dd112e1ffc0dd8cf6804302840b0819d1e960594034804301022dec1a883750042045404d8170822b058403480a1033a3d2c0b283750042010c0408b7b06a2351408a884302bd04560ce84f88163058403480a1033a3d2c0b2839106ea0dcc040804307d2022c08a8b7b03320bf40d18e990c96099c05881a90bae13e20d4c069022a067405081611e960594021808116f60bf41ba83e9011603dc1c8837303463a640cc864b04ce02c40108f77013613e20d1c0f70b8617dc31e416582c202841f4808b02ca3e1c11041658086067405081611a3e020602e808082c3028407b808b033a1d841da816100d203dc046820282c30674050856703e102860ce816f014208247468160814301a4046816d033a109407b816f00d206740c2862f014101a60ce812f008603dc034816f02ca06a4746816105023e2426681a3043e0e1437f8b72835304bc0ce8165095e01a40b6804301ee022c7bb82090546005c7ba8f891bee084c0d782ff0332123c0f381230f450596034816d025e010c07b808b033a05947bb820905460f340d44165825e01a40b78043033a3a340b083cf035105860b680f701161d84151823480d304bc18f83e9011601a40b083bb04390586097819d063e010c07b808b0ec2091c79a912080d304bc021819d21b2066411b83c50351010e0ce82531ec606cc0b2819d02e20674129806904aa02042ba81f1008603dc045822502c203aa112c19d04a609547b183e901160eec7c3822484ab0674129808b01ee01a42ba81f10ec209541f48f8716de0f1c021808d238d095679a820283e307c47b98e530a8208220d9c19d04a606cc7a5819d0366094c2ba80f7011608243b085411ee2150412a80f7011603ac1eb905a84ab3c0c12941b3833a010c129806901ee022c0d980811e6a1d82021c2530086091a129c16d17de05ba126c1d705fd047e1ee811e848f0824835804c8023425c0088e5e844b2dbc0b6822502dd090e04f8f7e8483159c00a4139875a380409c423fa00a066211cc46d095d08de23784ae82131244084422f8196306a011c22f003f1804092801f0402008a117c601024a456a061c873017e030c599422b9cda03aa0d2cc15220a302a0d1c1a3034907266cd81c91afd08a608f84c70309089e6d28dc1072a2f520d2c1a516d9088604581fb042b10547ed821500120014145421f872a068a10ec28b0331083e0fd8b2e80e3017466a807102650836107820c843712ec55a80ef1281085e65c83a119810836046820c83bb0774658421588163412109c213059a085404681e8842b12546678389165e1454099837f00121caa107c08d041e0d8c1d08d9c841b063c1068db684273a0c293823483d308540f48213072a2f2a10acdb71b1e0e745df4213870a07a2107c18f1ade0e146c0420d86ce363a105c05d10da3352104c08b01ee3a02103c0f703820fa40458f8703f508166fa853c83fb12340cc41fb825a066401e837f0a32145433b41f3806e3e5a0f8c56701ee04bc1f490611e96418a0f4cd9d068e2ed20f3c2ff11320bf20f2c00f038107866e58d7f074236c20efc563002907766568363197106d603681b5068e133a06ac063060d012e06e81dd011a012c682811e8097077402585410c66035406e829d00ae03920eec08d01ba07740ef805d1e3a3da409f41df9a0a080a0eec5670c660052025c0dd011a05e4442804a8063047c018811f03b33ad40b6411f823e07645cf83631751076608f8395074635aa0e6c0dd0091070e0f88a51047a070a0e4c3671b95058e0b1801303bd06e60dc801509922a6a0dcc01502a206e20e1cad9046202ea0bcc1791ae235ac1c28d7a82f305e46c383671b4d05e61b183a11b21001e0bc80068383131400340f981f2001a024c049000d00a6014800683770aac00341b19cca001a0d6c6af000d02d605a800683571ed400341a7862a001a0d0c721000d067e3758006826f04dc003419984fe001a0cbc1b1000d))) (q (q (ReplayFast.packedGroup 6 0x138409580e10052057493880e30e6a1bc408e80ed001e023406e81b9000a012e0078075009605e2014c0a109c204fc06080a309aa02e4576808300f60dec1cd80290469030603480b3848a05f40a840698142138409580c10295012e06e808d004a012c5db913f01664a3403440f7835a2efa060c0c70236002407c824302fe009401880ba814304ac24080a101ee052a050c2eb2262146c94f80a106060574060813501b205f40bb8e0102a1028607880a124bd03de08d817d01fd00260cc83e901ee022c08d8145000a050481585491d3212bc2e38009070d015e1409210800b015c0028006826f1acc09b41c1818e048c051840d1e0e097c1494139818e0fac2654023804604e2016c0230059026e011809a805f008c01741bf804609020dcc023037106ee01181c2836b008c0ef40158046005204ec0230139009601180248367008c1d84177804605da06bc02301ad061e01181868363008c13b41af80461e520d5c02310e106a60118fa0834f008c61141a3804617820cdc0231e15065601190a28327008c675418f80461eea0c6c02310f1062601185e481b3008c06c418580462a7a0bfc02315b105ee01189fe82f3008c58b416b804629420b2c02312910586011892882bf008c51b415d804608b20acc02313d9055e01189c282a3008c506414f804623b205dc0230175052e0118ae6828f1114052812c82630924471412d82f600c207fc10b01fe000205ac03f135604ba02bc19907d2031c040868321c211b41198152807b0d940558230806f380401f4035809e36da018c231031a063c6b8402b8aee02ac12c401191aa397a004c037006a14c41c8816e800f03dc015800720ba01342958030800f008c07b800702de077c0c24007804603dc0a0808b0482080c7398fdb0332002424d801108da0e641aa85cb000d00ae0118209025a3dd401e81470056066410780b508de0e6c02b87d10261051e096852b025a082401e81d8824b008c0984005895e03dc1f4808b03323e1c817846d016a04948d380051db104160938105229902c616f80b081030204093808b07d22af4204838f022e43848e281be82870204007402981ba00a2097c5c1036104a6581822881870cec061412581ee217a08ac0f70e4d00261ba80088213036c0844045879a011200fc01f076d044e052887a8023126400840ab824e02aa087c01f1cdd03ee052914e81e702948d740eb81ee45da06ac01f1361034600f898e819f19247c640b9818e445a03dc01f0b31008e07d8601024a3bb410081890456008c2578493088206ac0bd8de9003e19e403d814f01723b9a061c18105060bc412e84371d0e17b205ec14d1c6e07a2058c19506023eca048c0dd0359021e0468bb680ff0164072407d9b4e03746e54079814a481a002c00508da049c0c18079011a3dd407b81e880f3049c0b780f7046a158c1f480f720c608d4274801480e343640f1406f818e3dbc2068e9880d701ac061887301922d22035c0c317bd0176063810e804f03c40134009801200147b04057807a052a028c123032500de2388198806b022c03c8e76806701ac0374027811a0002007c037006a009c0078001010606740198fa50396013c0e4842d00ba3c746e58c1719f23e4c38187891baa348c0288f0e806700dc01a8027001e015c0198847009e072202bc035009e066a01bc035009e003c04181d70336003c04181d5006600d44238eb500fe00d4013800f009e366c0c68cf91a46314494291ef03ea07e46e88115182d00d6013800f010600d40ea81cf006e3da402e805700e23da402b805d1b1e35e40018d1d189a4a140fc8123182101c603880c5188101c61b180bc806f003c041803503ae009c000888f033600dc038811318fe0d8c63d40719a7a0d8c69a403780ba0f2478e81a7028d00d60078083004e01a402e807d1ed23c7401a81e1019e00dc447820b0396024201bc027001e01a402e8f1d006e0e840658c06806f009c007806900ba3c74117402d85be0bac54f4027805a003c0138f53006e020c154807d1d6a016c04381d700e202c401b8eb50246051a038c00f006e0aa42a7807106f902c60588ce718fe34546228da301a23672058c0b1070a31346418d1d1b7e000c068c2050ab102c66ef8c551a4a33ec645853d0ac23cfa043c00f006e01f402d8083005a0f440ed407183b2003a016c00f02fe00dc15481d8804f003c07b882e801f009c0278027001e15dc0f4802d177e0e845d28071019e12bc682886d0c720092038c57700e207a2016c57707520d1c6bc802d00e307f4257400f800201d45df8bcb001e159c0588070801f009c25780751796003c5df8027010e2ed40d3816a810f0e0c038c51305a9003e03a8bcb004e2efc00782d50a8a021a007c02700ea2f2c00a8071001d02c62b485670aca00845c38bb5044e0a7c241806280e3022c2b3807101aa3d72007c567011607041f4862b001e0572043c16f0332077c11c85f680e30904045862b1eea3dda016c6450369009e03a8bc8800300040588cb88003009c0008cad028632fa013c027000232b40168cc1068e0e145b38cb103e632fa016c0270002021c6564027800232b4013802d0a8a01c46588395197e3aac5b34071805a009c0008cad0ace32fc3c180710c56081a038c02d0ace00046568027197e1e0c222808b042a) (ReplayFast.packedGroup 6 0x22c0e2833f003e005402c8e7505e2001402987f90d06350200ac33f04ba022c00a82ad05e20b243fc8683047d005603b8014803f3a7c072808300b60a0a007c10101ba3a7c0074001811a000200ec00302ca058457580d88003002408b9039009e007400f8001004a0084908812300460432010c01f2072013c00e84af079e0084091804c8043008409f402589c2045c04d40218042008e17880148043097414687f910a20b2a00fd039009e0074045810b003e375c03880210431007e81c804f003a042c257801f06e6008c09f928900d5008e091806f1d79007e00f9039009e0074257808b009a019c04c81090272082401081a31181007e81c804f003a12bc02283c5041220d40b7401d824e050c24a8e9f029a01140f440098006002408880550356000c03281608037073402140098006045c00480550355002600181170012027c4908161120a1134173811b028a05f4815903d1f160be40d488131c4a3a6435c84291a91006609380a5015604f41268d3e8013045c0044015800602dc00f4013803603da002c1810249000e0018013000900366a0800d072605b2009c01507d2004c24080a50256006400e8d410726017c21e401d824603840788001003a02348278cb317ce1bf406490ae803304fc00a910b002603c424080c70032067c0008021214e008c0d7870f0331008e0cf80a504120f34042402187d2167200cc01522160fa400980f109020294063808d0032063c2ce8023196500660098015002e066423480f5011a442c1f4825101e21204052812b003200841b98419004a22bc6e786251b59009620c910b018e3af412f82930522070408581d303a2064404a40218042120410481af070e036c65e808907b622bc10c8a98803304ac00440158026120409580a5002a0094085801704a2009c19f80190bd222bc09f812b04ea042c11d8097007e2134017808d1b5a00b4627402f9b7e3174016c44d015228ba013c48104ea042c09f823b09aa00b40be8e75004d00b626a825d05260a4483581ff0562435a013c9ef03363e540878203011a0212012c01704a203c4000808d1966046c2268acb15a6195465e81a70047189465d401d811a048c65980bf17cd0056070801301e21204052812b0046005409183931a820072011c4810256009c6a08dd700be0234091806a802b03840788481014a04ac0918015003b2f9c65980c9017e04643bc904e802b09d46eb85c880270294063812b001603e41c78127002a00b40098023016a00740124023818e03e40168127071e029405c813f0b92025c02c85ed1c9e464c3d7812e8027002c0958015002e049406380f9023606240168017024e0e3c0528f470c2216a43058e0901e603ec77a802307e2017c2e48ed721b20174009925b037900b61c7813702a5009606980239dea46f42e440158016005c024400580060e940958075000a06fc0da816f002a1204011801b1c7602340174023801e09d401c81ad0179006e0488086802b000c00281bf036a05bc03d819d002601d41d2800b06f2006c00a807500c600cc0778331020602a4928401b837e06d40b780230276363c6cd83111769005601180150ad2006c6864023837e06d40b7808d032a06e200dc0150ad206fc063800f00fe02b2002c3a504b201f404680348007005c00d8003065a0bac8ac8cdf0eda138439a86f1000a01d408180d90b5208f40b5400585d61db439987c10e6237b48ac84e1065a337c09580a5071e049c00280bb09b23fd46ff817b02ba007406c8107014e04ba00ec0a500620712001c017003605fc32a80030f7e1f1400e86f10dba13846f6817f0256001405d8025024e008c01681b3023a1a54036857700f1008e2d4868302be054c054818a8007006c00b817f0caa135c090812b23a63fa48ba815902ba16ac07580bb028e000c01281c50062002c275802308d61bec42d87631f3900c61c781270d061284634919b094d0096012812c805309740e2833f0d0607ac2f682c88007005c00d817f0caa45d48e981590b5603ac05d85b70b5e3ee40a38fe902ba0c0c0c6812b005a03640d980b10cde19cc3388f470dae057c38180a902ea055408380d10dfa056c3788003019a0472011c01d22b242dc8278fd3030a029c0af8611006e04cc0ac8ff5017500768ac80f10f7e1f146f686f1216e413c7e985b3030a029c0af80d10c2240c200dc01b002e028427080c701f2049c1c780a500d204ac01d8029024600740368079023e151402080050701007609380a505d60cb4354801d02ba036401182f1008d00a600b8069065a0284270804b00621aa400e815d00520362025c01701421384024c12b000900ee08d81788063049c06380f9071e0294036807302360354094813e8053008c26a80b2803b049c175832d01de047437786f11bda1c8c39a81072332029c1818e4b0225006e00b806905d60cb4050812b00ea007406c80ef02061bbc37986f10dea37b439187530e6a041c7489199048a092c16980a9018a12f4182830302ba0a8415281490066157c34c8671075600ec388871306ca15dc197879900361e7c28685a10b5614241048031009606ec0c38ef502d1007603a806905d6028427080c103ee0c6c18e815d0052048c074823d004601440c180c305e202ec0ab81770fce012400e40c180ea01a4175832d0142)) (q (ReplayFast.packedGroup 4 0x11348ba87c50eca093c466800f05a2001412e8e87000e381c23d800b09821a9401488e2800f000c08b800f000a058412788cd001a038426a8006801f000c08b8161001224ac0008921011e195404e91750f8e093c46687590f8a1b74226800d09ae127c7f985770022038409f801b01260bc420289130cea003a008c0031256195404e91750f8a1d9449084d71c0e11f4007c03d001500360018001022e023c004800f12562414490816105ce038c06f87df089a0d941188019001500060018009022e0004047800d001f000c128816506b60572006c0030012045c000808f125624140b084d70fbe0b9c07180df06a6002c1b2802a8003000408b9039002a003c00980dd001a028c0cb910b01ce40e40458081022a0fa40cc804d09c2042c12f8011019e0e1c290801f06321adc0f7816f0552064c0e381b6803f210c1c980fd01960692006c0a3032e442c073903904ba07140f681eb1086221c0828393001a199c03080ae8027003c06e8166801f045c115819f088a003c03a8012802b00040cc804f011a028c264817300ae0682000c003022e023c0048001003a001e00180d70261001600182eb0b89000600080070012045c0008005020207140b882f1003e005481a401f88e62c0200ac1c505e2058c0298887065204e2002c25d2072) (ReplayFast.packedGroup 1 0x2e000c0048117011e0034000825102ca007466f824504ba06c48c9814e8003000c0068001022e023c004892b1242058404e865509ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26602 : (runProg 6 (evenMask 217) (s26602,get4 s26602 0) p26602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h80 h94 h103 h106 h124 h127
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
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,(R Z5492 u106 106),Z1128,Z1128⟩,⟨Z1943,Z6989,Z1943,Z1943⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨(R Z191 u76 76),Z4548,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1341,Z5621,Z1341,Z1341⟩,⟨Z2189,(R Z7265 u44 44),Z2189,Z2189⟩,(R u127 Z3043 127)⟩,⟨⟨Z556,Z5231,Z556,Z556⟩,⟨(R u29 Z1468 29),(R Z5800 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2479 80),Z7580,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3467⟩,⟨⟨Z967,Z5359,Z967,Z967⟩,⟨(R Z1763 u106 106),(R Z6811 u44 44),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2648 60),(R Z7758 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,Z5523,Z1190,Z1190⟩,⟨Z1974,(R Z7046 u44 44),Z1974,Z1974⟩,Z2852⟩,⟨⟨Z292,Z4615,Z292,Z292⟩,⟨Z1381,Z5661,Z1381,Z1381⟩,⟨(R Z2236 u111 111),Z7348,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5259,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z6541 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R Z7615 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3570⟩,⟨⟨Z991,(R Z5398 u106 106),Z991,Z991⟩,⟨Z1819,Z6842,Z1819,Z1819⟩,⟨Z2705,(R Z7793 u64 64),Z2705,Z2705⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4427,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5547,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7136 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4696,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1404,(R Z5710 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R Z7387 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5299,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1593 93),(R Z6741 u44 44),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z7706,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨(R u24 Z1007 24),Z5426,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1849,(R Z6863 u44 44),Z1849,Z1849⟩,⟨Z2762,(R Z7817 u64 64),Z2762,Z2762⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5587,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z7180,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2990⟩,⟨⟨Z459,Z5210,Z459,Z459⟩,⟨(R u12 Z1425 12),Z5741,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2363 109),(R Z7532 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3339⟩,⟨⟨Z923,Z5329,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6772 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7726 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3691⟩,⟨⟨(R Z1040 u88 88),Z5452,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1868,Z6906,Z1868,Z1868⟩,⟨Z2782,(R Z7845 u64 64),Z2782,Z2782⟩,(R Z4227 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5499,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1950,Z7001,Z1950,Z1950⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R Z5636 u106 106),Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z7280,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z560 u76 76),(R Z5240 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),Z5807,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2491 49),(R Z7587 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3493⟩,⟨⟨Z971,(R Z5366 u106 106),Z971,Z971⟩,⟨(R Z1788 u39 39),Z6829,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2664,Z7770,Z2664,Z2664⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),Z5528,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2006 103),(R Z7067 u64 64),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u8 Z308 8),(R Z4656 u106 106),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1385,Z5676,Z1385,Z1385⟩,⟨(R Z2241 u111 111),Z7354,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z5264,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u29 Z1554 29),Z6713,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R Z7629 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3579⟩,⟨⟨(R u24 Z995 24),Z5404,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1825,(R Z6849 u44 44),Z1825,Z1825⟩,⟨(R Z2731 u125 125),(R Z7798 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4447,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5555,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2044,Z7146,Z2044,Z2044⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z366 8),Z4716,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1409,Z5715,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z7492,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5308,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6747 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7711 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3644⟩,⟨⟨Z1018,Z5432,Z1018,Z1018⟩,⟨Z1854,(R (R Z6868 u44 44) u64 64),Z1854,Z1854⟩,⟨Z2769,(R Z7821 u44 44),Z2769,Z2769⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5594,Z1304,Z1304⟩,⟨Z2083,Z7207,Z2083,Z2083⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u78 Z502 78),Z5216,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1431 60),Z5756,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2386 45),(R Z7539 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3417⟩,⟨⟨Z927,Z5334,Z927,Z927⟩,⟨Z1725,Z6793,Z1725,Z1725⟩,⟨(R u113 Z2605 113),Z7733,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩,⟨⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6929,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2786,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4344 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5512,Z1148,Z1148⟩,⟨Z1964,(R Z7015 u64 64),Z1964,Z1964⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R Z244 u77 77),Z4584,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1356 u94 94),Z5645,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2219,Z7312,Z2219,Z2219⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u12 Z567 12),Z5245,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1483 29),(R Z5841 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2502 49),(R Z7598 u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3500⟩,⟨⟨Z981,Z5371,Z981,Z981⟩,⟨(R u103 Z1797 103),Z6833,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2673,(R Z7776 u44 44),Z2673,Z2673⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5535 u106 106),Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R Z7106 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2874⟩,⟨⟨Z343,(R Z4668 u106 106),Z343,Z343⟩,⟨Z1392,(R Z5691 u106 106),Z1392,Z1392⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7369 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R Z747 u16 16),(R Z5278 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z6726,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z7690 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩,⟨⟨Z999,Z5413,Z999,Z999⟩,⟨Z1834,Z6853,Z1834,Z1834⟩,⟨Z2748,(R (R Z7802 u44 44) u64 64),Z2748,Z2748⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4470,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5568 u106 106),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2049 8),(R (R Z7157 u44 44) u64 64),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u1 Z408 1),Z5199,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5721,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z7498,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3305⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1651 80),Z6756,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2557 113),(R Z7715 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩,⟨⟨Z1029,Z5439,Z1029,Z1029⟩,⟨Z1860,Z6878,Z1860,Z1860⟩,⟨Z2773,(R (R Z7826 u44 44) u64 64),Z2773,Z2773⟩,Z4199⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4531,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1327,(R Z5601 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z7245,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u12 Z519 12),Z5222,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1441,(R Z5770 u106 106),Z1441,Z1441⟩,⟨(R (R Z2457 u16 16) u44 44),Z7543,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3434⟩,⟨⟨Z934,Z5340,Z934,Z934⟩,⟨Z1737,(R Z6799 u44 44),Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R Z7741 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3724⟩,⟨⟨(R u93 Z1083 93),Z5468,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6958 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2811 u39 39) u63 63),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1158 24),Z5517,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z7024,Z1969,Z1969⟩,(R u24 Z2844 24)⟩,⟨⟨(R u78 Z282 78),Z4603,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1368,(R Z5656 u106 106),Z1368,Z1368⟩,⟨Z2229,(R Z7325 u44 44),Z2229,Z2229⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5253,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5853,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2508 113),Z7606,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3547⟩,⟨⟨Z986,(R Z5383 u106 106),Z986,Z986⟩,⟨(R u103 Z1808 103),(R Z6838 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2679 u124 124),(R Z7780 u44 44),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5540,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u103 Z2022 103),(R Z7121 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2887⟩,⟨⟨(R Z347 u72 72),Z4687,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,Z5698,Z1400,Z1400⟩,⟨(R u45 Z2299 45),(R Z7376 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u80 Z756 80),(R Z5293 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6735,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2529 49),(R Z7698 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨Z1003,Z5421,Z1003,Z1003⟩,⟨Z1845,Z6857,Z1845,Z1845⟩,⟨Z2754,Z7808,Z2754,Z2754⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z5575,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2058 103),(R Z7166 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z446 65),Z5204,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),(R Z5734 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2337 45),Z7516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3326⟩,⟨⟨Z907,Z5323,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6761,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z7719,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩,⟨⟨(R Z1036 u88 88),(R Z5447 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,Z6893,Z1864,Z1864⟩,⟨Z2778,(R (R Z7831 u44 44) u64 64),Z2778,Z2778⟩,Z4211⟩⟩,⟨⟨⟨Z183,Z4537,Z183,Z183⟩,⟨Z1333,Z5606,Z1333,Z1333⟩,⟨(R Z2158 u44 44),Z7254,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 Z3037 127)⟩,⟨⟨Z550,Z5226,Z550,Z550⟩,⟨(R (R Z1462 u76 76) u124 124),Z5784,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7551 u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3460⟩,⟨⟨Z958,Z5348,Z958,Z958⟩,⟨(R Z1759 u106 106),(R Z6805 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u60 Z2639 60),(R Z7747 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3756⟩,⟨⟨(R u24 Z1107 24),Z5477,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1931,Z6984,Z1931,Z1931⟩,Z2817,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4326,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1131,Z5494,Z1131,Z1131⟩,⟨Z1945,(R Z6991 u64 64),Z1945,Z1945⟩,(R u127 Z2822 127)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4555,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1342,Z5623,Z1342,Z1342⟩,⟨Z2209,(R Z7271 u64 64),Z2209,Z2209⟩,(R u127 Z3044 127)⟩,⟨⟨Z557,Z5233,Z557,Z557⟩,⟨(R u29 Z1469 29),Z5802,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u80 Z2480 80),(R Z7581 u44 44),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3488⟩,⟨⟨Z968,Z5361,Z968,Z968⟩,⟨Z1765,Z6812,Z1765,Z1765⟩,⟨Z2651,(R Z7762 u64 64),Z2651,Z2651⟩,Z3762⟩⟩,⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨Z1191,(R Z5525 u106 106),Z1191,Z1191⟩,⟨Z1975,Z7050,Z1975,Z1975⟩,(R u24 Z2853 24)⟩,⟨⟨(R u78 Z293 78),Z4616,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1382,Z5667,Z1382,Z1382⟩,⟨(R Z2237 u111 111),Z7350,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5261 u106 106),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1507 29),(R Z6543 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),(R (R Z7617 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩,⟨⟨Z992,(R Z5399 u106 106),Z992,Z992⟩,⟨Z1821,Z6845,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z7795 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4428,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5549,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7138 u44 44),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u8 Z360 8),Z4703,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1406,Z5711,Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R Z7394 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5301,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6743,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2550 113),Z7707,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩,⟨⟨(R u24 Z1008 24),Z5427,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1851,(R Z6864 u44 44),Z1851,Z1851⟩,⟨Z2763,(R Z7818 u44 44),Z2763,Z2763⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4514,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5589,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R Z7181 u44 44),Z2067,Z2067⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u12 Z475 12),Z5211,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 Z1426 60),Z5743,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7533,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3341⟩,⟨⟨Z924,Z5330,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6773,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z7727,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩,⟨⟨(R Z1041 u88 88),Z5454,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1869,(R Z6910 u44 44),Z1869,Z1869⟩,⟨Z2783,(R Z7847 u64 64),Z2783,Z2783⟩,(R Z4228 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5501,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1956,(R Z7002 u44 44),Z1956,Z1956⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z227 65),Z4572,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z5638,Z1353,Z1353⟩,⟨(R Z2214 u44 44),(R Z7282 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z561 u76 76),Z5241,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z5809,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),Z7589,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3495⟩,⟨⟨Z972,Z5367,Z972,Z972⟩,⟨Z1789,Z6830,Z1789,Z1789⟩,⟨Z2666,Z7771,Z2666,Z2666⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4386,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),Z5530,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2007 103),Z7087,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2867⟩,⟨⟨Z340,(R Z4659 u106 106),Z340,Z340⟩,⟨Z1388,Z5678,Z1388,Z1388⟩,⟨Z2273,(R Z7355 u44 44),Z2273,Z2273⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,⟨(R u29 Z1555 29),Z6720,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R Z7631 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨(R u24 Z996 24),Z5406,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1828,Z6850,Z1828,Z1828⟩,⟨Z2734,(R Z7799 u44 44),Z2734,Z2734⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5557,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2045 8),Z7149,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5196,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1410,(R Z5718 u106 106),Z1410,Z1410⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7493,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5313,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1638 80),Z6750,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2554 113),(R Z7712 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3647⟩,⟨⟨Z1023,Z5434,Z1023,Z1023⟩,⟨Z1855,(R Z6873 u64 64),Z1855,Z1855⟩,⟨Z2770,(R (R Z7822 u44 44) u64 64),Z2770,Z2770⟩,Z3879⟩⟩,⟨⟨⟨Z139,Z4520,Z139,Z139⟩,⟨Z1307,Z5596,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z7240,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5217,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5757,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2395 45),Z7540,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3418⟩,⟨⟨Z929,Z5335,Z929,Z929⟩,⟨Z1729,Z6795,Z1729,Z1729⟩,⟨(R u113 Z2612 113),(R Z7734 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3718⟩,⟨⟨(R u93 Z1076 93),Z5459,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z6931 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4347,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1149 24),(R Z5514 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1966,(R Z7017 u44 44),Z1966,Z1966⟩,Z2840⟩,⟨⟨Z247,(R Z4595 u106 106),Z247,Z247⟩,⟨(R Z1358 u94 94),Z5648,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2223,(R Z7313 u44 44),Z2223,Z2223⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u12 Z568 12),Z5247,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1489 93),(R Z5843 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z7599,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨Z983,Z5373,Z983,Z983⟩,⟨(R u103 Z1798 103),Z6834,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2675 u124 124),(R Z7777 u44 44),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4403,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z5536,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2015 103),Z7118,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2877⟩,⟨⟨(R u103 Z344 103),Z4675,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1394,Z5693,Z1394,Z1394⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7370 u44 44),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z748 u16 16),Z5279,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R Z6730 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z7694,Z2522,Z2522⟩,Z3615⟩,⟨⟨(R u24 Z1000 24),Z5418,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1837,Z6854,Z1837,Z1837⟩,⟨Z2749,Z7803,Z2749,Z2749⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4471,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1223 24),(R Z5570 u106 106),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u8 Z2050 8),Z7160,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),(R Z5201 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5723,Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R Z7500 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3310⟩,⟨⟨Z883,(R Z5320 u106 106),Z883,Z883⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6757 u44 44),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2558 113),(R Z7716 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩,⟨⟨Z1030,Z5441,Z1030,Z1030⟩,⟨Z1861,(R Z6880 u64 64),Z1861,Z1861⟩,⟨Z2774,(R Z7827 u44 44),Z2774,Z2774⟩,Z4203⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4534,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1328,Z5602,Z1328,Z1328⟩,⟨(R Z2133 u106 106),(R Z7247 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3008 60)⟩,⟨⟨(R u12 Z522 12),Z5223,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1444,Z5774,Z1444,Z1444⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7544,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3436⟩,⟨⟨Z936,Z5341,Z936,Z936⟩,⟨Z1750,Z6800,Z1750,Z1750⟩,⟨(R u113 Z2616 113),Z7742,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩,⟨⟨Z1091,(R Z5474 u106 106),Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R Z6970 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2812 u39 39) u63 63),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4354,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5519,Z1167,Z1167⟩,⟨Z1971,(R Z7026 u64 64),Z1971,Z1971⟩,Z2846⟩,⟨⟨Z283,Z4604,Z283,Z283⟩,⟨Z1369,Z5657,Z1369,Z1369⟩,⟨Z2230,(R Z7331 u64 64),Z2230,Z2230⟩,Z3158⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5254,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),Z5855,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z7609,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩,⟨⟨Z988,Z5384,Z988,Z988⟩,⟨(R u103 Z1809 103),Z6839,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2680 u124 124),(R (R Z7781 u44 44) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1208 24),Z5542,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R u103 Z2024 103) u111 111),Z7122,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u8 Z354 8),Z4688,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1401,Z5700,Z1401,Z1401⟩,⟨(R u45 Z2302 45),(R Z7378 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u80 Z758 80),(R Z5294 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),Z6737,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z7702,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z1004,Z5422,Z1004,Z1004⟩,⟨Z1846,Z6858,Z1846,Z1846⟩,⟨Z2758,(R Z7811 u64 64),Z2758,Z2758⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),Z5577,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2059 103),(R Z7169 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2965⟩,⟨⟨(R u65 Z447 65),Z5206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1420 60),(R Z5736 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2357 109),(R Z7521 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩,⟨⟨Z920,Z5325,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6763 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z7720,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩,⟨⟨(R Z1037 u88 88),Z5448,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1865,(R Z6894 u44 44),Z1865,Z1865⟩,⟨Z2779,Z7833,Z2779,Z2779⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4538,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1335,Z5612,Z1335,Z1335⟩,⟨(R Z2159 u44 44),(R Z7256 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3038 127)⟩,⟨⟨Z551,(R Z5228 u106 106),Z551,Z551⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5796 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2472,(R Z7556 u64 64),Z2472,Z2472⟩,Z3462⟩,⟨⟨Z959,Z5352,Z959,Z959⟩,⟨(R Z1760 u106 106),Z6807,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2642 60),(R Z7748 u44 44),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3758⟩,⟨⟨(R u24 Z1108 24),Z5479,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,(R Z6985 u44 44),Z1936,Z1936⟩,(R u127 Z2818 127),(R Z4287 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4327,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5495,Z1140,Z1140⟩,⟨Z1947,(R Z6994 u44 44),Z1947,Z1947⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4563 u106 106),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1343,(R Z5633 u106 106),Z1343,Z1343⟩,⟨(R Z2210 u44 44),(R Z7274 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3049 u124 124)⟩,⟨⟨Z558,Z5236,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5803,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2481 80),Z7582,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3489⟩,⟨⟨Z969,Z5363,Z969,Z969⟩,⟨Z1773,Z6815,Z1773,Z1773⟩,⟨Z2660,(R Z7765 u64 64),Z2660,Z2660⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨Z1976,Z7060,Z1976,Z1976⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z296 u72 72),(R Z4651 u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,Z5668,Z1383,Z1383⟩,⟨(R Z2238 u111 111),(R Z7352 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3183⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5262,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1509 29),(R Z6601 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),(R Z7622 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨Z993,(R Z5401 u106 106),Z993,Z993⟩,⟨Z1822,(R Z6847 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z7796 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3825⟩⟩,⟨⟨⟨Z87,Z4432,Z87,Z87⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5552 u106 106),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2030,(R Z7144 u64 64),Z2030,Z2030⟩,Z2893⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4704,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1407,Z5712,Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R Z7396 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5303,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6744,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2551 113),Z7708,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩,⟨⟨Z1009,Z5429,Z1009,Z1009⟩,⟨Z1852,(R Z6865 u44 44),Z1852,Z1852⟩,⟨Z2764,(R Z7819 u44 44),Z2764,Z2764⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4515,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5592,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z7183,Z2070,Z2070⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z484 u14 14),Z5213,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u12 Z1427 12),Z5745,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7536,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3395⟩,⟨⟨Z925,Z5331,Z925,Z925⟩,⟨Z1712,Z6774,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z7729 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩,⟨⟨Z1042,Z5455,Z1042,Z1042⟩,⟨Z1870,Z6924,Z1870,Z1870⟩,⟨Z2784,(R Z7850 u64 64),Z2784,Z2784⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1146 u94 94),Z5504,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1957,(R Z7008 u64 64),Z1957,Z1957⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R u65 Z232 65),Z4575,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u94 94),Z5639,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2217,Z7284,Z2217,Z2217⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z562 u76 76),Z5242,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),Z5812,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2495 49),(R Z7596 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3496⟩,⟨⟨Z979,Z5368,Z979,Z979⟩,⟨(R Z1791 u39 39),Z6831,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2667,Z7773,Z2667,Z2667⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),Z5532,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2009 103),(R Z7094 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2868⟩,⟨⟨(R u103 Z341 103),(R Z4660 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1389,(R Z5688 u106 106),Z1389,Z1389⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7361 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R Z745 u16 16),Z5272,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z6723,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z7688,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3595⟩,⟨⟨Z997,Z5408,Z997,Z997⟩,⟨Z1830,Z6851,Z1830,Z1830⟩,⟨Z2737,(R Z7800 u44 44),Z2737,Z2737⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4452,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1219 24),(R Z5566 u106 106),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u8 Z2046 8),(R Z7151 u64 64),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5197,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1411,Z5719,Z1411,Z1411⟩,⟨Z2329,(R Z7494 u44 44),Z2329,Z2329⟩,(R u127 Z3300 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z6751,Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R Z7713 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩,⟨⟨Z1024,Z5437,Z1024,Z1024⟩,⟨Z1858,Z6875,Z1858,Z1858⟩,⟨Z2771,(R Z7823 u44 44),Z2771,Z2771⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4527 u106 106),Z141,Z141⟩,⟨Z1321,Z5598,Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R Z7241 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z512,Z5218,Z512,Z512⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5759,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2435,Z7541,Z2435,Z2435⟩,Z3427⟩,⟨⟨Z932,Z5336,Z932,Z932⟩,⟨Z1735,Z6797,Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z7735,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3719⟩,⟨⟨(R u93 Z1077 93),Z5460,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6948,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2808 u39 39) u63 63),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1154 24),Z5515,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1967,(R Z7020 u44 44),Z1967,Z1967⟩,Z2841⟩,⟨⟨(R u8 Z263 8),Z4599,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1359 u94 94),Z5653,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2224,Z7317,Z2224,Z2224⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u12 Z573 12),Z5249,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),(R Z5845 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z7604 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨Z984,Z5378,Z984,Z984⟩,⟨Z1799,Z6836,Z1799,Z1799⟩,⟨(R Z2676 u124 124),(R Z7778 u44 44),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4406,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5537,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2016 103),Z7119,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2880⟩,⟨⟨(R u103 Z345 103),Z4679,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,Z5694,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z7373,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3244 127)⟩,⟨⟨Z750,Z5281,Z750,Z750⟩,⟨(R u93 Z1580 93),Z6731,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z7696 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨(R u24 Z1001 24),Z5419,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1840 u44 44),(R Z6855 u64 64),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2750,Z7804,Z2750,Z2750⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4487 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5572,Z1254,Z1254⟩,⟨(R Z2051 u39 39),(R Z7162 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z440 65),Z5202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z5732 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2334 45),Z7514,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3316 u124 124)⟩,⟨⟨Z905,Z5321,Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6759,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7717 u44 44) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3660⟩,⟨⟨Z1031,Z5443,Z1031,Z1031⟩,⟨Z1862,(R Z6883 u64 64),Z1862,Z1862⟩,⟨Z2775,(R (R Z7829 u44 44) u64 64),Z2775,Z2775⟩,Z4204⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4535,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,⟨Z2156,Z7248,Z2156,Z2156⟩,(R u60 Z3009 60)⟩,⟨⟨Z531,Z5224,Z531,Z531⟩,⟨Z1450,Z5779,Z1450,Z1450⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7545 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3437⟩,⟨⟨Z941,Z5346,Z941,Z941⟩,⟨Z1751,Z6802,Z1751,Z1751⟩,⟨(R u113 Z2617 113),Z7743,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩,⟨⟨Z1095,Z5475,Z1095,Z1095⟩,⟨Z1924,Z6982,Z1924,Z1924⟩,(R u127 Z2815 127),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z5521,Z1186,Z1186⟩,⟨Z1972,Z7031,Z1972,Z1972⟩,(R u24 Z2847 24)⟩,⟨⟨(R u78 Z290 78),Z4607,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1376,Z5658,Z1376,Z1376⟩,⟨Z2231,Z7345,Z2231,Z2231⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5256,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z5858,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R Z7611 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩,⟨⟨Z989,Z5386,Z989,Z989⟩,⟨Z1815,Z6840,Z1815,Z1815⟩,⟨Z2681,(R Z7786 u64 64),Z2681,Z2681⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5544 u106 106),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R (R u103 Z2025 103) u111 111),Z7125,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4694,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1402,Z5703,Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R Z7380 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z5296 u106 106),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u93 Z1591 93),Z6739,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z7704 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨Z1005,(R Z5424 u106 106),Z1005,Z1005⟩,⟨Z1847,Z6860,Z1847,Z1847⟩,⟨Z2759,(R Z7814 u64 64),Z2759,Z2759⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4499,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z5579,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),(R Z7171 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2971⟩,⟨⟨(R u65 Z452 65),Z5208,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1421 12),Z5738,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2358 109),Z7523,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3333⟩,⟨⟨Z921,Z5327,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6768,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z7723,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3689⟩,⟨⟨(R Z1038 u88 88),Z5449,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,Z6898,Z1866,Z1866⟩,⟨Z2780,(R Z7836 u64 64),Z2780,Z2780⟩,Z4219⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4539,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1336,Z5619,Z1336,Z1336⟩,⟨(R Z2160 u44 44),Z7262,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3041⟩,⟨⟨Z554,Z5229,Z554,Z554⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5797 u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u80 Z2474 80),(R Z7560 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3463⟩,⟨⟨Z960,Z5357,Z960,Z960⟩,⟨Z1761,Z6809,Z1761,Z1761⟩,⟨(R u60 Z2645 60),(R Z7749 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3759⟩,⟨⟨Z1114,(R Z5489 u106 106),Z1114,Z1114⟩,⟨Z1937,Z6986,Z1937,Z1937⟩,(R u103 Z2819 103),Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5497,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1948,(R Z7000 u64 64),Z1948,Z1948⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨(R u65 Z221 65),(R Z4564 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R Z5634 u106 106),Z1347,Z1347⟩,⟨(R Z2211 u44 44),(R (R Z7277 u44 44) u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z559 u76 76),Z5238,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),Z5805,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2482 u111 111),Z7585,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3491⟩,⟨⟨Z970,Z5364,Z970,Z970⟩,⟨(R Z1786 u39 39),(R Z6817 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2661,(R Z7769 u44 44),Z2661,Z2661⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4379,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z5527,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2004 103),(R Z7061 u44 44),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u24 Z2859 24)⟩,⟨⟨Z300,(R Z4655 u106 106),Z300,Z300⟩,⟨Z1384,Z5674,Z1384,Z1384⟩,⟨(R Z2240 u111 111),Z7353,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3195⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5263,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1553,(R Z6603 u44 44),Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z7626 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3578⟩,⟨⟨(R u24 Z994 24),Z5403,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1824,Z6848,Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R Z7797 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R Z4443 u106 106),Z88,Z88⟩,⟨(R u24 Z1216 24),Z5554,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2043 8),(R Z7145 u44 44),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4715,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1408,Z5713,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z7490,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5305,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z6745,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z7709,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩,⟨⟨Z1017,Z5431,Z1017,Z1017⟩,⟨Z1853,(R Z6866 u44 44),Z1853,Z1853⟩,⟨Z2768,(R Z7820 u44 44),Z2768,Z2768⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4516,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),Z5593,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),(R Z7187 u64 64),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u78 Z491 78),(R Z5215 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5748,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2383 45),(R Z7538 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3399⟩,⟨⟨Z926,(R Z5333 u106 106),Z926,Z926⟩,⟨Z1723,(R Z6778 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z7731 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩,⟨⟨(R u29 Z1044 29),(R Z5457 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R Z6925 u44 44),Z1871,Z1871⟩,⟨Z2785,(R Z7851 u64 64),Z2785,Z2785⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4342 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5510,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1960,(R Z7009 u44 44),Z1960,Z1960⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z233 65),Z4583,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u94 94),Z5643,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2218,(R Z7291 u64 64),Z2218,Z2218⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z563 u76 76),Z5243,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5838 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2497 49),Z7597,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3498⟩,⟨⟨Z980,Z5369,Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z6832 u44 44),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2670,(R Z7775 u64 64),Z2670,Z2670⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4396 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),Z5533,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2010 103),Z7096,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2871⟩,⟨⟨(R u103 Z342 103),(R Z4667 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1391,(R Z5689 u106 106),Z1391,Z1391⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z7363 u44 44),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R Z746 u16 16),Z5273,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),(R Z6724 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2520 113),Z7689,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3613⟩,⟨⟨Z998,Z5410,Z998,Z998⟩,⟨Z1831,Z6852,Z1831,Z1831⟩,⟨Z2742,(R Z7801 u44 44),Z2742,Z2742⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4463,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5567 u106 106),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u8 Z2048 8),(R Z7155 u44 44),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5198,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1412,Z5720,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z7495,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3304⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5316,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1642 80),Z6755,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2556 113),(R Z7714 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3651⟩,⟨⟨Z1025,Z5438,Z1025,Z1025⟩,⟨Z1859,(R Z6877 u64 64),Z1859,Z1859⟩,⟨Z2772,(R Z7824 u44 44),Z2772,Z2772⟩,Z4195⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4528 u106 106),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1322,Z5599,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z7243,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R u12 Z518 12),Z5220,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1440,(R Z5769 u106 106),Z1440,Z1440⟩,⟨(R (R Z2456 u44 44) u64 64),Z7542,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3432⟩,⟨⟨Z933,Z5338,Z933,Z933⟩,⟨Z1736,Z6798,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R Z7740 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3722⟩,⟨⟨(R u93 Z1082 93),Z5462,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6951,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2810 u39 39),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1155 24),Z5516,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1968,(R (R Z7021 u44 44) u64 64),Z1968,Z1968⟩,Z2843⟩,⟨⟨(R u78 Z281 78),Z4602,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1360,Z5654,Z1360,Z1360⟩,⟨Z2225,Z7324,Z2225,Z2225⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z579 12),(R Z5251 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1493 93),(R Z5848 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z7605 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨Z985,Z5380,Z985,Z985⟩,⟨Z1800,Z6837,Z1800,Z1800⟩,⟨(R Z2678 u124 124),(R Z7779 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4407,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1205 24),Z5538,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2019 103),Z7120,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2883⟩,⟨⟨(R u103 Z346 103),Z4680,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1396,Z5696,Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z7374,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u80 Z755 80),Z5283,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),Z6734,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z7697,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨(R u24 Z1002 24),Z5420,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1843 u44 44),(R Z6856 u44 44),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2751,(R Z7807 u64 64),Z2751,Z2751⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5573,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2057 103),Z7164,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z441 65),Z5203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),(R Z5733 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2335 45),(R Z7515 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3318⟩,⟨⟨Z906,Z5322,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6760,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z7718,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩,⟨⟨Z1035,Z5445,Z1035,Z1035⟩,⟨Z1863,Z6890,Z1863,Z1863⟩,⟨Z2776,(R Z7830 u44 44),Z2776,Z2776⟩,Z4210⟩⟩,⟨⟨⟨Z177,Z4536,Z177,Z177⟩,⟨Z1331,Z5604,Z1331,Z1331⟩,⟨(R Z2157 u44 44),Z7249,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3025 u63 63)⟩,⟨⟨Z538,Z5225,Z538,Z538⟩,⟨(R Z1460 u76 76),Z5781,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7546 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3439⟩,⟨⟨Z957,Z5347,Z957,Z957⟩,⟨Z1754,Z6803,Z1754,Z1754⟩,⟨Z2628,Z7745,Z2628,Z2628⟩,Z3737⟩,⟨⟨(R u24 Z1096 24),Z5476,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1930,Z6983,Z1930,Z1930⟩,(R u103 Z2816 103),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4356,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,Z5522,Z1187,Z1187⟩,⟨Z1973,(R Z7033 u64 64),Z1973,Z1973⟩,(R u24 Z2850 24)⟩,⟨⟨(R u78 Z291 78),Z4608,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1380,Z5659,Z1380,Z1380⟩,⟨Z2235,(R Z7346 u44 44),Z2235,Z2235⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5258,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1504 29),Z5864,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R Z7612 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩,⟨⟨(R u24 Z990 24),Z5388,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,(R Z6841 u44 44),Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z7790 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4423,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1210 24),Z5546,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7127 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u8 Z357 8),Z4695,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1403,Z5708,Z1403,Z1403⟩,⟨(R u45 Z2305 45),(R (R Z7382 u44 44) u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5298,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6740,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2532 49),(R Z7705 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨(R u24 Z1006 24),Z5425,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1848,(R Z6862 u64 64),Z1848,Z1848⟩,⟨Z2760,(R Z7816 u64 64),Z2760,Z2760⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4507,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z5582,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2062 103),(R Z7172 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2979⟩,⟨⟨(R Z455 u77 77),Z5209,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5739,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7531,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3335⟩,⟨⟨Z922,Z5328,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6771,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z7724,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3690⟩,⟨⟨Z1039,Z5450,Z1039,Z1039⟩,⟨Z1867,(R Z6900 u64 64),Z1867,Z1867⟩,⟨Z2781,(R Z7841 u64 64),Z2781,Z2781⟩,Z4220⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4547,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1337,Z5620,Z1337,Z1337⟩,⟨(R Z2162 u44 44),(R Z7264 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3042 127)⟩,⟨⟨Z555,Z5230,Z555,Z555⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5798 u106 106),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u80 Z2477 80),(R Z7563 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3465⟩,⟨⟨Z962,Z5358,Z962,Z962⟩,⟨(R Z1762 u106 106),Z6810,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2646 60),(R (R Z7753 u44 44) u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3760⟩,⟨⟨Z1127,(R Z5490 u106 106),Z1127,Z1127⟩,⟨Z1940,Z6987,Z1940,Z1940⟩,Z2820,Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26602 ok26602)
