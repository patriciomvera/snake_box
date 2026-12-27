import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s20706 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686313) (lf 1098979471933243419) (lf 11879686313) (lf 11879686313)) (lf 64327403610133) (lf 2105537)) (node (node (lf 918828891447050372) (lf 7084306414808068325404) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825655833) (lf 9002758782482003574796) (lf 3825655833) (lf 3825655833)) (lf 761941) (lf 3522881)) (node (node (lf 103914386137229) (lf 7527136365566029725736) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 114362363281476) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274535) (lf 734172511369134104)) (node (node (lf 97318121824393) (lf 7527172397661583638574) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906183) (lf 140753059053672) (lf 128107668906183) (lf 128107668906183)) (lf 15906709713) (lf 918828887084204067))) (node (node (node (lf 9463472261) (lf 702645110390882328) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 130851011411976) (lf 29140480991253) (lf 29140480991253)) (lf 16577667287) (lf 3408145)) (node (node (lf 29139004465171) (lf 7379481341585722294300) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107875993) (lf 11812372500) (lf 101717107875993) (lf 101717107875993)) (lf 1585320401457348688) (lf 3375445)) (node (node (lf 29140078370853) (lf 7379481350381815316524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 135253889826896) (lf 1614019) (lf 1614019)) (lf 7047028777) (lf 918841536568459288)) (node (node (lf 3154468875) (lf 8265006135112823734324) (lf 3154468875) (lf 3154468875)) (node (lf 59928551710789) (lf 7674737355146901635140) (lf 59928551710789) (lf 59928551710789)) (lf 16577880243) (lf 1008913530592428078))) (node (node (node (lf 4899151881) (lf 8264916047727113371672) (lf 4899151881) (lf 4899151881)) (node (lf 134702859493557) (lf 7305739390291907379208) (lf 134702859493557) (lf 134702859493557)) (lf 6510288981) (lf 3326245)) (node (node (lf 810733704834072708) (lf 7379562406379015110684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 134151425392676) (lf 516123) (lf 516123)) (lf 1876163) (lf 3473761)) (node (node (lf 8412526037914533249156) (lf 7896026213243641315372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 9002758795676143108132) (lf 127008023060679) (lf 127008023060679)) (lf 7315742765) (lf 900827138327379996)) (node (node (lf 11068532865973856010252) (lf 8265042165009354391606) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8117504253868195217548) (lf 1153040265150922822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543) (lf 100066497560630))) (node (node (node (lf 1663115) (lf 8264961083723387158552) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 8560262102494514708488) (lf 135802102669479) (lf 135802102669479)) (lf 123159866572952) (lf 3424565)) (node (node (lf 10268876937) (lf 7379472340983537303592) (lf 10268876937) (lf 10268876937)) (node (lf 4094009373) (lf 15570698344) (lf 4094009373) (lf 4094009373)) (lf 7315693637) (lf 3482023)) (node (node (lf 1035927981531652258) (lf 7379508373079091216430) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 8560262118987189125158) (lf 57729259986953) (lf 57729259986953)) (lf 16040943791) (lf 864783498371137576)) (node (node (lf 1360147564766552106) (lf 918844280784126024) (lf 1360147564766552106) (lf 1360147564766552106)) (lf 663625) (lf 7047159865) (lf 963877535526600768)))) (node (node (node (node (lf 1597573) (lf 117660831105108) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 81372987424776) (lf 1466419) (lf 1466419)) (lf 102762974726248130400632852) (lf 3293443)) (node (node (lf 1425546) (lf 8264898035527627112476) (lf 1425546) (lf 1425546)) (node (lf 31339638497305) (lf 140749300662284) (lf 31339638497305) (lf 31339638497305)) (lf 761885) (lf 3539273)) (node (node (lf 120958896808084) (lf 900812290088566824) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115557171377) (lf 17181474884) (lf 106115557171377) (lf 106115557171377)) (lf 16040927463) (lf 774708756306296856)) (node (node (lf 101716705222821) (lf 8265060175009817395246) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 7674737348549831868472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906513073) (lf 963864889196724268))) (node (node (node (lf 10000375941) (lf 6641584554839210524696) (lf 10000375941) (lf 10000375941)) (node (lf 93089501971846011145191444) (lf 6789140484234552836104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1777753) (lf 3408153)) (node (node (lf 29139004465157) (lf 8264925057125391384604) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288604825) (lf 134150351650836) (lf 106115288604825) (lf 106115288604825)) (lf 141302345474265) (lf 3359063)) (node (node (lf 88255274414891845003001860) (lf 8264925065921484406828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 130856380121176) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 963853888912908312)) (node (node (lf 11611234443) (lf 918833285667848244) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 7969930296323065118788) (lf 59928551661581) (lf 59928551661581)) (lf 958565) (lf 864790088998453300))) (node (node (node (lf 110512261111941) (lf 7527055291976643887128) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002857885867424759956) (lf 7305793433487435923464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510288969) (lf 3457321)) (node (node (lf 1499289) (lf 8265006121918684200988) (lf 1499289) (lf 1499289)) (node (lf 1548467) (lf 108862791794726) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 3162467)) (node (node (lf 30239724199943) (lf 864785692092792876) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575462789314) (lf 9002839860469435924516) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726093) (lf 85767544659996)) (node (node (lf 103915728511117) (lf 1008906378532257846) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 1153051261475323992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577781975) (lf 963870381587324982))) (node (node (node (lf 3020136461) (lf 7896071238244798824472) (lf 3020136461) (lf 3020136461)) (node (lf 16577388711) (lf 7305577262904345001996) (lf 16577388711) (lf 16577388711)) (lf 761883) (lf 3473719)) (node (node (lf 14563877001) (lf 7379481348182792060968) (lf 14563877001) (lf 14563877001)) (node (lf 12953559213) (lf 16510222454) (lf 12953559213) (lf 12953559213)) (lf 16443580645) (lf 3449251)) (node (node (lf 57727112241189) (lf 8264952088618760306734) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1044936280431722552) (lf 57730333745221) (lf 57730333745221)) (lf 16040943791) (lf 963862685005709347)) (node (node (lf 11879702695) (lf 963882476215369804) (lf 11879702695) (lf 11879702695)) (lf 6510223433) (lf 208914994790492) (lf 1008913531800387648)))) (node (node (node (node (lf 1335443) (lf 1008923970718318659) (lf 1335443) (lf 1335443)) (node (lf 7717969971) (lf 11812274184) (lf 7717969971) (lf 7717969971)) (lf 12618104422856315822162) (lf 3482023)) (node (node (lf 18254266376) (lf 7084324429206577840156) (lf 18254266376) (lf 18254266376)) (node (lf 4362543145) (lf 7969876222341210996748) (lf 4362543145) (lf 4362543145)) (lf 123160135041180) (lf 3457357)) (node (node (lf 319523) (lf 7896125290236420390952) (lf 319523) (lf 319523)) (node (lf 1153027620096901296) (lf 129755660517446) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16577847527) (lf 810737553325326360)) (node (node (lf 6789194545579406164104) (lf 7084369478396991160372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 8560226100085774745656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17248690353) (lf 1008913530458210348))) (node (node (node (lf 13221666949) (lf 8264898033328603856920) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740197) (lf 6789149491433807593480) (lf 101716973740197) (lf 101716973740197)) (lf 48934106603545) (lf 3391773)) (node (node (lf 86321931657349) (lf 7527082315773431414812) (lf 86321931657349) (lf 86321931657349)) (node (lf 833265998702641304) (lf 9076770943156391444500) (lf 833265998702641304) (lf 833265998702641304)) (lf 123709823844560) (lf 3539287)) (node (node (lf 99517145063557) (lf 7527082324569524437036) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 134155988795496) (lf 112713432342661) (lf 112713432342661)) (lf 7449976939) (lf 810737553593761820)) (node (node (lf 15771984011) (lf 1008905279020630068) (lf 15771984011) (lf 15771984011)) (node (lf 114912724082829) (lf 9002983993249698086980) (lf 114912724082829) (lf 114912724082829)) (lf 7852433461) (lf 107214463991860))) (node (node (node (lf 109962438189188) (lf 6715425574329711493144) (lf 109962438189188) (lf 109962438189188)) (node (lf 1499191) (lf 1153029265873731592) (lf 1499191) (lf 1499191)) (lf 123709622509721) (lf 3457325)) (node (node (lf 1761427) (lf 8265042150715703230492) (lf 1761427) (lf 1761427)) (node (lf 1548349) (lf 134151559610406) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 3178857)) (node (node (lf 88859811120682653817520134) (lf 8265042159511796252716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 140749300875302) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 963877533110681628)) (node (node (lf 8707709976289488486540) (lf 7896107289032050409536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504262754050588742) (lf 1153055660595642472) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 7986913385) (lf 900825483422752832))) (node (node (node (lf 95118293049483) (lf 918817892505059352) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772813353) (lf 101164465455116) (lf 31339772813353) (lf 31339772813353)) (lf 12765570287955020955674) (lf 3506491)) (node (node (lf 972878684850651272) (lf 7379508369780556333096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 114361557975096) (lf 12684992669) (lf 12684992669)) (lf 15906676901) (lf 3375485)) (node (node (lf 31338833158153) (lf 819750795330633774) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 1107986675215024184) (lf 48933703852041) (lf 48933703852041)) (lf 16040960177) (lf 783720904101576748)) (node (node (lf 1071953480082866342) (lf 11140382747) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 15101206729) (lf 1711431637323710524) (lf 109964249694280)))) (node (node (node (node (lf 872488965) (lf 6641530511643681980440) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 114358336749576) (lf 12282388627) (lf 12282388627)) (lf 135804250415315) (lf 3293449)) (node (node (lf 14161191059) (lf 7895981168451274506268) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974313) (lf 8707836057283482812428) (lf 101717107974313) (lf 101717107974313)) (lf 1843297) (lf 3408207)) (node (node (lf 1368227) (lf 8265105207707556298792) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 118761215164496) (lf 565315) (lf 565315)) (lf 16577781927) (lf 864774695835664408)) (node (node (lf 8560118009301034123400) (lf 8264961099116549947444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772262603) (lf 9076734934150581715000) (lf 15772262603) (lf 15772262603)) (lf 1990771) (lf 95663149309998))) (node (node (node (lf 4765048839) (lf 7084324427007554584600) (lf 4765048839) (lf 4765048839)) (node (lf 134702322573477) (lf 828759097586679816) (lf 134702322573477) (lf 134702322573477)) (lf 5973401673) (lf 3522845)) (node (node (lf 6641530511650192507012) (lf 7084369465202851627036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499755) (lf 108862657576996) (lf 499755) (lf 499755)) (lf 106994141370981130044981282) (lf 3318163)) (node (node (lf 125906229436549) (lf 7084369473998944649260) (lf 125906229436549) (lf 125906229436549)) (node (lf 918844288368394372) (lf 17181868148) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040943787) (lf 864780749122306076)) (node (node (lf 59926403915789) (lf 864791189650931766) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 8560226107782356140102) (lf 121509793800333) (lf 121509793800333)) (lf 16443654324) (lf 1008905279020490804))) (node (node (node (lf 1155211) (lf 8264952076524132401176) (lf 1155211) (lf 1155211)) (node (lf 11437512784544570728498) (lf 1153030365385375752) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 1008925627905540248) (lf 3457327)) (node (node (lf 48932092846101) (lf 963856087936303132) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 13154779204) (lf 532541) (lf 532541)) (lf 7315726437) (lf 3244397)) (node (node (lf 819750800968704162) (lf 1008900880974118956) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 57729796874311) (lf 8781478932684030279718) (lf 57729796874311) (lf 57729796874311)) (lf 7449960495) (lf 774711505823563816)) (node (node (lf 61026049810471) (lf 8265060184905422045248) (lf 61026049810471) (lf 61026049810471)) (lf 1712209) (lf 7986815033) (lf 918841539252813888))) (node (node (node (lf 112711552835717) (lf 1008889885857841176) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558553) (lf 129751768203276) (lf 35737953558553) (lf 35737953558553)) (lf 6510321749) (lf 3408193)) (node (node (lf 10478020865789331144716) (lf 8264952085320225423400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 130854232637496) (lf 4228309039) (lf 4228309039)) (lf 9003074085041038983332) (lf 3473789)) (node (node (lf 10920724715757726105608) (lf 7527136368864564609070) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 119310502125765) (lf 972891880533196880) (lf 119310502125765) (lf 119310502125765)) (lf 17248936145) (lf 864785697394393132)) (node (node (lf 106114751783081) (lf 13288128539) (lf 106114751783081) (lf 106114751783081)) (lf 1089988771729391762) (lf 2097398) (lf 112161125466188))))) (node (node (node (node (node (lf 1138821) (lf 1008918479804039244) (lf 1138821) (lf 1138821)) (node (lf 12953460909) (lf 1098987168514752539) (lf 12953460909) (lf 12953460909)) (lf 64327135043605) (lf 17248821441)) (node (node (lf 918828892453707914) (lf 7379454319987958022172) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737953542185) (lf 1044931879969292300) (lf 35737953542185) (lf 35737953542185)) (lf 6241820701) (lf 3547567)) (node (node (lf 121506572181645) (lf 864783493069537320) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028284) (lf 118760409858116) (lf 175926223028284) (lf 175926223028284)) (lf 7449927751) (lf 702645109250031640)) (node (node (lf 128104984289447) (lf 8265042160611307880494) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 7674728341350577111096) (lf 128106595147913) (lf 128106595147913)) (lf 15906709681) (lf 94568939421740))) (node (node (node (lf 10000343173) (lf 7895909108658213191704) (lf 10000343173) (lf 10000343173)) (node (lf 31339638464533) (lf 134149546344456) (lf 31339638464533) (lf 31339638464533)) (lf 135804116164807) (lf 3457297)) (node (node (lf 29139004497941) (lf 7527055294175667142684) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703145) (lf 101165002326036) (lf 106115288703145) (lf 106115288703145)) (lf 1585320401457315920) (lf 3391829)) (node (node (lf 55528894341157) (lf 7527055302971760164908) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 17181573200) (lf 1630403) (lf 1630403)) (lf 13282128667113555558440) (lf 89620398899224)) (node (node (lf 7181033515) (lf 7527172400960118521908) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 7969885260326791331908) (lf 59928820162629) (lf 59928820162629)) (lf 2007157) (lf 819754099167117364))) (node (node (node (lf 4899282953) (lf 6641611576436974796824) (lf 4899282953) (lf 4899282953)) (node (lf 134702859460773) (lf 7674674271766769500168) (lf 134702859460773) (lf 134702859460773)) (lf 53332287332377) (lf 3162407)) (node (node (lf 810733705035423876) (lf 7527136358968959959068) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 417835) (lf 17181212708) (lf 417835) (lf 417835)) (lf 1876131) (lf 3490145)) (node (node (lf 8412526040113556504708) (lf 8264961094718503436332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 828759099465728036) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315693613) (lf 918823944650850332)) (node (node (lf 97318390292645) (lf 918834385179476022) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 8560262142076933308496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575) (lf 100061195821110))) (node (node (node (lf 13624500363) (lf 7379562404179991855128) (lf 13624500363) (lf 13624500363)) (node (lf 16577405111) (lf 9002983960264349253640) (lf 16577405111) (lf 16577405111)) (lf 778333) (lf 3359031)) (node (node (lf 12416393365) (lf 7527046293573482151976) (lf 12416393365) (lf 12416393365)) (node (lf 499757) (lf 15839133804) (lf 499757) (lf 499757)) (lf 7315693605) (lf 3252619)) (node (node (lf 1384489) (lf 7527082325669036064814) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 9002983976757023670310) (lf 48933703852101) (lf 48933703852101)) (lf 1958119) (lf 878307491728326696)) (node (node (lf 1360147564766552102) (lf 8265060189303468556360) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 794705) (lf 1693418338862694456) (lf 1008911876090232867)))) (node (node (node (node (lf 1204363) (lf 123156241842260) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 1153002877594271752) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3326211)) (node (node (lf 5435924489) (lf 6420241642551826022428) (lf 5435924489) (lf 5435924489)) (node (lf 3825639465) (lf 7231952416195958210572) (lf 3825639465) (lf 3825639465)) (lf 15101305037) (lf 3375437)) (node (node (lf 120958896808076) (lf 7896107275837910876200) (lf 120958896808076) (lf 120958896808076)) (node (lf 141300197728433) (lf 114362497499206) (lf 141300197728433) (lf 141300197728433)) (lf 16577798375) (lf 774702703288090648)) (node (node (lf 101716705222793) (lf 963865983540953134) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560226109437932765320) (lf 8560181064089500958776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248886993) (lf 963864884029186092))) (node (node (node (lf 11074117765) (lf 6715371531134182948888) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337380) (lf 7969732104954111623176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332287348821) (lf 3424537)) (node (node (lf 46732801187861) (lf 6715425576528734748700) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084382990303170461848) (lf 17181081620) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 141302345474257) (lf 3408215)) (node (node (lf 88255274414894044026257412) (lf 6715425585324827770924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 134154915053656) (lf 46734412161093) (lf 46734412161093)) (lf 15638241449) (lf 1008889885857701912)) (node (node (lf 15772000427) (lf 7896125296833490157620) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 8560226106682844512324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 958549) (lf 918833290969448500))) (node (node (node (lf 110512261243017) (lf 783709903683698712) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002839869819446395028) (lf 7674728314962298044424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510288921) (lf 3326251)) (node (node (lf 1761433) (lf 7527172387765978988572) (lf 1761433) (lf 1761433)) (node (lf 1548459) (lf 114360350015526) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 3228003)) (node (node (lf 56628540203047) (lf 7896071249239915102252) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200121538) (lf 8560262117887677497380) (lf 126458200121538) (lf 126458200121538)) (lf 15906726061) (lf 107212853379100)) (node (node (lf 6936768500368374268044) (lf 8265105215404137693238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747531) (lf 9076897081329353392216) (lf 7449747531) (lf 7449747531)) (lf 16577781943) (lf 1008906383028650038))) (node (node (node (lf 5167620109) (lf 8265006119719660945432) (lf 5167620109) (lf 5167620109)) (node (lf 1107986675685277862) (lf 90169349013516) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 778315) (lf 3506487)) (node (node (lf 14564139161) (lf 783718699776720936) (lf 14564139161) (lf 14564139161)) (node (lf 12953559197) (lf 2097328) (lf 12953559197) (lf 12953559197)) (lf 15638241477) (lf 3539321)) (node (node (lf 31338833174537) (lf 7084369475098456277038) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 1062950678941237304) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023) (lf 963862690173468712)) (node (node (lf 16040468655) (lf 1008918473160163404) (lf 16040468655) (lf 16040468655)) (lf 123709085556937) (lf 208914994790460) (lf 918844280247222339)))) (node (node (node (node (lf 1597587) (lf 1008923977362178134) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 101164197019656) (lf 12282405043) (lf 12282405043)) (lf 12618104419557713788998) (lf 3514795)) (node (node (lf 149538950184968) (lf 7379472334386467536924) (lf 149538950184968) (lf 149538950184968)) (node (lf 4362543129) (lf 1153029266142167052) (lf 4362543129) (lf 4362543129)) (lf 6510338135) (lf 3490125)) (node (node (lf 352291) (lf 8265060171711282511912) (lf 352291) (lf 352291)) (node (lf 140750441906360) (lf 134153707094086) (lf 140750441906360) (lf 140750441906360)) (lf 16040911047) (lf 810731500307120152)) (node (node (lf 8560118009301034123428) (lf 7379517383576880857140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 8707800052675719594040) (lf 1663051) (lf 1663051)) (lf 1153052362330144976) (lf 810743601377476654))) (node (node (node (lf 13221798021) (lf 6420241640352802766872) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 7969741112153366380552) (lf 101716973740181) (lf 101716973740181)) (lf 53332287348809) (lf 3440925)) (node (node (lf 99516339658901) (lf 810733700471226396) (lf 99516339658901) (lf 99516339658901)) (node (lf 864792845495894168) (lf 91270471270436) (lf 864792845495894168) (lf 864792845495894168)) (lf 140752589652184) (lf 3359067)) (node (node (lf 125906229469349) (lf 810742496564248620) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571875973) (lf 17181769832) (lf 125907571875973) (lf 125907571875973)) (lf 7315742763) (lf 819744752848519196)) (node (node (lf 8633859947400709554314) (lf 8265105214304626065460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 9076770969544670511172) (lf 112713566560397) (lf 112713566560397)) (lf 7852433461) (lf 963869287243235380))) (node (node (node (lf 109962438312073) (lf 7084360455804573614104) (lf 109962438312073) (lf 109962438312073)) (node (lf 31339772796967) (lf 7674737322161552801800) (lf 31339772796967) (lf 31339772796967)) (lf 119311441666201) (lf 3506477)) (node (node (lf 1761463) (lf 918820091528314908) (lf 1761463) (lf 1761463)) (node (lf 4362575925) (lf 135251071254566) (lf 4362575925) (lf 4362575925)) (lf 1990819) (lf 3211625)) (node (node (lf 100617059377319) (lf 918828887621337132) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 7674674288259443916838) (lf 57729259987013) (lf 57729259987013)) (lf 15906480301) (lf 1008895937198424092)) (node (node (lf 8707709974640019669132) (lf 8265042170506912530496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754990161994) (lf 1153056760107286632) (lf 1504262754990161994) (lf 1504262754990161994)) (lf 7986913369) (lf 900827140743299136))) (node (node (node (lf 112710479093899) (lf 7896125281440327368728) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772813337) (lf 108861046964236) (lf 31339772813337) (lf 31339772813337)) (lf 1810635) (lf 3522875)) (node (node (lf 237595) (lf 7527082322370501181480) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 118759604551736) (lf 864795044384964764) (lf 864795044384964764)) (lf 16443547845) (lf 3391869)) (node (node (lf 57728185999397) (lf 7896026214343152943150) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 140749837828152) (lf 57729796874249) (lf 57729796874249)) (lf 17248936169) (lf 810742501865848876)) (node (node (lf 97318524526761) (lf 1441819) (lf 97318524526761) (lf 97318524526761)) (lf 5839167571) (lf 17249001711) (lf 963880277192015939)))) (node (node (node (node (lf 2483101701) (lf 7084252369413516525592) (lf 2483101701) (lf 2483101701)) (node (lf 16308953267) (lf 118756383326216) (lf 16308953267) (lf 16308953267)) (lf 14564384979) (lf 3326217)) (node (node (lf 1466515) (lf 8264916049926136627228) (lf 1466515) (lf 1466515)) (node (lf 101717107974297) (lf 9002983962463372509196) (lf 101717107974297) (lf 101717107974297)) (lf 12986944728738600517712) (lf 3457359)) (node (node (lf 1400995) (lf 6641611587432091074604) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 127557308317776) (lf 581699) (lf 581699)) (lf 15503777959) (lf 878307490654584856)) (node (node (lf 8560118009301034107016) (lf 7527136372163099492404) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980235) (lf 1153035866164822072) (lf 13758980235) (lf 13758980235)) (lf 16577896691) (lf 107214061338670))) (node (node (node (lf 1122313) (lf 7527046284777389129752) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 972874285662797832) (lf 134702322573461) (lf 134702322573461)) (lf 48934106505241) (lf 3178789)) (node (node (lf 702645114753925252) (lf 7379517370382741323804) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 499739) (lf 114360215797796) (lf 499739) (lf 499739)) (lf 1892581) (lf 3375457)) (node (node (lf 6641602578041397330052) (lf 7379517379178834346028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 6789149506826970382372) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15772246187) (lf 864776894858919964)) (node (node (lf 11068316684945203691532) (lf 8265006136212335362102) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 1153035867104346182) (lf 130305886822541) (lf 130305886822541)) (lf 134706416615604) (lf 1008913530995081268))) (node (node (node (lf 11476770955) (lf 7084369463003828371480) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 7969930263337716285448) (lf 101717107957927) (lf 101717107957927)) (lf 123159866687640) (lf 3506479)) (node (node (lf 1261056277933662228) (lf 1008892084881096732) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 4094074925) (lf 13288996934) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 3342701)) (node (node (lf 8486322024707362447522) (lf 8265105209906579554348) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 9002839861568947552294) (lf 44535120453641) (lf 44535120453641)) (lf 7449927727) (lf 783718705078321192)) (node (node (lf 1360121175480811558) (lf 963875879145603136) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 5436448841) (lf 7852597337) (lf 105558753960000))) (node (node (node (lf 112711552966797) (lf 8265105198911463276568) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362543159) (lf 130851279847436) (lf 4362543159) (lf 4362543159)) (lf 6510321741) (lf 3440961)) (node (node (lf 10478164998020038606868) (lf 7084369471799921393704) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 134152767569976) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3506557)) (node (node (lf 10920940896786378440740) (lf 864786791604420654) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 1044949474571255888) (lf 128106595147973) (lf 128106595147973)) (lf 17248936113) (lf 864785690951942188)) (node (node (lf 11879702697) (lf 14496235547) (lf 11879702697) (lf 11879702697)) (lf 46734814781461) (lf 2097390) (lf 112155823800387))))) (node (node (node (node (node (lf 1204357) (lf 117658683621460) (lf 1204357) (lf 1204357)) (node (lf 12953460905) (lf 1098997064119549979) (lf 12953460905) (lf 12953460905)) (lf 102762974726248130400632900) (lf 17248821441)) (node (node (lf 918828892453707908) (lf 7527028272577902870556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737953542169) (lf 1062946278478807052) (lf 35737953542169) (lf 35737953542169)) (lf 761933) (lf 3195205)) (node (node (lf 103364630315148) (lf 7896071247040891846696) (lf 103364630315148) (lf 103364630315148)) (node (lf 175926223028280) (lf 127556503011396) (lf 175926223028280) (lf 175926223028280)) (lf 7449927719) (lf 878287699444989976)) (node (node (lf 101716168335497) (lf 918829987132964910) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 8707746009480191049784) (lf 119310502109321) (lf 119310502109321)) (lf 17248919761) (lf 94563637682220))) (node (node (node (lf 11074084997) (lf 8264843990133075312664) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864357) (lf 17180983304) (lf 64325255864357) (lf 64325255864357)) (lf 14430134471) (lf 3490065)) (node (node (lf 46731190542357) (lf 783712102706954268) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 118757188632596) (lf 106115288703129) (lf 106115288703129)) (lf 1585320401323098192) (lf 3424597)) (node (node (lf 88253503491431971867082756) (lf 783720898799976492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 127557845188696) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 83568521404440)) (node (node (lf 90068884478223274941366282) (lf 900818887158333492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8560181070686570725444) (lf 44535388872717) (lf 44535388872717)) (lf 958579) (lf 864790088797028387))) (node (node (node (lf 79791760605869319544422404) (lf 6715398552731947221016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936804533563976614036) (lf 8560117987306438590472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973385289) (lf 3211559)) (node (node (lf 1253523) (lf 864776895999770652) (lf 1253523) (lf 1253523)) (node (lf 352283) (lf 11812519974) (lf 352283) (lf 352283)) (lf 1925351) (lf 3514795)) (node (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 1098975077108449316) (lf 117661167575234) (lf 117661167575234)) (lf 7315497005) (lf 918820090991370268)) (node (node (lf 97318390292621) (lf 7896125297933001785398) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 8707836094666878156880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880279) (lf 107214598209590))) (node (node (node (lf 1155085) (lf 7527136356769936703512) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 1153040260990173192) (lf 135801968418983) (lf 135801968418983)) (lf 761939) (lf 3408183)) (node (node (lf 14563877013) (lf 8264916056523206393896) (lf 14563877013) (lf 14563877013)) (node (lf 499741) (lf 15973351534) (lf 499741) (lf 499741)) (lf 7852564517) (lf 3375481)) (node (node (lf 31338833174565) (lf 810743596075876398) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 9003056034351061729318) (lf 57729796874309) (lf 57729796874309)) (lf 16040911023) (lf 900812295390167080)) (node (node (lf 97318524510375) (lf 1008916274136907848) (lf 97318524510375) (lf 97318524510375)) (lf 5436448841) (lf 1693418338057388088) (lf 1008911880586788928)))) (node (node (node (node (lf 1335435) (lf 123151745450051) (lf 1335435) (lf 1335435)) (node (lf 7717953587) (lf 90169080578056) (lf 7717953587) (lf 7717953587)) (lf 103367511432038939215151174) (lf 3350935)) (node (node (lf 18253709320) (lf 6641602571436743295004) (lf 18253709320) (lf 18253709320)) (node (lf 3825639449) (lf 7674674273965792755724) (lf 3825639449) (lf 3825639449)) (lf 15101304989) (lf 3391821)) (node (node (lf 990895282651824268) (lf 8265042157312772997160) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197695665) (lf 118760544075846) (lf 141300197695665) (lf 141300197695665)) (lf 15638257863) (lf 783715955561054232)) (node (node (lf 128105521225897) (lf 1008901980485746734) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262138234951729288) (lf 9002902921859335503928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248886961) (lf 1008900885470511148))) (node (node (node (lf 13221601413) (lf 7084306412609045069848) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 8560027915313891016712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 48934106603593) (lf 3522841)) (node (node (lf 99516071190675) (lf 7084360458003596869660) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992488) (lf 9002839851673342902292) (lf 864792845495992488) (lf 864792845495992488)) (lf 141302345441489) (lf 3424599)) (node (node (lf 99517413531813) (lf 7084360466799689891884) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 17181638744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638012073) (lf 1008913529116033048)) (node (node (lf 11745452171) (lf 8265060178308352278580) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 8560262135479863541828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958517) (lf 98966985932852))) (node (node (node (lf 92369178402948) (lf 7895990173451506008088) (lf 92369178402948) (lf 92369178402948)) (node (lf 9002857884217955877012) (lf 7969876220142187741192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5973286937) (lf 3375405)) (node (node (lf 14429905049) (lf 900805693018800156) (lf 14429905049) (lf 14429905049)) (node (lf 1466539) (lf 118758396592166) (lf 1466539) (lf 1466539)) (lf 1990891) (lf 3309923)) (node (node (lf 88859811120685952419553314) (lf 8265006130714777223212) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 9003056033251550101540) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 963859940924637212)) (node (node (lf 8707709976289488486564) (lf 7527172407557188288576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747527) (lf 1153055659521900632) (lf 7449747527) (lf 7449747527)) (lf 16577650871) (lf 1008906378532118582))) (node (node (node (lf 5167751181) (lf 900803493995544600) (lf 5167751181) (lf 5167751181)) (node (lf 1515577) (lf 91268860657676) (lf 1515577) (lf 1515577)) (lf 778267) (lf 3359035)) (node (node (lf 119309428007061) (lf 8264925063722461151272) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 107764488110136) (lf 12685058221) (lf 12685058221)) (lf 16443613413) (lf 3187075)) (node (node (lf 57728185999399) (lf 7379517380278345973806) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 1071957878195994680) (lf 57729259970569) (lf 57729259970569)) (lf 16040960233) (lf 1008898686447255592)) (node (node (lf 16040452267) (lf 8265105227498765598796) (lf 16040452267) (lf 16040452267)) (lf 14027432137) (lf 208914994659388) (lf 918844288233209928)))) (node (node (node (node (lf 873787397950750852) (lf 6346382606463792283672) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12148170899) (lf 107761266884616) (lf 12148170899) (lf 12148170899)) (lf 12618104422856315822150) (lf 3547567)) (node (node (lf 1220755) (lf 7527046286976412385308) (lf 1220755) (lf 1220755)) (node (lf 3825541145) (lf 7969930265536739541004) (lf 3825541145) (lf 3825541145)) (lf 794719) (lf 3539277)) (node (node (lf 417827) (lf 963862685006069800) (lf 417827) (lf 417827)) (node (lf 140750441906352) (lf 135253218738246) (lf 140750441906352) (lf 140750441906352)) (lf 16040911015) (lf 819744752580083736)) (node (node (lf 8560081976655523119240) (lf 819754093865517108) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 630859) (lf 8781587028970692018232) (lf 630859) (lf 630859)) (lf 1071986469257216176) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 6641602569237720039448) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025331) (lf 8560036922513145774088) (lf 134702591025331) (lf 134702591025331)) (lf 6510288983) (lf 3473693)) (node (node (lf 99516071190661) (lf 7896017197248293535772) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845361676440) (lf 11812503588) (lf 864792845361676440) (lf 864792845361676440)) (lf 140752589652176) (lf 3391835)) (node (node (lf 99517413499013) (lf 7896017206044386557996) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 17181802604) (lf 125907840311429) (lf 125907840311429)) (lf 16040960235) (lf 819740898585133084)) (node (node (lf 1417261) (lf 7379562420672666271798) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1153040265016705092) (lf 130305886871693) (lf 130305886871693)) (lf 16443654372) (lf 963869282075697204))) (node (node (node (lf 2885787659) (lf 810731501447970840) (lf 2885787659) (lf 2885787659)) (node (lf 65424633258023) (lf 7969885227341442498568) (lf 65424633258023) (lf 65424633258023)) (lf 123709622395033) (lf 3359023)) (node (node (lf 117659959230610) (lf 7896125283639350624284) (lf 117659959230610) (lf 117659959230610)) (node (lf 4362575917) (lf 17181229094) (lf 4362575917) (lf 4362575917)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 127005338443943) (lf 7896125292435443646508) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 8560118003799113007142) (lf 40136939708425) (lf 40136939708425)) (lf 1067481769849749676) (lf 1008892084880957468)) (node (node (lf 8707709976289488437388) (lf 918839882737614912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504262754990161990) (lf 1153056760912593012) (lf 1504262754990161990) (lf 1504262754990161990)) (lf 7986913337) (lf 918839888039215168))) (node (node (node (lf 95118293049477) (lf 8265060162915189489688) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655861) (lf 114358605185036) (lf 3825655861) (lf 3825655861)) (lf 14765670602) (lf 3350935)) (node (node (lf 221195) (lf 810740297540993064) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 127555697705016) (lf 4362592311) (lf 4362592311)) (lf 16443547813) (lf 3416479)) (node (node (lf 57727112224777) (lf 8264961095818015064110) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 972885283463430212) (lf 57730333745161) (lf 57730333745161)) (lf 16040927441) (lf 810742495423397932)) (node (node (lf 106114751783085) (lf 12348489755) (lf 106114751783085) (lf 106114751783085)) (lf 16309215443) (lf 17181884654) (lf 963880284506996808)))) (node (node (node (node (lf 2483134469) (lf 7379400274593406222360) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 127552476479496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804250415303) (lf 3358987)) (node (node (lf 1728659) (lf 6641611578635998052380) (lf 1728659) (lf 1728659)) (node (lf 106115288719529) (lf 1153055654421626892) (lf 106115288719529) (lf 106115288719529)) (lf 12986944728738600517712) (lf 3490127)) (node (node (lf 1466531) (lf 6715398563727063498796) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 129756331606096) (lf 614467) (lf 614467)) (lf 1908841) (lf 900827138058944536)) (node (node (lf 1400875) (lf 864790090139303988) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 9002983986652628320312) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662515) (lf 1008901984982138926))) (node (node (node (lf 2751537159) (lf 774702704428941336) (lf 2751537159) (lf 2751537159)) (node (lf 103916265447589) (lf 1044931879700856840) (lf 103916265447589) (lf 103916265447589)) (lf 5973401625) (lf 3195173)) (node (node (lf 810733705035423890) (lf 7896026204447548293148) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516147) (lf 118758262374436) (lf 516147) (lf 516147)) (lf 1925349) (lf 3408225)) (node (node (lf 8412526040113757855906) (lf 7527091331768779194412) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 7969741127546529169444) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1071986469458493610) (lf 878307490923020316)) (node (node (lf 11068532857727317475340) (lf 7527172402059630149686) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629901) (lf 8560262136579375169606) (lf 130306960629901) (lf 130306960629901)) (lf 134706416615604) (lf 864791194952532022))) (node (node (node (lf 13624254603) (lf 7527091320773662916632) (lf 13624254603) (lf 13624254603)) (node (lf 12416639155) (lf 8560226073697495678984) (lf 12416639155) (lf 12416639155)) (lf 119311374549144) (lf 3522863)) (node (node (lf 1261056277933662216) (lf 8265105201110486532124) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 4094074909) (lf 13960085584) (lf 4094074909) (lf 4094074909)) (lf 7047258149) (lf 3162479)) (node (node (lf 1035923583082487970) (lf 6715425586424339398702) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57730333745223) (lf 9076626837863919976486) (lf 57730333745223) (lf 57730333745223)) (lf 1648378493627318318) (lf 810740302842593320)) (node (node (lf 11142328850567594852390) (lf 1008911876090396736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 6510223437) (lf 7852597305) (lf 107215269298240))) (node (node (node (lf 774704907278172292) (lf 6346436651858344083484) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772715033) (lf 134149814779916) (lf 31339772715033) (lf 31339772715033)) (lf 794717) (lf 3473729)) (node (node (lf 10478164998020038606860) (lf 8264961092519480180776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 17181376568) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986815079) (lf 3539325)) (node (node (lf 10920940896786378424328) (lf 7896071250339426730030) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119311039013063) (lf 1044953872617767000) (lf 119311039013063) (lf 119311039013063)) (lf 16040730801) (lf 900814488306475052)) (node (node (lf 12953460911) (lf 2097179) (lf 12953460911) (lf 12953460911)) (lf 64327403610181) (lf 2015470) (lf 112163272949836))))) (node (node (node (node (node (lf 1335429) (lf 117653516222531) (lf 1335429) (lf 1335429)) (node (lf 864788446912544936) (lf 76974940848136) (lf 864788446912544936) (lf 864788446912544936)) (lf 102762089264516544363790356) (lf 3187075)) (node (node (lf 1433739) (lf 7895963154052764991516) (lf 1433739) (lf 1433739)) (node (lf 4362543157) (lf 1071953477733564428) (lf 4362543157) (lf 4362543157)) (lf 6241755165) (lf 3375433)) (node (node (lf 120956816359564) (lf 8265006128515753967656) (lf 120956816359564) (lf 120956816359564)) (node (lf 175926223011896) (lf 134153572876356) (lf 175926223011896) (lf 175926223011896)) (lf 6912794663) (lf 756694357796782104)) (node (node (lf 128105521160359) (lf 7896125293534955274286) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 1153029269094957112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17248919729) (lf 107213927120940))) (node (node (node (lf 13221568645) (lf 6420223625954293252120) (lf 13221568645) (lf 13221568645)) (node (lf 64324987297813) (lf 6125057697579801018376) (lf 64324987297813) (lf 64324987297813)) (lf 16577650887) (lf 3522833)) (node (node (lf 46732801155093) (lf 7895990175650529263644) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 129752305074196) (lf 101716973658265) (lf 101716973658265)) (lf 123709890961617) (lf 3539285)) (node (node (lf 88255274378863047984037892) (lf 7895990184446622285868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 129756868477016) (lf 1728707) (lf 1728707)) (lf 15638257833) (lf 107212584943640)) (node (node (lf 11745468587) (lf 8265042163909842763828) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 1153030369411907652) (lf 59928820162573) (lf 59928820162573)) (lf 7852679221) (lf 864790095440904244))) (node (node (node (lf 92919001325701) (lf 7084333434206809341976) (lf 92919001325701) (lf 92919001325701)) (node (lf 9002857885867424759972) (lf 1153022668803866632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5973385241) (lf 3309863)) (node (node (lf 12282175635) (lf 7896071240443822080028) (lf 12282175635) (lf 12282175635)) (node (lf 11584834534455200006170) (lf 101166210285606) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1990887) (lf 3539297)) (node (node (lf 30239724216359) (lf 7527136367765052981292) (lf 30239724216359) (lf 30239724216359)) (node (lf 126457260597442) (lf 8560118002699601379364) (lf 126457260597442) (lf 126457260597442)) (lf 13429720636300764741676) (lf 89620667334684)) (node (node (lf 130304007577771) (lf 8265060179407863906358) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1153049062452035672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880247) (lf 963870381587218467))) (node (node (node (lf 1946263563) (lf 864774696976515096) (lf 1946263563) (lf 1946263563)) (node (lf 16577388723) (lf 9003056017858387312648) (lf 16577388723) (lf 16577388723)) (lf 761931) (lf 3424567)) (node (node (lf 12416393353) (lf 6715398561528040243240) (lf 12416393353) (lf 12416393353)) (node (lf 12953559221) (lf 16376004724) (lf 12953559221) (lf 12953559221)) (lf 6778560549) (lf 3424633)) (node (node (lf 22542605918217) (lf 7896017207143898185774) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 882806693846089784) (lf 44535120437257) (lf 44535120437257)) (lf 1958063) (lf 918826693899681832)) (node (node (lf 11879702699) (lf 8265105225299742343240) (lf 11879702699) (lf 11879702699)) (lf 6510223437) (lf 7852630077) (lf 1008911876090257472)))) (node (node (node (node (lf 1597579) (lf 123158389325908) (lf 1597579) (lf 1597579)) (node (lf 3691405331) (lf 91268592222216) (lf 3691405331) (lf 3691405331)) (lf 12617996333166656897094) (lf 3449251)) (node (node (lf 18254266380) (lf 6715389547731715719196) (lf 18254266380) (lf 18254266380)) (node (lf 35737953443865) (lf 8707691942095406694412) (lf 35737953443865) (lf 35737953443865)) (lf 14832738461) (lf 3440973)) (node (node (lf 303139) (lf 918826688598081576) (lf 303139) (lf 303139)) (node (lf 106115490054320) (lf 127556637229126) (lf 106115490054320) (lf 106115490054320)) (lf 15638257831) (lf 783709902542848024)) (node (node (lf 128104984289417) (lf 8265105211006091182126) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 1153030368606601272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638077617) (lf 1008900880973979692))) (node (node (node (lf 11074183301) (lf 7527028270378879615000) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593222676) (lf 9002749773083725561864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 5973401685) (lf 3375389)) (node (node (lf 99516339626131) (lf 7379508363183486566428) (lf 99516339626131) (lf 99516339626131)) (node (lf 864792845495992472) (lf 9002983966861419020308) (lf 864792845495992472) (lf 864792845495992472)) (lf 1153045214430691536) (lf 3473751)) (node (node (lf 95119098552453) (lf 7379508371979579588652) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 129757942218856) (lf 125907840344261) (lf 125907840344261)) (lf 1049465172316979368) (lf 756694358065217564)) (node (node (lf 15772016811) (lf 963869282075836468) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 8707836088069808390212) (lf 114912724082885) (lf 114912724082885)) (lf 7852564533) (lf 98961684193332))) (node (node (node (lf 109961364447364) (lf 8264925054926368129048) (lf 109961364447364) (lf 109961364447364)) (node (lf 9002857885867424645268) (lf 8560172030501967134728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709622509769) (lf 3391789)) (node (node (lf 1499283) (lf 7896107269240841109532) (lf 1499283) (lf 1499283)) (node (lf 12617924778) (lf 127554489745446) (lf 12617924778) (lf 12617924778)) (lf 1925315) (lf 3342691)) (node (node (lf 88859811084653856798556166) (lf 7527172396562072010796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 828759099599945766) (lf 44535120453701) (lf 44535120453701)) (lf 15906676941) (lf 963856087936163868)) (node (node (lf 8707655931444491223180) (lf 900825484228100160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1504253957957566534) (lf 1153056759033544792) (lf 1504253957957566534) (lf 1504253957957566534)) (lf 1112522164304265398) (lf 1008913531129298998))) (node (node (node (lf 42334217805837) (lf 8265042148516679974936) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558581) (lf 11812306956) (lf 35737953558581) (lf 35737953558581)) (lf 680011) (lf 3391803)) (node (node (lf 119309428007049) (lf 7084360464600666636328) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 108863999754296) (lf 12685058205) (lf 12685058205)) (lf 15906676933) (lf 3219847)) (node (node (lf 57727112241161) (lf 7527091332868290822190) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 1098979475960266808) (lf 57730333810761) (lf 57730333810761)) (lf 17248936173) (lf 1008913530189774888)) (node (node (lf 16040452263) (lf 1008923970718318676) (lf 16040452263) (lf 16040452263)) (lf 15101206733) (lf 208914457788476) (lf 109956800512067)))) (node (node (node (node (lf 1089541) (lf 6420169582758764707864) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 108860778528776) (lf 16308936883) (lf 16308936883)) (lf 119311441748167) (lf 3211529)) (node (node (lf 12013707411) (lf 774704903452196892) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 1153035863212032012) (lf 106115288719541) (lf 106115288719541)) (lf 778327) (lf 3359055)) (node (node (lf 1351843) (lf 1008898681950863400) (lf 1351843) (lf 1351843)) (node (lf 140750441873584) (lf 17181491270) (lf 140750441873584) (lf 140750441873584)) (lf 16577781959) (lf 819738699561877528)) (node (node (lf 8560118005452542083208) (lf 7896026217641687826484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876619) (lf 9002947957855609290808) (lf 876619) (lf 876619)) (lf 1153051262549885104) (lf 864786796906020910))) (node (node (node (lf 4764803079) (lf 6715389545532692463640) (lf 4764803079) (lf 4764803079)) (node (lf 99517816152213) (lf 9002758780282980319240) (lf 99517816152213) (lf 99517816152213)) (lf 53332287348761) (lf 3490077)) (node (node (lf 99516339626117) (lf 8264952078723155656732) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 101166076067876) (lf 516157) (lf 516157)) (lf 140752589619408) (lf 3440987)) (node (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 135256305746036) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040943819) (lf 878301993364799516)) (node (node (lf 59926403964965) (lf 7527136373262611120182) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 7969930297422576746566) (lf 121510062301381) (lf 121510062301381)) (lf 134706416615604) (lf 1008905283517022260))) (node (node (node (lf 9814001136677395988491) (lf 7896017195049270280216) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 93696104730989123407855654) (lf 8560181037701221892104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123159866687688) (lf 3408175)) (node (node (lf 1253401) (lf 8265060165114212745244) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 12349472824) (lf 4362575901) (lf 4362575901)) (lf 1876069) (lf 3178861)) (node (node (lf 127005875364007) (lf 8265060173910305767468) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 8707691956389057855526) (lf 48933703852103) (lf 48933703852103)) (lf 1957999) (lf 1008913529384468508)) (node (node (lf 1433647) (lf 7896125303430559924288) (lf 1433647) (lf 1433647)) (lf 1504262754990112838) (lf 7986815065) (lf 918839882200670272))) (node (node (node (lf 112710479093893) (lf 963853888913047576) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953558569) (lf 127552744914956) (lf 35737953558569) (lf 35737953558569)) (lf 1810525) (lf 3375425)) (node (node (lf 1286173) (lf 7896017203845363302440) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 129754720993336) (lf 4362592303) (lf 4362592303)) (lf 15369543845) (lf 3441021)) (node (node (lf 57728185999369) (lf 7379562416274619760686) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 972886382975057990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040927409) (lf 819749701120606252)) (node (node (lf 11879702701) (lf 13153894427) (lf 11879702701) (lf 11879702701)) (lf 14430134419) (lf 17181884654) (lf 1008916280780783688)))) (node (node (node (node (lf 4630814725) (lf 7526974227183351070744) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 129751499767816) (lf 1482805) (lf 1482805)) (lf 14564384967) (lf 3375377)) (node (node (lf 1220629) (lf 7084333436405832597532) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 90169885884436) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401457348696) (lf 3539279)) (node (node (lf 1351717) (lf 7084333445201925619756) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 134154378182736) (lf 680003) (lf 680003)) (lf 7047274537) (lf 918823944382414872)) (node (node (lf 3154485291) (lf 7896071253637961613364) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1153055657374416952) (lf 1679437) (lf 1679437)) (lf 16577880275) (lf 1008901980485607470))) (node (node (node (lf 2751668233) (lf 7895981166252251250712) (lf 2751668233) (lf 2751668233)) (node (lf 103916265447573) (lf 140749300629512) (lf 103916265447573) (lf 103916265447573)) (lf 53332287332425) (lf 3227941)) (node (node (lf 810731505810817156) (lf 8264961085922410414108) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516139) (lf 127554355527716) (lf 516139) (lf 516139)) (lf 1990885) (lf 3440993)) (node (node (lf 8412490009117514285188) (lf 819749695819005996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839069255) (lf 8560036937906308562980) (lf 5839069255) (lf 5839069255)) (lf 1941613) (lf 900805692213452828)) (node (node (lf 11068532865973856059404) (lf 900819986669961270) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132676) (lf 9002983994349209714758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443539636) (lf 918834390481076278))) (node (node (node (lf 1400971) (lf 819738700702728216) (lf 1400971) (lf 1400971)) (node (lf 12416639143) (lf 1153035862943596552) (lf 12416639143) (lf 12416639143)) (lf 1008925627905540248) (lf 3391797)) (node (node (lf 10330573028832560971784) (lf 6641602578033813061672) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499765) (lf 14496956504) (lf 499765) (lf 499765)) (lf 7852630117) (lf 3211631)) (node (node (lf 1035927981128999074) (lf 7084360467899201519662) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 48933166964745) (lf 1153022670817132582) (lf 48933166964745) (lf 48933166964745)) (lf 1958123) (lf 819747502097350696)) (node (node (lf 1360147563759878182) (lf 8265105220901695832128) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 663629) (lf 7852466233) (lf 963875879145463872))) (node (node (node (lf 918820095354028164) (lf 6641584557038233780252) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825655849) (lf 17181016076) (lf 3825655849) (lf 3825655849)) (lf 6510321693) (lf 3506497)) (node (node (lf 85837127663780156267462668) (lf 7379562412976084877352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 108864805060676) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 3383707)) (node (node (lf 101716705222823) (lf 8265006131814288850990) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035271) (lf 140751985311832) (lf 128107132035271) (lf 128107132035271)) (lf 17248919785) (lf 900827139401121836)) (node (node (lf 106114751766697) (lf 101166881374235) (lf 106114751766697) (lf 106114751766697)) (lf 48933972254741) (lf 2105569) (lf 963882476215304259))))))
set_option maxRecDepth 524288 in
private def p20706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c31646278d06189a34ec6c50d851a4e362869c8ceb1b1434941a58cea0692305c6750c15000635c80008d231b8434846498dc21922311c6e10c45198637486608c3b1bd430e46098dea1822346c6f50d19192e37f864a80af1bfc02b46638dfe198a25cc6cf097119c636684b88cdf1b2c25c44718d6e11c2325c6b308e1187635a8470858f19c416346098cde0b1a0d2c64b0349015e30e805680031824000460b8c160002283c48d096100e601c850698e3045c638412789c6049a287c3250a1d146e190851a83d30c840f441b3823606ca0aec11902b9056e08c815a873b0c941ce4143822e050a0a0c117028104f608b813c827f045c09f41598232056219cc32106710cf6190833c843b047410e43f9864e0fe209dc11702751a061728680866f0c8419b43498a2e0d220eac0c50029073e0e782cb03a9325e0c5804c992b144c1a34c93812a324a0c2c18504c1324e13480d498a7314c2914c3b809a096e001808883cb04641348c3a82bf04640af815d04b6079263cc48f18f1098608c82608d471bd43514c91981a0bf20a8c11102a1058608c826902c113b62768c3084c3146413043498646109c1a44c8f8bfe12d2336c6ff0cda0b1a646c2ed04990cee190833a9917180418b423f847e08cc16743b98b1a15dc2fd43b387720ecc23a4c8981c60ac2132c265059d1b5608c815e89d714341bd84eb0a5d0986130815e86ff038c1bf45078222141c0a8461b8ae617e20e4c61b0cea1b5429141c583920714167441b883611d2643c59b09e6135230cc6b90c3132160108c60990713a429743438b6a085c2dc424f86460d0a125c24f0592092a640c2d905c624b263fcc7f19022afc0b88af4990305d40bb8ab698ff28745098173141931f659c8ac3044e2aaa504ca091446089c5064c7b822e00ac09d45bf852a0a4442945b98b7e12fc2dc4c79801601cc5f94c77890a01b45698545037e31d637c86518dc21942639c19f03c131c627b814298df09a4131819298db016403e4c6b8b3616da634c5ff096d319e220882098cb01b446b4127821e00740dc81268a6b14d42aa4c6380b20222630c0590101317e300831498bb027423a41618a32058262dc089035201640e94673858e1a0c33946678dd2199a62cc05900fd315e08d81a90029315610982ce98a7190c3684c51880a313e37b86a58dd21a92626c5d115d1312e26a859f08e9312616386770dfe19b2623c2f705fd1b9e37b85e30c1f183c3734c4588fa17a2196c319065930ce55a8ae102d22b1260bc10f024d2c8616f85ea810b025405d40838106000c042462b8c56127a58ac5cd0bf11bb617b86ec95a70b8c2a285ee95930b6423e84930ddf1284315c3030a6f1b0c362867e8187180c2fd40bd817a0014061451b80620ce2287c53707390df60fa8c1686971ba431543458646109c28b834a83d313ac19b4037806a00dc1a28adb159207a408c8183161e0df428c8b150bb22bbc0bf825f02b10df60c18b0f0232143c0b08aef04d2176458a4345811600d41a28add159607a428d81831866143c58d826915e217645904345806a0df41a281e90ddd143e08c850e86fb0c8c562851b06f91bbe619851b0646034c1a5450f82fe097c0af41838232143c0c1815c8437086c16740bf806202fa376c2d906050dfe04a80d4868b0d141bf8acc868b0c8c1a2437f86fe2b3c19186ef0696145c37646ef86fe2b3c21386ed8bae2b4a1bec37f068e0d2c570837d084e2b7c2eb8ae884870c8408b8033002908e611c8243059d1b7636886ed0db918f6377863c883f166c2e74345883e0df41a2437f86fe190628683468c1b183432041e583ca0b3a621c32306890d1e19183469883144c28d81f0825f04bc00a4c3f82c2145461ec5190bf930ee28c815e987304640b04c3787d612c25f0c48d17c130d6191834a9867046428d81608dc717fc30089d88d2f1bfc34b46d98dc61b62618c59b0b692dee2c285870afe2dea342c6ef0d091aa637f86a88d3718c435e46118c221a6a327c6f50c9d30be37986bc8d5b183c3564c2d891e30ae175810a97c7123c5f14c298cc21ba43194be58b5216942a384b917ca1b5a613c5ad05be17b2612c6610dd21bda611c1a703e1308661085db0bba2bca610caf50bbe2c922f0cafb165617845984c1f8516048455b4c1d8c6e1bea60dc0650a7e304260cc6f3181d305e174830e981f0b746074c1580ee042a609c11b023a0b3a608c1a703a1303e24485ad0bd91b2617a86c8981b19e4318c6f50c61302e5fb82fe8c4b19fc04786138c261892604c2af15ad301e09682ed0395301633c865f8dea197a601c325064e11d2600c3f308212ffe1098bfd834e0bb41674bfb81e6122407d4bf984c617f25fbc6f30cf12fd617780b302112fce085810705de02fa5f8c2f705ea25b25f7c1e105860962364c20b04b11a0624485ec8c871bb432146158c2a1a0232ec6150cb9181e30386c90971196637086588cab1bfc32a4bed812a00525f5c131032d1bce37a86f297d3119c1e94be785ce0c3a5f2c6ed0d912f8e03d8be185e2042a5efc2f705ae03cc18180690cfe03f431bc6130c6d2f76079806901fa2f6e0478bd98c621bd43104307892a1282182c4cd098a032c06485ce856f0c1c15b8304894b03cc23f82d701f5128e252846309452f5e13c82f50609) (ReplayFast.packedGroup 6 0x37361678c13035613526d5c2ed1b55372e6e382ed0112017c02c81d09b9306a40444dc785da07dc0d381cd04622ff2657c2ed195d371600580d49b87167c26a4dc18b6a2ce26dfcc35070d05f63118649012605f4032811f03a536e616181dc9b5b017c0d94dab839a08c41674da993420b646d58dad134236a437e8615056e0a441498db911f22164296804b03f606626d4c9a105b236a26dec5c709a936ee1ef80909b730a4413d899902a623e26dbc06d1b6b0f7c1d64d8f8a8a363a6d9c1ab196136c630a83009b57268413682d91b560ada6d7c5670a5a07ec2ca4dad92d21bb46d5c6790de636a666989b09b4f19e46d2c6310d5d368e178807b03a115a62b48cb09b43155c2fd4d9f85b2343435c86fd057e18541814d9d840204b46bd82449b370bb409682011af609326ccc1fb15ad365e2448d509b2b155c0ee44f9865e13e26c9c489183a35426c8c2cd03a5363e03681be9b1b078432a86769b0708046c14d8b85de04226c1c04b033704b40cd456585da07dc09b81a7039915862b0856509a935be0658d8a9a2314046b74d0f88f2344263cc00318f133b60fb8d829803124c6004cd985ba336212ec2ed19d903d604d825c80af03d402b41a58226069267ec2e100dd0cb61728cfc803f007c196423b85c6343a04bc23b012d32960198ca498e300cc6384d8b8bf617e406485110b9d347e68f81ba80df121c0374ceb85ca122431886f301f633ac3404d898902029417280fa895f122c1f784ae9b0f0b5417e46af890e1aba6c2cd8309aa085c5fe4d7997fa08546bc4d8382aa15946114d818c0217ea6bfc49308fe127a6bec293056d30062158c009af70b34164812d039935e602c80149aef0b646694cfd891203f2018c03119f935d6247810a8d5f01ac07e455d8a6215722cec49707e61abc2074097812e1672629c44d089610f44f3414f98a6053a6b9c0e1009907261a681c89ae3097c0ac4d6f89b205bc2914d6d89120b942f74d6b854e06426b4c50b0bf9359e19083230719224e449806b129d35962ba819480df01bc07e4d6382a60a840cc4d618a92153c26a46678cce19ea6afc47f19b1357606880149ab70c8419283be8a1b0e441c4850d1869356623f8d508d5f0f3c30886ae9aaf0f8c24a8d5588fe354434d84a09aa7189c36341c180ee04320dec1c1057206f26a8c2e100d203f26a7cbab14ba0d545dc4d31890a2f9c6874cdf85de34c2569c47b19be2b4a6a6c3f30c95352e2ff8d498ace17ea6a3c48d191d35163798cd09a8712345fa4d41813e1b2a69fc6031a69056e28c815a9a7b01940824d3b88fa309a69cc19f0d7134661548d189a6f082416740ed891a0bac084860301da0c4a69ac2e7054a0c4a338c6710ded34ce330822a845f0b6c090828b045d34c605981048cbb078432e83d299d7027c6754099813234be2cf83f89a5b0b9c1894d2b8dce1a02694c48d05d6030c62f857d191d349e30184b49a4b13c409e4d23828e076a612cc25045534861f7848b191d347e161822a9a3b027c0824b218b5a2c8268dc65503c1346610283169a2f11e4220849a9a2b07f418a4d13888e178a688c4410811343e2a284850be134362428ad29a17185434a43ad872a0eb2684c42f0b56178a66bccd70cf119c63528408800300043384d078b8e172c682c5510a961352681c283188d340637e8cd099ff080c1874cfd89de0cea67dcc0b0bd933e62d98cf099ef12042f18ccb0bd903b607684b299e30b7c67845158a2a056a67ac6390d4d1bae30a86ea99e71bcc2f64cf1845a198437b85ec99df0ba4101831499db04b41234ceb8b460922674c14704ad339e04f810899cb11442594ce3872a0f4a4d2c5ab0b5a2692670c2e90406317a66fc6fb0d3a126a622c6f3188933762408c2699b710d4251424f8a2e093a66cc0a301f5335e3798c2699ab180c18a4cd3890216ac2f64cd18b561a02667c6a508091b8624686e0999b082c3364cc999920eaa34fc0ab01fd197632e869e9997183c37b4cc98d2218d233ac6750df5331e1ce847497cf1be434883ac82770a5c5f3402f805e04ea662c48d1855330e246810a99830a7c1894025804a04fa362c3830d8932fe04b821c997b140465dc4dd0a4508e6001805f047205022cec59d043905760ae8bff0da932e6355840c996f00b419c4cb580ba143a659c4cd097a16ea273c309059d105e20b8474865b139c1964cb1873214f21c0c50d070214ba657c231195b070c1674cab81d2013a654c4bb068d329e1768c108c1b183409444f789ee0502652c4f7027d328e073804c9943009409d4c9f8c7a09d409441818302013264ec38300a1326e05982ef1933123c0844c8783d602221e4c1eb18c50f0e1e18473079131de0f7851518711b260f786c8987f127c30e86bc984306bc26a45398a72016e02d81b2982b123c3704bdd8b1a2b0a12ec25d01a91bfe010804c8a27144c61a46f581b22af2374c50b0a5d1b8617581088d9f123c08346cd8c060c5a365c48d020d1b2628a815c8d8b1434127415f82fe057a361c2e117b91ae61718c768d6f046461f45e19842178235ac021192d1ace1908c8681f703cc07d412b891e3052087c10f0255049608781248253043c09440fd81e603f207fc0f301fd03e607980f88d0709bc364414f8222053a0a6c111029918e634186388c5b)) (q (ReplayFast.packedGroup 6 0x17342e585a30bda1a0423b8c03024e18341c185690ea63132093c32f024d38161f685670bfa17342e58c351be72b946f98adc9c07367c6f14df58ace17f42e685c117fe256c6fa86f70c1e380c06488409c070a4c68489589bfb0a4414988309beb35dc4ac4db7890a15146db4de39aee27aa6e1c293109d0e6e1cd80889b7f04b435b819298bb09e44e3460d859a0b2c1994541859a0b2c1234539810e005227ecc5d01a913e63c6879109a910664a1827910810e66242848911ad0e1e10a8014846f08dc086424185da2ff4609821709a908f6242848113d506c626a80d5064210841c3412788b636fa037cda9030a049c4a6806f12fe34e44ec83ed048213e40d882070b0e16340b18299054e062c4bf89bb05f225340cf82e30fca1fa43f387e30bfa13f411e8399119203cc6cb80691b7a18bc31a85430a82195433686230ca207840ed8211011a06ec28284b9003618321ccc2ef091e0b3c1cc83bf08ea10641978dc2836301bc120894d12fe34e44ec826d036214fc2a4854f1b7a232464d886b129a0b8c2fe85c10b3e17244ef843d1bfa16ac4ee41b180de09044a6897f1a7227641f685950a5214944a685fd1ba2167c65881b1011113e62fd8241929a25fc69c89d907da067c17185570abe158c120856f0ae615ec27c88c91b2e01a431786350caa188c32881df011a06ec0a2803b023e059c0ca890689f30bbc2478e02848325fc4a685570ac6157c69c89d907da1fa46ef854f0a520cbc2cb83c3040e14e40c48e05048213e26efc94d12fe067c3f287e90bf2167c62688c91376365c17c8d139a3618ba037c56700de377c0fd894d035a27641f68d131ba323246dacd970c721bf466889dc9a27374464d82b2835b12142a28d1280df25343f4806f0a7e36d46de88c905de123c0d681089b7b0b8c2448d97183a17ba6dac06f0a7e25344ec84851a2701b468683f78df21a446da43ad8b56344a037c567129a0b8c03789d907da36bc2ca8529075a23246cb86390dfa378a1d6c7e919360acc1c185fc80df159c17184850a8a01b42f786f90df61a4431b806f11920bbc1d68daf0b2a149435c819d18aa14ea1d6c3d90759049e6d48185024e37841fb853f05b209b46fa85490a9e382415b86770cf21aa437985ef08c611942408dbd193617f42e0859f0b9221e44f7843d0821384663c80889c1f123c086459f85de123c6098c0309aa085c2cf82cf073211d26fac26d056e19e43798d771be938262b78aea87ef159c7048ddf07ed383617e86790c621bcc70043f78ace0fdc2bf85fa87ef0fb42b3854f0a7e0fdc6de4e0b8b4609326fec6e70bd536f616c826d056e19e437985ef09120dea626c5cb1b790fde29f82ef091e304c64d8c4d0532300c0d6810d076a01cc03b83bb08ea37f400a838707ee116a0d6c2ef182608cc05b80af059e06b400a4c4d85b209b415b86790de617ac1598c4d18060e0a626cc4d15c13826136853f05b20adc33c86f30bde12046fa4e078c2619fa6fac9eb1a1a256229dc6d503e10e0e17782130705049e16c8da9030a09b40938df5040e0a646ee82fd0cf218c4379853b1c01380e6ad8e068a77380c1f682070532062c153852d1c1214ea1ccc399073606ca11ec2cd196208f227ec5170b9213f229dc48f05de042463c8233059e06cc29d8419898a13342fe84750b9e1064211838e9c13380c1f6848f1ab60bbc103852d0abe158c703c0631c0b304c11e82ce9c0709b410382991bf537d6136856703f60adc33c86310de62fe41598df5193638066fb8d9706f537f62fe84750a2e167c21185ce9beb09b46fd4dd184260bbc16781ad091e356c609812b02123086057801489fb116c1c743838b96171c1994381821237d4085437b9aee236a199cc1318420b3a093cda9030a09b4199837b053214b40938dfd0b29049e296829902c6157c2b18aeb0af217cc09340638a7206cc03183c4847b08d4118821709f21352093c26d069a2b8c6fd8ae115d2136427e852301121b4c02c863d14de0f0c093832f156a08f46eb437b9ba22fe4159826d15ca37ec1f6859515ba14a41e68adb06f60e041c180cb0a193746700851515d615cc2bc82b304da374464d8def186608f41188ca5059e14e41e14ddd85ee3772700c55f04262bac2b985f315c22ba42e88ae7048237fe6d682ce866736a40c2826d06660a646d78dfd87da37ee6fb8d9f056e27ac6fcc6790de635da6fbc2d91286256417a8c0b1aed0cce6d481850665374656e82b70cf21bcc6bb8dd09beb00a40404df3879a2b6a6f8c10b021200a463043338ace17ec19985fc9bdf23944448ded9b2e37ae60682b69bd31bcc3188d0d0d5e226a199c263068a079404382b303e2032c07180eb018a039c16682cb02360ccc292858b083e0e24652824c86670e346b38ca5002a09341998c309bcf241c4bf89bb02b237960a38ac49bc7334c4ee4dcb825a06520c2cdcb030a37862b88ddf8b0e17ea6eec2f512e9376e0458a6e830b376c0c24dd9864637620c2c2ed0bf617f42c2857f068a0614044805f00b20b3c11881ca830b098c5fe8c23042e061428c85cf08420e3a6edc5510a960bb42b385631bad376668285c51869375e0448c13001e017c26a8dcf842e0b3a6e5cdcf1b95375625f8dd38976173a6c8cd91049937461ef89ea9b9f371c1768caf18b5) (q (ReplayFast.packedGroup 6 0xc0c02a86790de60dea26fc1ab059d06962478de28297381c048414985b237e4181405589120bb40da8679029218c4379832d0d5e1a042f7805509be0692088c07b1c1d019e0648b6f0b96087c1c1853300ce2dbc6ee85cb0aae0b6437686770cf2195431886f31bd2078c0f082570222052c0cf81a30f1e226c244868117ca17ba2e5c4f500cd171e17682cf048a04d462b40678192019c5a145339252260c454850589120f8436143cb9252365c454425796d2250a107c3611721076e1f0833f079d07664688d9712a1019e10f83830bfa17ec0b085c116de377416c83030cf21bcc03385ef09120e6445f88a90aa60762033cddd05b20c0c33e86230cf21bcc318853f00ce07640ed40678cf21bcc31882ed036a22a4340832d0d5e05242d48067034b14cc0d286db0a8d076e4e088bf07c2122434080fb0122168c04f80431b3623f20ecc2d9060619dc17681d9033a0b3c0ed8df5040235ea0edc2c30cc6049c67489ff0402164448683e11729076616c83030cf21bcc176837b029319e433b80f319d6082433641278586076412b4063842a2ff202bc48905ca2be407d4001870601bc6d48057029200044a680630ace17f42e385cb10d61f943f481ad13b2083c483829503b5018e4a6897f1a7227641f682130796155c2af8563024e0bbc24782cf00c615bc2a78dde824f158c2af83ed129a1f943f488c900d2034c63185d914de31342bb8126879725344bf8d3913b217f470888c9091201a43618c6314f60f341a28a7280030e0c6d4806f00ae052400041e78b56111c67b4001929a00044dd886b050236640f342118cea36da107c3ed1ac236ba0f3c86b0502076e04381db15ae0bbc3f287e903ce0b3c0d6821513b2005424781c1816e07020edc86b120e00fc464806914261bfc5384001929a25fc69c89d90fc61f9c4dd80011c2223220a4c1490363084c17682cf17fe2cd20a4c1b1029214b41008dbe829326ec435828112fe0bb43f387e3120e051c01f823918ee2d3c518857118b604d4026405781920e0c2f0806f1b5226ec4a6805712fe159c2fe83431ba1015e3f387e31a7227640008c9b1191000617c819f05c603cc24480690d86365c31786350caa19b4311865103b607841078211011a06fc0dd8505029215641e585430036015c00045e181920e0c03785e11b512be660e86808bc317842b38c610bf917864dd8d83120e09fc3f387e312fe051c11c8c77169e15ec5af423985da06d42fd85fd02c22d3c5ac85870b2216342ad855916ae2d4c5aa84d907be151c36b860718b602242d2813704722d6a1c1c06f1b520e0c2f08af900912db6328863495f32be45a1cb6f16da2d0a5b7cc6319bd2db66ee82d9060619e43188dd304f62da66cb88be9687377416c83030cf21bcc3188e0109f313e45fa4af99b0613d46fa85fd02c217046ee82d9060619dc1768af8922f35dc48b4af9966a34dc4ba4af3826a31624fac5fb09eb2cd4579447380ea0052024c3831b5201bc2f08ddd05b211cc0248e031c1901266d4806f0706178423984f51c2a17f40b085fb042a01242e480d48093085410b82cd0412380c27c8c0305b2377417e867705de304c4fa89ff040e161c2c6859115f2135409981971bf60124197801500e60f0a57cce03196237ea4ffcb6d13fe2d3c0ec866c93eb380c16c8ddd05fa19e43798d77131913d6177855f09ea37fa27cc48f1bf513d62b1855f05b2377470182fd0cee0bbc6098209042e27d42bd85f30ade15cc5b489ff16e219b427c84f516d62d0c0db8df689eb13d42e88b6e89f313e426a819f0f4127d610b85630abe380c2fc8c6313ea2dcc2b8857d1bf60cbc1e149f585de304c27c859f09aa367c40144739bba0b641768e03166a2bcc16785fd0d6e08242e089f483a7074c2c381ca846f14f40e98473046d27d6180867712eb198c57c89f5158e19b412c81d912e92bce2b1855f05da02246eb805915d30bb42a8813703a517860648ae90bfa171c2e685cb042636f470a8089166a0034007806100b22bcc2f083ed1ac20f0c29e832f18992bce420895b052610f422d8af29c2b0bbc709cb35059d382637e8df38c2a1bb259ac05f01112ba62af8dbd0112003400780590bb217cc6268aeb15fa29fc2b8820705262cd4099884103722b0a2ecc5f90ae615ec5708ad70bb22ba26e4c19f1a27344c6cb4dbd84260bb46e482ce9b2702bc05b801487070e0c0378da91b7a364a6ecc5b5049536f62b382d90bfa0d0c6308dd31b7a0bd413d8e0c9b7b367c4e388bf07da365c6de86310a7e19e46d782b7052223f26e9c94304f637da630c1f71be50d0e1778c9b0166337c0658dd918c200ac122824b042e374c1a14dd983ee37626f9c1a71846146429d8d838a5a360a6eccc2317fa146410b85ce9b27159c2fe81b11b26367c1a28dd91be607ec6fa8e0595f22bc41e68aee9c070a4c13d88609beb0a4413d88fc9bb30fb44e3827b1bf5364e0d884191bed06c60fb85670bfa17ec1768bfd1846304c10b82150a3205742968d7b0b0a152c2a88dd903610e0e03783831b5131be60683028bc3367c46b8d931c050e0e2b385fd1bea178437d86fd0c6e18546cb82b705220a4c06488250e5a20c41c1852d03f604cc63745e1819235246fa85670bfa173416c8e0307da38142c3858d1c12116c2f04e098b8e) (ReplayFast.packedGroup 6 0x5f613b817d120d085624182d703eb029407d41cb82d22b1a0e3cdfd120e0a54435418185da04d45c1417d84fe0a54430415d85ca1aba087c2e517f5031e0e580c7021e1fa43f281c702ba08f40be415d838e031c08781cb03ea1f943f4815d17fa08540c088c883eb031c0e385671845071e0fb80c6821f031c0e3810f03ea0a8c0ae423d834e0bb4096823d039905760d3837b02b9097e1a98a52838f043c06381f518460bb418a81a70ade36aa087c37d018f031c0878d7103630a6435b4185889a0d2c06e410f839606c408780c712fe071c0c289d30086058c6f28a111376032402941c7839606c448389f5039606c406382a710d606144e9844d008209b40e34215859a085423941c793a621ac06e86290c621bcc12f8be3038e276419c89dd009e0cac50a425f825a0bb4464897504bb0b945a9421785ca122410b41c785da02dc03a81048363043c1768c5e830716d41234181825a0bb4172818116b209720c0c48905ca0b346bd8b57180d031e0e5810f03621adc176830f12fe1f943f480c7025a064c0c089bb042609ac12e850b0b3613a426f84d483030bb4187818110d60a0456b418185da0c3c4bf80c7025a064c0c8804b13a6032c4ef86c507c20cfc585858118b5031e176830f0fd2241c6f28ad7158a26ec0b582131422060c0638514821f0604087825f02fe0562087c1cb03021f8c14c8297120e0a6c435803f04260bb40da821f147a283c0e28caf059e281c50681c7003a05a450f8a1d09c6163c2bb810f1432288431f83a70a621b642a34a3d83021f8c14b82990536087c00080528fc708043f181810396080c4bf89bb028e32bc5598a3d141e05d4567858d15a928f607382b28fc7072c10189068db70b945fd86391a0114861968bd9011908e611c817102d62aca11cca0f02ca28320c0c2030301070e0ce81e083070bb436d804c83030604064820102b208040e5890712fe26ec0a387e70fc6087c00089d304fe14845aa8577047106060e58201120e070c0ac821303020bb40c18cad18fd060617681810db704d45a741c3839608040e1897e8bef0bb409a80b70489070e0e5890710d600fc3f287e905da087c00089d300a617dc4dd821304d6137c16785cd189a070c2a0845b18a614842748a608bef051c13e8a308b8f01044e94565850221aa28ac2ed059e171c05a8c5682b714540ad85f682af055c0f84473980e01c4239423d8412152c6c241cb85f6072a104c5510ac9072e02a86db03ee08f45af8e030412069c6038075025a28f417a82d91816072a51ec7cf0f9635e20e5c2ed039508f602a8dfd0db6015451e41cb8396073403d853f047a17ba5c1c075039528f60fb8bff05662b5a51dc56706f614ea36dc055043e012436d820914760a64176812d0426091404f82d9147a1bdc37e834b0c2a1bb442789831b862da6020844d01bd28f614c821304ba168c2f685eb090a120429f89eb00f615aa51dc055043e012402a86db1bba380c16c83010cf21bcc48b820108c22e542268ade922f35dc43c46db80aa37f415b86790de6015410f804900a6245c5b48b83007e2e5451d8b150b9a148436d85fd0ae628f251dc45f0a4211345308a650b1a28ea5cacd7713c92e0e33e862310de010c5b8491791da0bdc02a82d91bfa0bf433c86f3122d2da602a82b300aa087c02480531bba0b6413b82fd0cf21bcc5098b69007e245a5bdc03f008224325b8c3e101212da6029884f10c220c4437814702b2010c5184b5f834e0bb4096829902a60734611856d03252d6612285a3013e2be45fd4b5780ca14fc10b4b5397f61a0404f8e0a969f008c122427784ee0a3c13c88fc84ef218413b8830968700fc021886e841308245a181f7034e371c0be8ced0aa615442a58c070482002462c4b43841201540fb8bff1c062b5a3c7c5fb0bf2155c2e08bee8413015410482010f1e2baa4ffc2d90bd91e3e10082ed0f1e0a6435b8e1312eb080409682cd1af6301c2a9857f18b200840ca478f95ae19d470146db8af61b0e2e685fc841301541768209056619d61098e128413015433a82ed0412384a33ac2b70dda370a104c67700aa08241098ddd1c06056456b8afd0af617f416c85c112e917862a48cb08ad704b410081ce8a6715ac2fe44f98aa6073a27acc6f0d5d04c6098824a86f715ac61e81f084af369c15b41d98abe36b20e9c2d70d5d019e2ab85c10bf9015602a8067053609b427c82a702fa2dba033c21f0706015414d82a700ce09b46f785e103b1019e02a82a700ce05f60fb85670bfa09846114067843e0e0c02a84f50bf60b64136829b1bba0a9c17e86790c6219f41768e1305da09b4166823103a60194196888911a2148402183e116f605f202ac05500ce087c1c180b31936337c0658c8508ae03c2033c0c900ce14cc02a82d904ae18c431c86790dfa0c0c6bb82f51391095e0fd837b04ad076616c89c103b20bd46374533843e0e0c02a8067019214ca2f0c04307c20244311867d0bb30a4415b450591ca2224282890c8a6735246fa82b71bde19e431881d904ae0f8429985cb8b222b5a299c27715e1146608e838686f709ec56b434387522e0a10bc5ef183a0cb202ac06700aa2ffc2b383430bf90156033856703ee308c08c8063034e0bb40eb805505ea2ffc3e785fd0a722ff428c8135042e34140e6405585b2)))) (q (q (ReplayFast.packedGroup 6 0x105617a8414838b17e4175831304c617ec04d82cf03b207fc0e28c8902092e466018c4a970704f4619409b81362dee2d0821c8d3f0b7434f4b5f8242241a34fc4830d3d2d660a3827f1b7233a251ec48f016228f25abc2a31a59044617881108bd7028c2f54b538b5626c25a7c12115852d0e0908ab495f329c463d8ab694f30b4c1164a3d80ee041a51ac2d305aa24da2f7c2d90bdd0fd61fa8474941f067c16d8608922f121461346e385d60c52362c5531b4517c616f85f08d730a7418946b181460a14551469597b208f20f6c2dd03d919d660c8679050e0ada333c0ab155110561378414899b0b7426686ae8cb3170c21785e28017002c044462785f233322b2c6270aca2682313c28704ea26ea310c20b045507ce0f981531845182e2d98481014e33c227ac2d709e9072e105826f039517ae05388da8b8f0e0460e8cdc8327045c08c81928b4f0e541ef83d2838f12240e341f18ace07c22b8c5a70b5e12e22b2c27b133102a610280a887070e0c31941ed983219e4143830083b307b40ec40a9853a0c5a050c0a10152182a0f1c6011a91077e0f182bf03bd13de29f83c2899b18e437e8c0e838f071c60744158d06199c17e438185ba120c05580fa86ff12240558cf884ef0bd4180423185ca122431886f3046102e601180b8846716b428a4231865a306c2f74033806613da0e5c2fd180a08aa0e3c6fb0c6e33620dfc005009906960e58af482fb00ac014824482b7020c53f40c7972e17445c8405585aa06fa024c069151100060be8049030a01542b8817d04da0124063821f02b6159c0008087056617f40fd834901ea071c6cf82b715ca2b6c33c867d0c621bcc3118d9704620694177827701260e02118c82511a20f340208090838f01242b3857102fa056c2fe85c100aa0b8c136823282b715c40ad405582fa012402a81858ace2fe202ac0c70ae2253402a884105b205f4136821f12860bd40008301046225440c2867a82fb01240be80d3099a087c0ad800108be071c0fd85c682fb0124266821f0002056c1bf8d9902f9056e02485670bfa170410f80011a92031c065805513be25340ad89d3092e326c21c833f119210546cb86390d610dfe2b2837e8a0b009c1e141c780a6071c28245c795be167e2cf844d088e27922cfc879088a21ba2b8c2e7009207f462f45659c0615920bec17d00a6141634a8a12899b012417383cb83fa0c3a1bfce03137508ce2cf886a836f06dc2f542318d8a21020c4c4cd098a173a0bfc1ad13b1056e0d686e281eb046c08c81f0819f033c00a406f805200ac1254049818e012407a82970532081c14d821f0d722844037805281eb031c02480f505de318c08280b70466304c167837f00be06cc2678d5c81eb03d432c8c63018e012410f83cb02b6081c0bf818d031606240b18b350112002c006806101aa14142c885870af619d429e85fd0c4e1724210806f07861acc310823105b2171a282c0c7043e17ec2fc85710afa157c2b184210cea189c1e186b30462022c5914231943a286c2ed8a2282b703d41e586590092087c03780890006013c50885c705b2188207ac04905ce318c07a81050466384a07ac60100920a8c0ad82e718be0a9406385fb0bf22cd4044857d0aee0b3c001804d068a08c407a8421071e14145a18803943a283c0b48a0c879725fc1e588a88d7301bc34acb4316f620c233aca6d14ee281c5358a7514f2006c26e812906e618f43698d108c4f189c44d806b12ad196602480c700aa0a9c1038de68c9f111c4f7462780d231920e0c48f05de07022cfc1e713b9106616a830287070d2c06d409385de123c64d812b18f20e0a024c41901261804024859f033e1ae451e86e31c12378a310c6210dda19e433e86f30c462e545b88041122d18864e985c713ba2dc466986f30c41167e063894d05b21bb433c86f319a6256220cc0c701261804494897f05c601546e182b70cf21bcc669898c870730846c542779806123c4014093946a2be402a80c700920bbc10f85fb0bf2155c2af85630832189c35b83830126123c2cf82770a5604cc0cb81c1009d09de103827715ad024e1c180928c4f0bbc33a40938126067c17b855703c20b5432b86590c9e19f46c78b4f1b0d024e4278989130636dc1ef806d00821a5431380928833015406382ef043e24a442082d907060bdc4a8804116e2187c31186550cfa078417e819d18aa10625a7cc5d10e92be651a80c7129a25fc0248d3913b228f65b78e10946b01241778312837b01b42a281bc88df067c2f0437d804602ea024c37d0092232402a882511520bdc063889b05c6087c00088d100820c0c33e862316e104c605a81308093122423783cb17be11bc17d805500910f2e17d8055018e087c49483cb00d218d4311884f05f600044c18a3180820232237c0c7043e11bc1be894d00d2365c31a8623011a00042e34a27833e06ea237c0c713ea36d44a64411892e1a5c35483d308de10424fac6011a6925d65fb83028b8f171c4354049818e087c4a688410092254402080890006013c1498a128fc72fdc34046db8b9e17f2362c04112a118fe05286da8c530a5406e45e185c608ec63a8d8e8a630814187451595f2365a284cb6d037513a6034852089bf28c45138173146911ce2af85e086fb0b9c3008312865714246b4423d87be023a0fac48303e9) (q (ReplayFast.packedGroup 6 0x286c19183210db61c861a8835d149d0fae39083ea94370c8c1908b4a8db72924340c36914ad12a6191832114c90ffe5818b0d06aa286a1f5c32306420fac5268a55069e296a1f5c32306420fac1ad836717450fae191832117520d545db43c78992134406586da86db0c9426084d10bfe300c2468c891b810c9e2468c02864b0f1c1b683eb07fe0c941938a970d0212a423a46818646329c56e8d78895712ac23a43eb87fe0c8c58b8c1d06a20fac59643ff87fe0c8c1908b0915fe0d5c5498b0286db0f1c1a6832306422b6456e836d15fe2c141b0835d142a2c0c6bd84a30d7a1bcc3408a1d01de17745764a1d8012013a1b6c3c706da0d4c56c8add069a0d445928355143a0024655436d878e2b6456e834d06460024587836d06d2285c5868d8315de03bc0274d83898213442da832315b22b7458785dd16252b7656e8b2319fb163c5754add8b16163456e4ca786c60d3c5864ad9878e329c60e83230b1a2b641a78ada95b30c8456c4ca786460c846538aff06b22c12653c34f06ca2c3a60ec32306422c241a78b168e431c8419183211839097e1b6825e983b30745248357149530761b1835114a51c861b58d828e3b307467e43fd83ee329a1e3c7f1078e35ea1fdc3fb0c950f1e39083c707d7364c5498b22878f0f1c00480f7001e1c741f5807f0e421ff403583f114e90f1e26884c10b6a0f1c1fe85ab16551fc63908489060e36143f8871d06421af431886f3065a35b4032853f07da0f0a6c2c3c71b0a1af431886f3065a0ea46b64d858e42122418347f18e42368c1e386bd0fe21ff2664c06b19910f1e390832116020f1c39083ff1af6122419686310d7a0c1a248c5ab19ed0f1e0328d850b0a01ac38e83ed0e420ffc6bd83c701ee12421e3c32506420f1c6c886fb0d3a368e25184410ff936461728cd30ff90ffe1ff8d85152f12ac60143ff86422c021f5c3eb07fd1c8639083e31b220c8454b880f15262c2254bc4c109a216d454b4d5b8c661a942034a97864216ac5834721952e1c846ad83e3101d356e1ec83ff0ff91c8654b871d0fe21af43908d91085212246ad8d99892a127a390cd9107b211541ff863f0e4136466c883d9096e17fc6c8c3e31af7203c6adc5c719d10ffe24583fe99d300043dd4809886a202254bc3a50746085a3f8c6310de6043c20186808e3b1fc42d5871d0fe2130426883210d021bec31b810f0b6a35ec59547f58b46027c02b471d85ca03dc004800f085233a43f6871d00fe01ac35786310c721af437e8d7f1ada1fdc3fa8a938952300a3fac32115260e8c6c98a968e3b10a467487ed1ab60b9424487f50e3a1fdc24f8da50d79356e24b87f51ab61c76228871d0c7e1fc2674cce91b22364c6ad4d9187fe122c6adc4950fed33a667483d91ab6364c6c887f69b27129c6014d918912127c67b86bd0c62043c20187f09ab7356c674c48906420ffc24587f719d2127a6adcd5b0fee12b46c24d5b87b233dc2d587f087ff0c941908d5b078214fc032821687fb0ff41ff80569b0b0c845844d8386460c841b8835f174135e66bc8b2516320d645864d7b88020ffc5834d799af22c6c1ae8b0a9af30dbc1ab8b0e9ae30b946058d6c829f05bc01a814e9ad7025407280d49ad30fbc041857d0af22a226afc0bb1a6a030269bc2eb0209053e280814e9a63200c0ba816f15650e0e052838303e934b613d82769a4b0294087869b1a2129965328a59174e0dac5e04a659a4a29941aa8bb49a4b0d441af8a509a3f2adc5638167142531be63784a49a2310ac6bf4d018d36127267cc2ed025a364267bc489093630bc3404ce98d7a18c4379832d1ada13de03284f68bd31b9c4ff43a1888216ac24283f30926345c35d86bd0d461bcc20285ed0bd20aec1d0864a99b7031429c4ccd98f2336a338c493086a127a2b4ccdd0b6619c2098c2a7026106be0d78568873311f41cc4cb185ba357a657c2db1a3d324616b8c90995b0b8c2f64c91992203f2644c5ab0e95307660e8d0c887f10fc484842b121510fe21f8433122932165a38b4b949a2d2c5304c7f894631e629b82b695e70bb40e68af303a10cbe1c58321065e13525b0cceb0d792d5616b80fc968f2d1c5d6835517792d2e1a98a54968f0d841b68ba2967f0bbc05b802d0209146617785190492091c08b8d92877f123c1df4b3d822e04640cb41a5834a2ada59dc3490bf928ce1768dcc86870d0c5c949859aee2612516cbb717860d8452d4a29956e06e457b482b889610d4220887689bf37546184177905609ec416416d945a05b4514816902ea137a0b6ca2d02ee05b426f4a29945205bc59d4a2d945a28cc0b2817109bd28ce5aa8167148928b65a38b3f02d628b2515cb4b145605a40ba8a32945728ac0b78b3c96972d2c530816716c131d617b897498cb0b34165824c98c32b746ed8a1098bb10d422089da98a7059455a44c780d622421c3c2ef18260e1c16744bb898e12ec2da497585b225d44ff4c4b825a35aa619cd7705b2302a60dc44b1835308617c8ce8983711044334c198d3a128a206c6e50d521032603c44b0bc93016249840c97fb0b8c48f4bfb8a8a0b8c69841dd833e0772371cca51a4a31ec1e141c5838a1b8a5a4c12116912fbe2cd85b70976107a5a9c5ad16a52f9617583128137026c1674b9580ea02c4082426784c60aba04dc2670135) (ReplayFast.packedGroup 6 0x1ff6064804c8537046408b8c531589042e0858163000e01343fe8a248217019408c8117007600fc11c8d1f05361fb438482ef021601b4247871e8ffb046408b8a110b1a200a3fbc75900d21cba3f8c00d000e046c1c3807d0232045c5388a6b14da0a6414d804d140e059c3ac8ded0e5d1fb638080690e111fa62b385fc8923110424847e18122354c25047dd8e42292207ac0f50a711f666a980908fa710dc24f47cf89261d423e2c5c90b8a05423ddc4371afd1e8630185f88f37027c318810e8f2316b414385e8827f120c055813e8a17142c2d081508f0f016401480088edf37ac6a84763856a2b5a3abc08d17b203f23a8c479093d1d2e16c8cd317ee2f5a39ecc550b9d00260048bec8e6f002466d451980121462396c00914650e1e0048386819f002406741d580120752049c009012514e6004853884830024120433380120cca306c0090c19191e0048c4c8c8b00246834619801234122b0c0090ac1185e0048d5c89ab00246b041718012315a0a8c00909a900560048014806b140401a8171003618640a886170502011230bc4dd193e185a30cc03509ba05c400d86450c8e18f430c8129051a01121b5c36b142e0d4450a436b86d60d7c57f4727804e0ce2183c3e3060d04be00481d1039a0164097471b859a0b2c1224705948229141ac8a428c231844416828710511846146829311dd16ee2dd8611152a0e8c5484611874e0ea45d445bb978a2a641d28bae8ad30b5c696453785a60a1418044d18b5632b21fdc3fb1585133e5398ab903722c421e3c06914fd0db61ac83731491003e24083f3014e15a2004c00f06da0022192c2f70605063e1b08a4a80ff0bd4564400f80fe003c2478c02801f003c23e818f0ffa11046bb86fb06471a746cc418f88fa0e541ee8495001e128435e86c70de618540c783230e7a27fa191c3231aee34343c3432385b235dc69687270f8a0a4c5ff830105ee1e6a0c7c4950192032c1e3855707a61844360849b1a2e2022066c537060101fe192800f00fe1d440c784ce80ff0c8c00780cd0e6e0b64696807f0cf1133e23e867089930f742504323864a003c382844b08fa125424f818f8d7a01fe3798d770e95003e0078089031e132460187dd00fe10a424a876308ee0f8c2b385fd0646126c2e0871b0d7e0a5430783ac86433524044418f89920c843e9818f09321184191c00f019202242b383c686430f8c2648323064214b4267804b1ace0e2c22983ed0fc21f741d087d8899f132424c800f180601fc04485670bfa108422d44c99b02159c0078088898316b459c440384c60c5a10ec297062506ce05180da82870bac62f413f870233d4204400999d200243f4813f002612044074013850e16b416c8c2719e21bf415e8db080130c943ab82eb0002100c62f87bb064a1d5c17584cf0982004c00484d1001e07f4101830d040a06cc3c881430ede0484167821d19821cb4026803f1419100e00087bb098200242018203040a1e440a18c1f0edd100e192875705d60c3a09fc13f0e5a203c0538ce882bf0a8c18b414195de284c1b08af4827f100c26084d1027e03bc674821f02820a840af87f7101e16ec2d883230642288c3d08b1282bf1f3c10f84c90982134422988130b9e203c2dd85c30b622cda0a0c09f080604fc674821f01de1324260800909a21dbc0a0880f0b7616c40558ac114122b9c3ab812102ce1e4456882f102bd04fe674813f0fd20a1c10f84c109a216dc2d68afa8f430d54583413f813e130400487a1053e1fb41738213027609141018205027d1fb63d0829f0982002426887bb0b6e16b43f68203040a1e440a187f10edd1e8626084d100021eec2db85ad0fda1eec3e784c9098200240fe8203040a1e8461c879102861dbc09081471681286e13f814716b91fb63f68c8a8fe30a2c5a447ed8982002426882a505521eec2db876f028216b45a2812119c21e423d8c2d919f51dfe16f8c0b19b9100e04f880f0196130426885b501921f3c26484d10642204c2e7842f0b862f2c5588403176503ee60680fa8e7b16ac39e474187ba2b4a39ec5ad0f610fee512816715a90fae2be85fa86c71af4081c6f319b901fe03f87e906c61cf424787d907ce1f7423b8321092a0e543a083eb02061dfc24e8aa5160627ec1fd86ba8eff01fc22087e88e8301fc3f483630e7a125424787d90fba01fc3f484c109a20c842da84410b56345c5d886bd075231121f5c7dd00fe1fa426084d10b6a11042d58a9a86c701fc3f4818f0fe10c9e1f88c6880ff17fc0c784b707de0fc43f6807f14fe01ac036874117c21dfa03fc4b707de0024007832700fd063e0c78a1d06ae0d8c50d8add07d5286e0c78a1d06ba0d8c50d83210b162c1250ec32106c60c8c57f4363831e0d441b4836306462b745874a1b831e0c8c1908b1706a22c22297c48d09650fae191832107d62e941b78ba087d70d741ab8baa831f0fac190852f149a296c50d818f1439296e532852f07d6296c0c78b7e94cb162c52dca6514b616445be4a65949a0d4c1908b0294b72f1c526835306422ed2526c323161914be191852f161928765bc834f16e914be1a684c9098214bc1908b2506a62c0a50dca1b17520d4c5e14a1b86b20d3c5d644a9977e0d545d843eb86420c8c25483eb0db6162c53246db968e0d7c1ba836b174912a61f584a90b16))) (q (ReplayFast.packedGroup 6 0x9aa027c04f057d0ffe3fc871d0f05013e1e6838305f617342ff82b30bf612dc08c8007022e0fc4027857d1ac90f360658382870b122416b830306c225d21c1c3830bfe132c26980c90b9e17e2123c2ed048d0e0e0b9848918260e141c182870e220bb43848d4b17be1c321c2c2930707132c26985ff0bf2173c1318afc80af00e401a805686d7047408b8c8c86c3168c33c879b0495091e08e8117048b091c3fa82448667122c25842bf8bfe17e20b9c1730537352c2c0417382e61c04149875308fa0a6c3a68c790ce10a6e14d80d30e650a6e0b987010ea6112c23e8bd7064619fa0b9c0c90e660bd413d8172847312042d5842f0bd1088e2ff84ae844330bc33841f98bfe2baa0f5c44f096d023604682bd0c1506e6105860a834b11f44ff41938fc60c020c8c43d0b86178a0c2c4410ea1060e23e849e82e730cc3a34165888e0e0a07cc06901f1048e22187508217178c37582b6806b00d40918722806b00d408587ac824b186c2fe41238e2202ac380410b81461d1a02ac6f90dfa194430a8055057e0bfa080c36b07fd03be6988803159e059c55f40d98232045c5618ad502d233f4599408d99ba2fdc29b4035814a029c398401d800e045c006801d006a036407785a30202023428c824b00fa0384538804f0a5a177453b408d81b2048c080803b006a007400387730192013c388810b0f260234311867d0a5a064c10287a705aa0bdc14982fc821700d406c81010192001c085804e824716b4077410b83f614b40c94101806a036408b81190b060642040c007001a01f464c808081df03bc26184d30b6903be006800701b2007453e807d001a001c28c8813022e2b0457d811b023a032416781011552088c3d382930e21036601a84c309a60a6406c85b70b062b9a06cc035053200e62d68808806b007401a80390eb220a440740398eb200e43fe8007001a01f404087590232045c11c88130dfe1de464d82830ee500d600e803501b229c40778119023a09ac085872f1b2e122431886bd0b9a1dac3388a7f0bfe1db2085c11714d6130c003811b09a600341c3875d044a16f453e40d981de00d426584c30232001c08d84d3023a045c006807d02162adc56b8813040e0ccc135838702021d74551822701b1042e003800d00fa03bc4098761000e046c00680c9070e1c1c142875c81df00d400e803901de0a6c56b40ef8232047408b826b01de2adc11c80c90dfd03be003800d00fa020424784c30232045c077823902ca05cc37f80e9159e2fd4566858d18d6177c59c40ef8232045c0d2858d15f900e608c811714d629b40b28a70806b007408c8007022e00d45358a6d0072203c0b4816714ee281c64e858f0aee29cc53a83cd14f500e600e826d00720a5c3f887608073007401a875d0986134c2db85ad14f900d601a826d003a130c08c800709a6045c006807d102600e408082ef01de1d843ae810b024616dc2d68ad115ce31f415b85910b1a19f458f8b310c4602341b9814e82171d7426184d3022e16dc2d68ac081df001c006807d00720bbc08084c309a6045c407810b153e049450686b501de2af42db8ac1080216b43d64125822e0464559816f17ba2afa085c007001a01f4409803905de04843d3826d056e19e43798d770f5900e6003800d00fa204c26584c309a6047401c880f0666081a01cc0350996130c269811d06661d6a01ac01d000e046c08e800d03ae00d403e803905d60b3a01cc007001a00740eb803500fa067c136811b023a081c40789f30ec20b5417b8d870cee19b41678117156a04041778aa104421d7201aca6f142a081a00ec5810232046c0f8801d006a042c01c8587162900e60fd80388217045c51481eb17f100e6085801d00da00e401a87670ed61d84690876d07c6333201cc1f90fee0bac504401d803a06142c0401d823200d45638117156e042c3ac84c3023a0944135801d0c7618f432186d300722bbc1a4834d0a5a32f457a401d803a049460b821f09ca03666358afa806b032401a870904da130c269811d022e0364146877305ce060a06cc70905261de201ac26d0216019408c80070236004408e811700da01a4064826b006a0d8406c81b9059e16241f68abb0786022c506871f01760e143f686f5153d036603280070236004408e82cf0b120fb458e83c30116287c38f80bb070a1fb455380d9164d0d8608b874300ca001c0278349099e0d840dc8a1f01162c742c787aa86c3045c506808b1576163c59e8361157d1eae59e8b2f06c30d843b2474395c606e455a471f800e00442478bf28b131d0c38f82ef05d61eac14287d4806b032401a8007009a013c136852d0326160e0fd8581801a022201ac10b019200d404583d900ca31842c38a24806b09b40328119022e2874510858118c22b2c55d8583167a00d458d458184da046408b85890b0206445628ab515c200d638380410069288650c858914212876003804f009a09b429681930b12161c5914a0980ca1fdc6ba8766901316ac3d6410b9012042a409c2eb1825042e40987fd0192042a3fec1630232001c08b87fc8217042c5048a158612304a504c16305691ff63fe8d1e9053034c0648163099604640038117009a1c2401f88030b1e15dc61a8a1914420f3450b481395ae203e08c8ac5022e2ad40b1800702ce328c508480982c6046400381170472) (q (ReplayFast.packedGroup 6 0x104c20b84d5042a0f943f74417878e1d22209c429073e104c199831906360a4c20b804107ca0ddc344862d1a822da220bc3c70fdd104e24685ff06660c6418d8cb7082e32d420944178bfe0c6418d85f5083a2e9a209c417174d0ec618d8c43162d0cce1f88332827f16c409f421586320c7c24180a51ab60852199c3330852104c1d883c71a8e1d22209c455089e10a41d8831f063a03cc24483c70e4a201c14981c70ede1ebc3c2858108e10cce1d883330826141c06587030e92111c1e3441387620ccc24480cb08261c9414981c70ede1ebc3c284710cf218c40e982230ff511c637685690f322ffc3e144139aee16ac2e3863f0dfa1454389870b0c2a1bb42b484d2866714e41d88333100e35dc1e3863f0dfa11c430a80c90ad21f22199c3b10666104c2c1cd9f03a618c431c86790dfa1bb42b48d77181e1f0c3c2879917fe1eba2c0c6770a9b125c325441388261fea29cc3b10a0e1d3c3a48413885e0f1a202c3210d56103a1f4c7ff04761e2a1d8c3f118d20fc420283b10e760c6418f842908aa1f6c38c848307d10ec61f88405091a141c1d8842908aa1f7c3ed8719001e1ea41778d8b044a330a202c319063e0c6c30187a10b8214e469384b708ee12343a48429089e1d3c20986a90b561a8420245398f4217043018d27096e122c214844f063e0c6c2a685390ff6201c20986ab0ac318c40ae454d863e0c6c35086a70d5218e4209815d0ffd14e62448319063e16ac20245378d46101a1f4c5ab07d2362228cc5ab18a1143e3028cee89bb123425a44d586320c740e984871991134e3878bff0e2d132e2d5897488e31ca4217872487f7122c61b43e9999e18ca1e3c319063e16ac2408c511aed0e162408384870f16ac2408404870b0c6418f831d0b56333c23840df807e0a2406f42c985ce315210cc44b18fd07360d382c904320734267802b00290dae143808c865f0be46914321863a0c7c30e430b8a4a0e42163c27b050209d4429429b95da2bd41a98aee84d716e457d42538002269a003c00704d50896003878683b7001c3e24009800e0022097c007025d07560038736831b001c197418b800e2e42067c007019d05ce00381d48127001c0494151800e14e208dc0070c8d04660038644822f001c30c40d9800e1582060c0070c2d020600384d480fb001c3594057800e054200ac007002901361ca81da801b0fc425b4007800e003406080888073112c315403581ca1b2a00ec1210a11006e2d68974802311f41834007800e00441858c1280230034190400780220a6c265800700721d82003c4cb00220a6c003811b001a07ec10087970ef200743de801b006a0e1c3d3403585f20b8c0cf89fd08fa082c02682c680371de4003800d078e1ce2008c29b08fa0b6400d820103ee00d40b980570eb60bdc4ba8c6f0b46004404f836a80af132c14d803981b20f8c591403585e2304a00dc29b05b211f4265801d003600d401c82f5060619fc026c69d060d00e608b8ac30232001c3af877702420fec3d18081009900d600e8119000e045c006817300fa29fc3fb805700d20fec17a80350196013200dc01d0996045c14d8ac302322b54003800d031605cc03e8a7f00ae0bd401c8011003609b41c2418b83f60074265811705362b0c08c8ad513fa0b6423e822509a6006c0c587930f460bdc0cf86ed04a631220c5c007023600341c3401b82c60adc57e867f0316063434e8a251666006c28084dd025218f43698cbb07d2112425144d38ee20bdc4ba85ab0f0508960fd801d0996045c14d8ac308fa134c137822518ea1e52269ccd7056d0a6e265829b0fca134c3c68001003a1edc3e582f504de082c6c386790a1e1db40fd879d13fa283a287c117169d134e14d87e5040207dc3b6879d05ee00043db82830efe202a265c5910af616342658119000e134c08b850f003a16040fd85fd068a173c0658421009a35e4077838f0ec9143e0fb85808a170bb462a44f79a960222272c2f50f6112c62ff852e878f01f41e3408185de02cc0408cde8763113c258405d80ba0ec428744cf83ee3042261c47d0b5a1b9c6134415800a03520e5c2d303950d961af872084bf0d9412f411d823a142a1ffc0231ae50f362a68db287070be43c7436185f22d620e5c2f503950cee169841483b7125c0ed427785c6363a093c2f9024d09ae3e285f8848f069c36240cd819a127a10bc06b042d07c6137820b14f1064e24a86ee8183046408d81f0817709b415b40578e6601a43bb404f85ba1aba01cc2e508fa31bc1138974806b0b94181867f0d3a1e246888782802300d40b982d7007200443db847f034a1bec37e869d0c2a19c469687b301a61e8a008c011000e030401a8173009e171c405404f8072130c26985bd0cce0a1c23f82d7181e064c37d82f50d3a1f0433880d3100900d60038011079a02ec02780350072130c26985b51551013e0b98489079a0e0c02784cf04da130c26985b50022001c05d836b089e0cec21480570b5617a42e082be80af12241ff83ef00ae35c427b8c9080af0bd406987c0809f0f341c18173009e091c02b8119023a1394135811704ee1ddc38e82230f7d09de16b82f504ee0d840c944e589ca0a4c13d871489cb046408e826a899f130c003801109a6045c05d8dd880af0f3402b8172848f0f340b98057009e091c0b9426b8b9a) (ReplayFast.packedGroup 6 0x35b4603849507a60f541cb84ff0a8e1b5c30381150ed20f443e343e983b236021f2cdcf0e790f5e17388a7092a004435d86550d2e169c46a83d71132080c2a9830f027636ac15188bd033a0cbc44343d785c6061446c43d1807e308404886130cd50f3e1f18218878f1bb41d8c67f0d3a00421d5c82b08b62b7a1c3cc271169026613d8c3280b7016c167405d8dc2331424680c30f42349c02e809908e90e160258d6280531234661810900520dda1bcc2ef091a37c21bbc059019d0916176812d04260912190cc190df508fe245840084330a4c10c41c585d618046708d8117ca071468a81d9047e0f3a0c2ccd3185e061218fc2e704260a5c5b040ed8a2e30d2058c0b101da11fc079849506421af4008431d8a52165a081c2f709e903b6076880d016203b42e380010f7102c60768103101a02c42178811088e032c395431b8c022c5218cc2d31a590aee03980770029040e05882bb0896040a15dc0b1019610d42208806842b09bc272410388821c92058c215016203b4081881108fa0aec3ef8807070e16ac1d886a50f6a1bdc0498ce107d10b0624a874085770f1c40340cd85020bd4066410385820c6415d81030c021f6a081c31b02050aee1c386a50dee334c15d849507090c6616083c7063209ec06987c28633125420242c181da0b043f382d90632118c00087b90b5a0a1c18e8d2d0dda0c7c3e643338b9a1fa218ec31b063a19dc33d86970c1e178c2e08406863f17343f4879e86330b0407687e700021ee43c88c270b821bf42fe86150ace0f92160c0ed06360c743008d491b02155c40683870d421a5c1e883df1002318c616421581da1d5424a818301621d3c076875501961c0c24a82150e760c6c18e86bb0d8e1a5c30a83d70d862f5c39a424f85b234b210ac0b10e9e0c6c30081038bf210842138bc0816302c408180ed0eaa124c18f831b093e0b0435d4103816203b423e875481630ccc08180b1042a093c249842d06320c741bb87d707ce126c56986bd0ef61a341788d3d07550dde249831f0636060c1bb86bb0d7a1aa43798c050baa0692127c21501da093c4064215816210b40768319063a34dc032821510020de41ef83aa86f303b41bc880c842b02c469b842d042a124c0328319063e0c6c18e87fb07ce0eac34582c18d52103a058c0b301da1064058842d06320c7c18d831d092630fc4fd89f7058227e220cc419101910b6076847d090a200220cc43b0f710de634786a5070d0b061bc833882070ccc0818493091e106464d8a3d0f5e0b7c160842d0fb50b0623e831f063a30fc160862a8833040c249848f17c6326c51e841908761ea4216c42d1855106623e831f063a060c1d88c3f0d8e1dd416086150831040e24b80ed1936040c3dc443b89020ec2081c0ed063e0c6c20786ab02062032216c07302e5101e2fe83d78aae0f5a202c47d06ef0b6420243338666124c205831f063a11f41bb8c3e844311f41108c26880b0c7c18e80cd058230fa199c33301da20321f2c6ed0f3d0f6e2b381f286ef03b418c831b13f627e44fb837908b10cce1998376879f318c69b43778bf20c6c1a28b16866718041278215892608543a8424f81da0f1c3f34215880a1af2076c21507ca0ccc12783db0e9e0ddc076845c86ef093c1e783e50a5e1d3a127c24f07ca0ccc1ed87f3088a0f6c203824f09060c6418f853706ed101e10a824f07ca029405587291a7e1ed21bbc2150186155c1bb869906360c741e843db849e10bc127831b06ee0c742ce43cf8c0608521bbc21507b20ddc23b8d2686ef085430183e506660ddc3f983d9096e10a410a87a11a4e1704246873f01e6125c21d437787b20854693848d09160ddc1ec84b7085208541e784970f42170421d43cf87ca0f6c3ff437781e60f6c3a24215842a101c38c824f06660c6c1e780f30e76350c1bb87a90b6616e450143cf849e120410a83e50fbe0ccc3e8842d092e0f3a203c21507ca1f7c226873b01e6093c24180a506320ccc3e8842d063e101c350831d0a991136226824f07ca08543ef83330fa210b418c831f0636120420386a10d52125c207444d891a093c10a809f014e362c3d4424f842a093c3ed443b863e0c6c269424f849e34fc3d785b90b5a0f9440383330fde10e418d837701922efc3e180eb04ea2e32127c3330fde0f941278724880b1a8c1c344018c0a0fbc25a438786320c7c1c343e587ca108415f43e5842a0ccc1f287d10636032c1bb8719089a2c321f2c3e50c0614ba1f2c31906660f941cf84010c062cb458481e906722ccc0138375144910061f283330e7e1c74670877c87cb180c1998319165a2c2425984b7076e0cdc28d87fb09e62aac2008b38879f0c7c18d8404842b085419985ff06360f841bb85fb15b615f45854377992a2cea10ac333042a34843f5424f900e0f8424b831b063a10ec1bb86870d2e0f3a10ac24f0bfe0854199852f019614e410a852f0a0e1352127c5ff042a0ccc15f852f0bf6093c28a8539063611c41f28749085a2edc2be8b768a73160c39f45158fe611c43a7450788e2113438144d5842a0e7c199831906362ed45e08ca9066d0ec618c831f19ba16cc62842158bfe085419983b089a70c8465c447187ca135220bcdc509ed0dde18c831b00820dda209c2f70b5a0a1c24287b0842b10a42288215078e1c9210ac4290666))))) (q (q (q (ReplayFast.packedGroup 6 0x6e20afc1ff02bd0dee415864f10f50c0e2e0810a848f091c368412d8d2a074a07ec63103a5033603a8014815f20ac22d8b7e81330a64096821318aa1c6c2fb81a9015e0052048c20b04ea0dfa01ac2dd01f900a620081d4803b0074014823f0069017622a83fa8053007401a860500ba03dc0148cef1a6a020c04882410b722a7202ec01d1a96007401a823f003a00d402e88a711aa34e42878898806b00746a5801d00520c0c01a80c91a42033424484f512ea16ac4f44035860600740148035114e0bdc06488bd0132236201ac5ff005214bc6318034860700746908303118e0c3c4eb4303805200742ff848d1a86323c1f585b915ce09062d685ab135d0076120801d081e00a418188dd000219d44d94303800226cc16c80c903aa272c2008a3d05ea09bc4ad89ed05fa342c6db4241881e007401481d5019209041c383d705ea0dec1814387947a0f5c17a89411b3e2712120c1d5080209021bdcd5712810c0e06488bc84831fa416c81a703ee06041bd82ed070e11cc1d882b70606105c17a824107b619d414888f6870f0ec415b8417070e0f9c1324417850e22d2120c8bd1baa19d41208996881f103c00e8029000226cc4c782f705b203244e5826f05fa19e43798cdd13dd103e00e802901920f5c066c2f7019910061788b9487af0b641d88302870f19d44d54079947a075200ec01d03c601e20a1c1fd02850c5e2dc8ae6845b11f42508c2f1a190076014801d00f105ae1748cfe803b05ac000898f136616b400e82a9053e24644e581470c0235bc2fc86b70b362b4200ec601003905ae670816b0c0235bc2fc85fb15d616840ec84e682d708b4670816b1aae249a0b5c22d19c2180406486b71a6a0c5c57e8ad5040a05ac200422d99c211f4116829f054a0aa413681c51132221c45a8387117a0b8c09085ad0dee082c699422d8c0207140648d3515fa22f413a88b4803b00044d982df19de2f9418b895b11ba08140cf8d9700d2007448c416b828e05ac274894080f3277c03c83d7045a252a1ebc9df17c6231c1f183d6880324542e388f687af276c62e840080f300a41eb807887fb0b8c0c243d7838a0f5c00089ed11ba13344d943d799c2020c0488a6f07ae0f8c53a43d78b2229fa048c09100da01ac44c409192aa01a446a407993ae277c1f3807904ca231a03cc3e708fa317425186bd0d821bcc3118c27133e337c032823c805300a4046807901223484439426580d60992048c0911a962132048cd9f107e040c0488822805300a46a5808c80530234690802886f3151c36c837887a301045b841c3823617e2014c079011a00a40e183d70c6a18c4348867907a21bb44c343d1820636dc49341c3811a070c03c40b1816215c2050c0b101410de6058866e84ef02c425c42478162181a0e1c0290386261c4aa8293028a155c2ff85fa838712146cf8899124e0bdc00d8379126900a601481c30c7e27a20e1c1d30c6219e46be40298052091c0e1809111a9091e04888a68387121437686770cf2195437985ff057e17ec2ab856301220e1c17681c307c900a617b82f5114e25cc178802880f302346a5807910d2023411f884d10e6143c69c883e80f3091c03c82771a42023213bc08d04ee0f443028cef0106255403484e914de00fc102891087a301ac3028cef0106181467780c31ad20f7c53a4277811a08fc04688d50c0a33bc0d6889880f3091c03c808c822b067c13b4079822a231a031c55305da069c0fb820907fa373c03c8062822b0454187c06b07be09965ed832c848f02346a5808d1a5225f46948091129634e408acd2113ad02461788029082d0236048811513be21ec00089b3050a02344f74091822a024443480110d7a1bcc6bb887681230f3c04841b183ee091a0c0c1a703ee1fa42b3837b059e308c2d082650b9d033617a89728123033408a8091045a252c00886bd0de611f40d880f583ee069c17882091b9e0604031c0d900c603d2048c3e308fa004435e86c10de6188c116894b012200ec020803f13a224142968201033606c6613899e8337066c0d88dca857b318c2b5423180f613e2116c0110d7a1bcc23e8cad0b56276a0a2c2f7033e36346c340d580c62ffc06a40cd822a03344348823078e21346ab8011107e1af40fb86f30462303c1768856819b11f408a8145045a0b9415e87e90ace07dc6118c9304d2035403182af061e1ac44cb84950896033215ec2bd0112017c6e2850b00221af436386310c2a32c43768966861f071c4cf42bd8112017c6e280110d7a18c4658850b133d08b646383b117ae1bb445e88a717fe1fa42e083d0828b05146ab83cf129505161e788c6822b045443d8d81038a078c2ab88dd131e1224172800113663364051862f0c661954330814512b60ba4101830f04da16b411682c3057a0782203c20b1841051624480011366336431a86510c5e19541728069033e13a40ef81bb0076010401f8145023e279c48c852d040a0652202c5b9165504560f1811487af365c0ae8954822b04541eb4401864233421ebc1c510461254172818510ed04560e286010bf2170408a83d10c7e071c4d743d1916a112c14684c2822b18042fc85c11b02158c2ab82e707ae0f941f481b504060c3c09d826d0546173c2cc81150c7e262a08ac3e30162112c69585a909461aec35e86bf0d2e18c4379860f02ba) (ReplayFast.packedGroup 6 0x604238815d009a11ec238843707ce124c24e86bf06961aec34b83a10b4e155c2fd83ad040226e414080da809b01d423d843707ce124c24e86bf0c1e1b0431186bb0d2e073412485a70aae15642ad804d0bfa170411085e3180e1e942d285a9048d057606a847102ba02641d6c47b086e0f9c249849d0d82188c12483a11205057623883e704420e844ce40d582ba0e7406a8088873b06a42858dc482bb11ec238843707ce124c24e86bd0de618c40ae8482859b11ec238843707ce124c24e86bb0d2e0af46c0425d80c60072124c03f1b75066e01f862881b70bb40c080dd01b600ec04f819b065615fc2b98d9b083e17f210dc6f30c62097209ac2ed18aa06a409a80ce839b08844af41938a220f920abc2cd0596092208bc3a1129103661f3844d073a247a038c0710436154408b80d902ad01c60fb81a705e2133c03881cd059d018e0c98311075a21941e2883b05aa018c199885d076234b21d6c3cf07590f4e01f8408875b0c440c98063078a0ccc4db8281128e0b8c3f485c103ce275213ec2e319a62752116c03f04fa03720c9c3e7078a08b403180d303c612540c9422d87ce018c10c822c849f0bd4377422d882e1fa42e0833303c60f1449c844b0502128c35f860f0759064e23d84a103261b1c30a822d049e20da0cacc7103290e5e30882890b7d0c460f1806283bb16b45fd419985f2051c0ee406388fa0f141888063033220ec6ab81c5103d066603181c5089606621bcc49507f906660318311078a12541f183070d761af436086bf0d2e1bcc311860f06f2355c65687e107a2232c2d6803b007e3604003831b0d6e14a44588885040a0a8c0cc4379892a1e0444a86011b02001c18d8cf71ada17e42ab84d7127a16942e083d507a60a0460384ff072e0de2220c96319b2228a1cec47b07390f7622584411079091e12385228623018c24a83dd1b021aec2ab831088f32c642c88b2c86231a5c18841b3851a06ca224c06b00da222a218c44b08921104436409985da02621eec47b0991001e300800686230f74188442b88561f3a007c431001d11c61e2801c80ab0b5402a419185020642235c47f093910ee16c847d0071018e1f18062873b08b4686854508d62f9a0c9c865045a20e2031c39d0876018c23e849509421af4379898480c70e7421d806304320bdc41d847d05aa064a1cec06308760e74245847b092a132435d86c70d2e185423c822d08e1122e20b8832873b10ec23d8495073a1322238cbd7123910ee23e84950876128435e86f300c611c221dc47d092a306c24e86bb0d2e11e421d44839a7622b223cc6c30aae0c42239cd571291110e16a8c46816f0bbc05b810488770f8c1e2843b08fa110c18384950d761af436086bf0d2e1bcc311860f011e11cc03685a71072155c14085fd0b820eb61d6894888e711f4238c947195a11662d589d4889b247c0368978888724e44db8d3912d510ee23e82d90876125418386ef0d7a0bd4346891d1b6e25ba21dc2d905ee064a20bc49504590fae16f8c80878b338403141ff96f607fa003c55f000d0c86198838a8623125467140578a56015a104c2e91b560c420d5cc27135104de61285f0821711fc0fa84431a01019e6a286bc80c7042c20b80630aa6019c17681ab0876001a033c10b00ce04dc10487e906420f1209bc3eb026e042a091c1230d363622222c4210bf104de2a982ed0016316c12d8c6302e204dc0e88321046d06ae0d58472887704dc62d442d85da3672190c5f30641105e0858067078a0fae085806705da10b4005825b18b202240b88ae903a2018420b8236879b170411b43c5834e07dc2168af2873b37cc3634321879a076a085c3e30196034c08542c799a21104190410b821601d4157814115ad0af62ab85a6802334ec6178010853711fc23c88c4828316441f5410b81a6042a013c141004e0a6a11bc5fd0af617e2085c075055e2bc2063c061073901d603a80c681eb17f422285f8818f0b1c21d40678196019c60d847d01a60c1c363861502160ada03ac2c7046d019e033807501ea031a11bc293050e214207ac0cb05260a1c07a8854818f034c03380750b72032c15782370bfa17e42bc857307c6031c5cc42378b8211f41f184a30d7a1afc36386f30c1e18542f18c2705b216ac696899480eb01d406980670196042e149827b10be03d616c80c1892a061203ac0d300ce01d421680f505e2042c2fe857b18c607440e781a9026a0302085c06701ea01d421680cb0be6318c2e485c50b820bc408581db0e5a06ac11b4075885a032c2fd85f9162a157c2e081db00ea042e2b582b3078a168c08540678196019c15e82c701a610ea222c57b03a110ee42d828d13210af603382bd0b72032c21d83e309461afc30785e30b8217f42bc8b9701a60aba21dcb15055e2e7a15ec5ad0b562672033c0cb00ce034c07a842d0876216c13f82bd105910ee07a8281052a0af447d406797c60f8c25186bf0c1e1aec34b80cb0876219443384950b56169c03385e288770f8c07a84a30d7e0d2c63182f11a3a036a216c54b0aa2076c00384198ade17f220bc1db0abe14f2207c28111f50f1609b854115d108c6100823080630f0401883c488131f6425143d78b5610220c7cd4f04be063c5d0407580e201d406040cd80e203321c3c0d102a10dfe13f8c2083ff05c416741b984e6)) (q (ReplayFast.packedGroup 6 0x56456a803b18c6030453f814700d224aa057c127007601ec1e2811710a6180410180ae822f049c2388117029e0ba41e2860119fe080c2fc85c1025d053e23e80dc825f09b40138553086e126435f860f0bca14742cb83ed08be10dc5bf4117824e00ec03d811708e210dc0138493115a1eec35f834b033623bc2a9820100f62cd400583e3025e0b44085899c822f09045f18116824f00ec1158219045601ec01d82471b0218042ab85f90b8206646c085570636049c225814e824f18fc0934247925a355c4564241838a214a115c03b00f6071464081c5092a086e0c2899c8333066410cc8351aae20620ccc499011a10dc23e80dd03321aea0a7c88d043222aa093c8b31aae24ca060c87f1aae237a049c0ed0a2617f201dc0c119c201ec04980c101921adc5b780cb003a317414d821b18ba124c24f86bb0d7a1bcc1f1814f007609042e1812704560804625424199a226e2115c2c71205086e14d8493118a22e41f985ab07c6170c1d0849b11861aec35e8553024e1a8c4408d0f054e027c21640c1812627d403d809316de086c17280c108e5060e0c1865a843722441bc88c48127086c04940af893202ba10dc60101122cd41648dc506220b9c6e7825b0bf617e418983150a220d142108c970abe05041dc818d08620f8c58c421985f208620d2c3ed063906661f18410812701ec0448093078a0e72049c09307c6007421a849908b611e41d54093892a018c069809318360a6c24f86bd0c621bcc0cc81a5112218fc4a441a5833e356417188b9034a231210cc19f092a0f8c639865d0cb6119c19141a585f20a040c281e719a611b42e086f10dfa19cc2fe865504aa36520ccc86709a220e2093c6630caa09fc1b08127065d060e34e869317d2126a0a7c3e30fb23662067c27b04350266455819910fd01fe2258c6680f70f1c03d83cf1086032c064807e80f70f1c10c8471092610d40a78b6f05b206140c186bd0d8e1bcc30a80cf0bb234b429f8099004e01ec2b588ea829f0864238843509260b640c281830d7a1b1c30a85d91a5a229437981a50b46033c29f863108fa053c2528b5511ce027c0328cf8843308ac5b782d907c6125410c8185109508ae16c822b092a08be0c288a48457355c1f182c71249026641380991089086e2e18238836f10d400e4175804231b203fc01d12ba0f8c03f4111813e04420b7c20b05b619e40b7865f0c4105be33b86790cda1bcc0db416782ce28bc5a6816f168105a61868309013717e42fd81d90135059e0b3816902ea28da0b3cb6502ce299a109ca5d145a0d7452940b581ae02d2106c20b0c1219941bf41f9878601f42fc41df8b6202ac1c08c29045d02d621e837a8163048447e40ad8bf217ec6d681928143028413b80b1041a08aa00ac0ad016a005209fc3f3085e04fa0d5c60501861e846b48421096d05f61f983d681fb0e5437884971a9901360268ce1009a06ac6a580fd1076212469480831a52207c1708069033e030c2ab84891b2e18bc31a87570caa19440ef81bb14de059c102882e825b181453f40fd9a5218140be404d8356352c026884910ca1bb433c86f31aee21c2026c1ab009a0f7c1088265103501360d5804d025a07e441382110bb2205c07e867883f3084424282f70996040c410412d840207e2026c1ab1a9606ac2ff804d10ca20ec42482f7033e17ec10885571a26207a026c04d108e367c419404d809a34e441c404d842234e4026812d102908462ff85f909ba14bc1f8842108b906ae0d58ce10422000442c421190ea21040e6c5ad042208ea0d5c86b10ea000442c81ab090a16b46138d9f042a1bec42088610c6e01c40278824835721ac43a800110b20a1c169884f05ee0bf433c81918de6245a0bec04d02b5036e64286db0fb902de1578b72809b01b40358814804f1264031808d009a009c05b80db08fa037435f86c70c2a2f5c30784590321036e1f18219136d02de031811705ce18040f18d810ac617e459a83e480bf170c2614027804e11f403180da804f009c05b847d00c6017c00e80dd0d7a1bcc21b804d07c609f44a3809907a62402067c47d0bdd02de02f804d00c6007405b849308fa035205bc2211335017e01382eb022e084c14b82c900be033c0be80b6822f018c24c845b009a112c23e85b91656090406e86bd0de616ac0d54039807222c405388d28073028c05289a8804f01340318117003a00e4461847d01ba1afc307834b086e124c149843b05ee009c4514039807211f40318117003a037435e849301aa053c318804d1b2e251a0a7c213026a0bb410d403988fa018c0268117003a037435e863119b2266c16c86bf0c1e0d2c21b8493052600e417b80270881035622580d4822f11f40268063029e10dc06e86bd022e084c14b82e7039a180435c888507c60f4a0e6c2e719d5045e23e8063009a053c06e86bd0c62045c66c863102ba365c498415d8c0217e4131816a829f11f446a844b038e125424f831f1355045e11088b080e307dc17881a700e1037624987d2804f1fa42e080ed0bc6301c28e84db010e09a413180cf01ba2b1c013814e809b11ec031804d01b70074249843701ab127c36386151af9013602680d500c6007422583e709461af43798d0d022d035612e8d810aae11ec21b83e70926127435d86970b4d01d61ce8088809b0b3403180d505e2) (q (ReplayFast.packedGroup 6 0x1ec202ac5ad002203540648565003e02c400887e90b8203c402a833b138d03c600882df1286255c341848519e61992072c46902dd01562a2806d00aa343206ac011003e00a44a681cd00f22762066c2df090a15142f082c3026d02c6014801f80b2007a046c42f189e023200fc1c516de004400f80c9133215944d085c3047226c2018c0110001007e02c8011003e032410f80b11252263400885b3090200c44c485e104760b1407e40b1818a0bc420080f102e2033407a401f8162004417d821f0192159416f8c470cf21bcc018801e8163004410f80c9038a26ec2b282f90416170c12c86630dca004468489dc80b312c427b80e500b21b2a022c34d008900ee2dc84c0802b004400a4027885e023200fc011184e337424289ea802b02c44a140118022007c00a82ed078a060401d401f803e004401d810b003a0ccc013849505b211f406a810d10a1042e23e802709260b640c280d50022215400fc027002200ec2b3801f078a0604168801f08e2124c01d847d0ce2061436386151a5a26542ec81f311e9009e0858011022212540138c810435009e08580110076214c0138495036222b4091899c82230044085803b003e11c41e2818109260b4410d410d87c6093a07ac04701e9042e3008d49002200ea083c4c7128d04160cf8508820331ec017810c81e30bc420080c503fd037e319834b01bd00d65ed803481df07dc61140e184e2101a068cc7b005e041a059c003067102be1698d02811b12040be408785f2023203fc54f034901ee218859e80cf00ec4b4402781ae009a02fc28b024232ba023c4190bf100ae1ca81dc803f019c02380cb003a00c402f80c9005606dc00f406780be011c018801500cd007e00f82c1127d017e065805f019600743f485c118021ab435f842a80630314065848f00f20e6c15d809308ea1b3c69780e501c217e42fe85790ae60e3c0184067926606b44d4406381960072023c0cb008e005400e8063015e08844994063844222ca023c0cb008e0074033842a808f011c02fc0630075011e023801500be018e00e8363085500962d8802480bf078c4564047803a124c02382d70309011e00e842b0d7a1bcc66e801d0926005444682d5030900ae4e18435003d009613a8658803f09d402f4015843e005401d40178fd235242b38daf0b2a14a40684015802e032c00f8017010e00540238172802b007c00b8087002a1fa4073802b1baa0094618824a8057032400b401f820a005c00f80c900c60bbc66f80cb01661fa40ea830501e237540768b3f00560a9c61881e518ca093451d83e5023a050418580ef087e01fa031c0170196352400b8087002a018c15387e9003e03246ea8c3100f61ba42c583b90a1a040451d407b820a1fa400b801f01923754618806301da007423e8087002a0a9c130826d0216319451d8141071e01ec21983e3145901ee03d84351455042e08287e9002e007c00e849300c603b4153826d194a036c1c683e308fa12843638615056e273c16388c080f723fc470876f1105018e00b801f010e01ea00fc01701921fa400b80eb00c6032c0ea81310b36173c195801e80c704143f48017010e0054075810b04961c6c26f80630fd203ac21484530b9210746418c3102da13cc088807e82171fa400b8087002a03ac085811706560ee420f81571475045e08580170126329424c87e9010e00540758dd508ae30c41c581570223050451d410b8196005a03fc3e30946063c35e86f300fd041600b82e7054a0f2a080cca518c9038e0c6841d072103462f985c501a1036e64280db0db60d9434040dd988230d206cc35b17790346306853a81830df41254017802e102c24c845b105603041f184788183126400b840b075501fe47f8d771211018e0f78c3d0da9007e0aa8bea802f087c01d801d078a018c060801707ba355c03f4017843e00ec0318387010e005c002839f03ae087c2b387e90b921714210842701022c9c5948b0d035e034428181db0aba0cd409c86df16062af4342863d003e04a41a6810102c6014a068c4e109c62c0c1218abc818303440e0815081330b9c10e407585ce01d2046c19f1a4501ee00a80f080eb0a8c298403b807601ec03a808d12be338403d803b00ea023406589671236026444e80af88fe356431886bd0ce1026603d803b00ea02340e2895e811b27d45b7889f011a25e41f3809908e2124c21a846b0ac21af204cc0d912f102364fa8c9b113e0b946ab891f08e2124c04c4075807601d40e2808d1086227424a83e305ca042c4b2408d838a023440b849507c61244425408d8932071401382e71b02158c30085f9015e02341f283e90aa605ac0af8297083e11f406e86bf069610dc249849908b62f245e685e7045e34944b8822d11d502be0e283c5015e18fc6ab8924815f222c1bc88a480eb00ec03d895f08fa0f8c24a8847004e0c1c35e86a3015e0074060889f00ea355448f40c1889611f44bd818502fa04445fe40af878a2ff404cc18512f500ee04c8ce10076026405780c108e201ec45683e3092612444ce40c1878a01ec5f1840105e2007406280c918c605c40ff8105059e17e42fe80e31ad632fc25f833d19fe15e42b784350b76266a04cc0af007601ec11582470c02346401d80af045601ec12380c9019600742498d810aae1804060888d013210d41f181828183) (ReplayFast.packedGroup 6 0x82c07d81210122040c22884af134a27842a2813682071e846a581591baa1ba45c140fb853e045415480d1001e0244484405f8c02034400781030062094c0348d970c6a18cc32886610572017c68c814281a3049c694812700620ae40688205062d034600080fb0286070401f80530062094c2478be301a228340908122825f348411041278026088469080fb80b2004c110812f01f6040e670812281f700c42a2806d090a0ae41fb823a813f099c56b401380263484009809f00b2003a04fc149022a091404f81d30c6a18c431c86910cf21bf40818c0f0bb2258447481271b6e248204fc149022a004c2ff85fb0aae09144c082f70cea12246e4897501f6268c4a785a3013e04d20a4c27b05ea0b5c17e86790c62074c0a489e0848b352c009412785320912053cd210099004e01881270002029c12482530902004a093c24f05ea0bdc08a81e5024d093e00781ed04a508461278bd104222f52127c24f0ba2176c5e7424f97a6174c5e342118bae2f32053c1290492029c0e0405980b2084210bc29711a601a44a9420984120a3c14481f2841306041428198802300440e682190156090a008c011053605b20b9c27911250096041827914fd003e10b8209118205cc00788af05ce009406b86030186335404c8dc5190d009610488c102e6003c4578d3f1039003e10b88cf004a207400788cc804b0b7c10b88cf019204544668cd31996009210bc173041223043d084210446232c67082970355082610b82091141085e6a5817284130bdc0a488cc822b0b0c4da824f022a34a445d411585ca0b0c4da824f058a26f435786350c72194437e8605022a25b40fe8c0f1a1a085c4c9893b0a7e069c1044115858626d412781150a1e24ea162c2c3136a08fc12742c3849e352c5f88149137d097e6c4862f0caa198c1b0400d8c0a003211ac25d028e04c2114c22903e60b5c0b6422985a60b740be417b8436018c10e41798376189c32640a18106084c538403d85ba082c13f8621045205ec0bc85af0a3e00f40504213852e0b040d8420f838a033a0f3c1c502d907960f181e501ae00c406980b483cb00c411a803103ca032410c41e58ace09f40f383db03ca03ba0f3c1e7056e19e431886f31b2e33740af41e78cea033a027c031009e07ca0dec03104bd03660f3820f01b2084c52a40cd843a343410d406384fa000403181f3037a05b2031c5ad000209f403181bd02ae048406641bd890e1dba031c00102fa121c03182c30ca5018e0da806303790b0e31b8d50858301b4034817084f306d414b80691195041e14b810700d2230a02bc52700ad08e613c828504b106e60f9823903720932151c04305450ae62d68128854f118403d8b9c854701040cd429b814a07fa14bc06b00da033a12fc1f302fa09340488238846b07cc0be85c7047103ee16b80fb064908960ab806b029d07960f286c90bf9084e107835914c1083e0f380d906de0d5c52b40d986e60dc406c41e7842628b41ba835f17710786149840e831f0d6c107417f82fe063c12f836c83b32e145c983a5151d05fe0c7817f06ce0d3c52b417f949e0d6c5d24135826a319428540fd85de330c11280fc81bf028c06f810e819f05fc067860301861e8428881d9112e07842d5888d1a7e02641738b57102a223c63b8d15059e0f94189887d088e222c11a8421028e2d8a0f0c17f019e225c3d085c105be078414b80cb03ce205214bc89903c205fc06787a10b82225c2408d091996309a0f0c28d04ea2054064888e819f22440bf8d4b11160bdc2ff85fb0aae0afc2e080cf102a0a4c15b86770caa078415c81e7112d033e06588990192033a143c35b06ce2e3c2758b868503115419341df83fa077a117c1c502ad04de244813683bf0714018820304ca04c4102818d00ce077c1174097889201a4451405b812e32cc02d40b588b602d413b840484fb09f4143828104590a1e0648271806209c2140c2870062086213ec293051a00c40f94011802217aa026c0110099094e008825284ef00445a9427180221592134c01110810996008892884c30044427425d802222fa12cc0111331095600889c6849f00444e0424d802226ea124c01113c9091e00889ea8487004443c42418022272211cc01113b908be008898c845b0044435422b80222762110c01113a508760088936843700444d64219802221620ffc011136107ce00889a083df004443d41dd802221820e6c01110490706008886e836f00444a141b18022255a0d6c011129906960088958833700444184199802223e20c6c01111d9061600888e48307004447e41818022241a0bfc011113505f600888c882e7004446841718022235a0b6c011116d057e00888da82af0044444414f8022244a0a1c011121904e6008898882630044454412f8022278a094c011134d049e0088982824700444a840f985c203e208ec45d096d045e2e485328223113c1fd410d821a21f40368884821b01a403588e28217352412d40fd891a362a07ac5ff0135033e44b80cf111d03c62548a6281cb00445a9831681ab00440bf894c816300444a689d91a7225fa031c011129a2d7c4d04029802228d2000c063002200a46a18000801b11540064029803e352c014405585ea02c2014c055003e00440148079126e06b44d64055803e050c00f807900a902c616f82ff01ca)))) (q (q (ReplayFast.packedGroup 6 0x5c07d8156802f009c00f8121003e080c1348205043e005c22381a4804f007c16f821f03be00341018205004e1b8c55d802f141a06fc05c8011153d00be045804102ae00bc0c24041807e09a40e6802f944e2db46cb4027803e087c0068203040a0fb40298027141a00bc0088a0a804f010c020819a803f00c400f80270431007e0ef800d040607f41028051091e0bac64d801f020230b460a8199003a180418d81590bf60c4c02d82770aee039c0b34051840600c40b6821d00d200340ef814103fa08140cc8601046e17ec6f080c90d6e318c288855f03f209640a382771501009e01081e6801b071400682030c020a5c0ad400d838a00340268203040a020c028888511c604340a7860501c6365c1f881eb0c66243c48886a5014a009a028c205001a07f410180f7009a014461d8083007e281c04480990282286204cc60507b203bc0f58dc5042e16ac04c85b9144501460d8821302e20b8401080a30242041407c400d838a03dc101800d036200c410d82db040a053c090819f0426289c3268655065e032412a400d81ee080c1028605020601440868205110a080c041800d0c0a07f406580c51886243c12d801d1a6a357c02e88f3015629a2028c00d03fa081402180cb1886096c00e805100ba285a081c48d003e040a07bc1fd03be03dc69488a28207339400e40f781ee080c0fe8079010604b40ef40e381ae014c0208a06811b0234669407d8a2201f206cc5191aed03460c985fa801f003c5878b2501a22c12007c0d901c6003c57f40d9961a036458140fb84660612078c34d0a45003e1b4800e8087010c00740ef87c2003a076c367001d03ae21c800e81c70d7400740df86b6003a06dc355001d03661a9800e81a30d4400740ad869e003a054c373001d013e0e9804e813b035c1cb401f83ae007a04dc0ad0135025e11c80d081031204244815e808301040074079812e0a5c491406f809a000462c4067874e0d0a02ec33f001d00b621e81b280430084016815d00b900b6010802d0062019a02ec02d004200c402e806784b20be40f1806680bb00c410e806900ba066401f852080bb0174054802080bb1804010402d806200b4033802100ba01bc10e8d810aae3722037c20300410176018805d061e086a02ec021006200b40338d810aae372410e8031005a019c0108d810abe155c30080d705d205ac2a9805d001e01bc03281d1033a346c30f83d080df040c196405d8aa60fb42fc85970a5a14a408d82b0805b078c010c03103e603dc114829302ca07fa00bc0cf030a087406f82688027005c01083b5077a13f40168021002e0eec2a98013001e0fb403c81750a1900b6010801707760ed41de854f0a92004c00783ed005a062c3f4402d805a115427e402d8a4a00b402b80e908b5008600b83b5077a004c00780210a4a0d0406d402187ea020200bc021005a008402e8013001e0d041f687e91b5e06bc2e2801708461bfc1dc83b301c501760658021005b03b43f4402181b200b4010805d1a96004c00783ed02a21bfc04e83b308b6143202ec1d500430364009800f07da0cc4010850d00ae14a420a80eb00ba01bc2dc827703c609f457d406f80de30c409240d98026003c1f680d901b60e1c19883890842049206dc013001e03641f68321070d03660108386805b004c00783ed1b5d004e6a580fb03c600c415780cb01f6078c01882af01d6039c03c82ad0fd2159c6a48013069a310c00e8dd5031231ac06c858b030e03bc6308c6d005a09dc21c80f081b303ac07380d901b60ebc1db818b19da05540ca40fb81f6352c0f1827082072f64518407b80f611842dc80bd04ee004455740fb95ae004e07d834d068e045c00940fb83f607f407d82b301c20d34029810307de16441518a46802707ec0fe80fb056603841a68053188605041dc80128207004c2c68a47050e2e6a07dcd4b01f5004e009870481f701e40fd81fd03ee032c138834d188637840a083b901b2004c382805102ea1412009c18f00262e2206cc0e701d60362070c0e1052a0a4413f885a81c307840bb40d183ba09bc10c40c3809a086c21e85ad06061fa202fc1d915160e8c5464057871605fc007403b8b5a10f42f185c10bfa155c6394025836e0614070821c80270dcc1ad8b8a801f004c012803b13a2034400782e5044217fc6a585f90bf62c544bb85c10b9217142ab855f022a0be402f89cd04460fbc0408451139e218c0fa825f0c5e23fc32a805718e6165c100894480bf0344187800e807700ec068800f004a004c17282210d5e18bc34b85ff0bf6125c15e403b8026009409789cc804b00ec11f803b004a0344007832d0a1e05ca012c05f0c5e009401d409189760842012c0d1047e00942878173035500963d085c10186180c012811d07b2155c00e843d0821017e01d8025047e013201dc031004a0704068800f038e04a2012c03b004a017c3008cef1a7e24ba01dc601043e00ea012c0fb0122081402f8601004a040c068800f00d203ec14581210c02017c0488025043e08140da80d115f20a7c3d08d211baa020c09e8a6a82070344007890b027e242207dc09103fa03ea012c1b501a21144257802481f7017c300823f1a6a268c4d2846f12c102460da805f0d9a0aa414f82a5012223c406581028123017c366829f022a0a94154826d01a2003c17081b50c02) (q (ReplayFast.packedGroup 6 0x123c0e284dd007a034c08882ab01c200da01fc001007e00c407e803f80b20714026820904ee0ad4135403d87860f042bf839b00ae161c06e403b87fe1bfc3654015802a251a01bca1315e203b45764025804a00dc05680df14a100de52c80ed174d009652f8025160100d65128b0901b62c5a019c1d900ce017a017c0d10bf100b65848b2303d21c9c59980a9144900ae3208091068d00860648007003600ac01080d30c6600741a5802c8057043c00380a30041006e015801b04f900ae00d802f04ba00c40b6817d03ca04c417b802a805f006c0be803102da09bc17a802b8efe057a00dc1e319c204c4018816d019e003400d825d05f2082c4f98a0f0cae199413a86010705006e670802b019e055c06481cd007e0034300813b00362d0c0b6402b8c0203240e6829d001a01d40b6828d16e500a604b803d045900462dc8011017a09dc556402581b62eea003c03104860094026821905be001c13e822d1aee1bf430a8c4704c20ccc18c81dc800f071400686011b0201ec03f8006804b013401281ef04fa08b4018849705b208642d680290056090c22d85b91aee0fcc240842f011a036450286f10c9600441948393077d00ae2d68497006e005c2e0805d01d61e442f18465081900a61168031043216b413e804d0aa615242a7804704d2046c02a81dc804b01346908ce104d20034300810b038a31b402481cc8037328451f4017802e0fc400cc031001a039200bc01907e200c41f68017000201341048763003616446a4401b82820fb400b83f100620004026801900360f64012814f008200fc0a5402580320fc401883ed002e0004026801b004a00fc0cc84130319009600c83f100620fb400b8001009a082401282b51471009600c8017000230ea00dc181006200040f9804d051200dc0a0809e802f0fb41f8801b04da00a415b83f107da0064017801702e219e4318832d004a084a00bc171029e00a41ec802b0582005a017c3f100620fb400d8029005e05b41cc8cd7017500be018826d0452095a014c03107b208ac0f9817d090e01ac01a401b87e20fb4014801b045601ac0be401b87e20fb401482c1002e0fc41f68019005200c4035816d005e09741cc82f5003500be112806b02da0a0c1098065028200dc08c8b6b039e0ea40198b66805300a41f8803100320fb401780430076053c0318184808706b4031822a80770fc401883ed003200a4017817b05060282017c3f1006200641f683d9005e00ec015817d02e205b4098823d1c0e02ba015c031008608ac01581f2808700c402186350cfa013c020c21b015e04e201dc3f1003200960fb8024805f00c41ec814f0332055c015c487006900a61f8803100320fb402682090052028456b81f70056318c538402b809a089401f8c3b142500a600c83f100620ad200cc3f1006200641f883ed008200ec058827d07b200ac2c88028805700641f883ed008200ec058827d00560fac10980830a5a058c1ec8a83151215e42c28a87150a00bc3128c468087188c047403b80320fb41f8802b0426020c296816303ae07ec5418a890af21614543802f150900ae020801907e20fb41ec803b000209f4018802b005207ec05b83d907e20fb400c8041007609f4018852d005600a40fd81d702c609440a982b7008619e40d881910439010e15b8b8116a2367c33c8501029a086c379864316421b442a180f08053010c0148d9f027100a622186790de600a406685ad088619e4379819f05ee17b423384631b421972021c1b1043a104c132402b87b206b411581f300da00aa01dc59100820fc413e803b00620004604403b8b22010400c852d07da0fc401d8385006209f406a8333056e007433c86f3019a245c061403b87e2010400c83ed00860a64150804d04fa15e436180d5003a0adc33b86790cf61954379860f019a245c0d8813905ee00ea021c04107e209f42e54041801a00641f883ed0c02071404182131511006667083f100620fc413e80190402027c01bc5f90af217f200cc20107da035c02580c90082096c35b806f0a5a058c5758ae114222b145378585003200dc2808ae3008a13640e44041840214b40b181d71a92159c2c28ae115ca00bc571403d812e093413981f2805f13ec26c855d0dba03c2013c1c30abe17ea012c1a703ca28ea00fc2590b8e090200bc015002e0954018827b05ea0b6410d85ad060207b410a867902e211dc32f82f119ce07c200bc01505b20bec13e80170272311c33c86f319a6091a00bc07102e219d4018821a802b005433c86f305b2334c4a94015856e0a4c13d804d019224f2006c00d1a42080c10281df003e087c00b8015004e00bc089819f0342068c064820f079a06dc01281470cca19a432f8649007900be00b80c9004e07f410281c502b200bc079823513e100be013801f05be077c101802f036e0f3417c820c805f0714013801f03be00bc12e82f90416283c32b8086805f005400f82df03be01a40dd864d0ca6189c31b869f0481009e00a8017003e0b7c0ef8203040a06140cf80c9045e060c079806902f100560ef82050406009c0c2819f002e007c16f80c9045e0054079848900d2189c31786f101fe089c6564027802e007c0ef820303fa0814065801d004e03242d6821f0516056400a81470b862d6c5f78a1a804f087c0b44017838a180400f8203040a) (ReplayFast.packedGroup 4 0xa42cb83c90b2500b600e802d04c600fa016c037004b00146e28040803b005c0274015810600cc00a8107028a01e2008c13301820142002c047000a032c6218010803702cc020401181960074075805d00522f02002c0310022310c014801b065200c401d802d0062001200dc0e90062009400d803101d200d2012c029004900160108011066e0ce425f84bd000a0fe400c8003198d0146099852b032d013e014801e800312ac000404b80b20002024c0f50001001e0038000808f0a04000404583d60002021c11d0001010627b8000807f0afc000403d8f42000201dcd21000100de22780008063115400040298bfe0002010c3ef0001007e25b8000803712b40004019894e0002009cd4b00010046228800080130034201400788aa029a000c00901a600c400080b5000d00260188001003200a400382af04ee16e400882a71402005c5cb80090062000400c81b9000d00260048277002609040ff82f517ae072c1ef816f023e091c11881a480270dac3a58258800300c400c80010036008413e81bd010209dc272801e80130024018803f17c60714004800104fa0ad456b820702821fa42b383451c090026000803f091e004c084812b198601cc0044013807e00dc03b82bb06ee004c0054037807e0fbc177803f0d9e025405f82cb0076))) (q (ReplayFast.packedGroup 3 0x36025800500460212005c00d0052000c01f85fb0abe007401b8dd500150036014801d006e0bb401781a90081002e01d8554801300a4001803d1b02005c022803b19de14d40048dd48007000c0148529000f009c2fd803f0abe076c01240038076005c0148597000e080400e8037001a00140268041000637140d4800b0a160272005c017003a00dc0168031000e012c0028085000a01340258013004a2cd45388af115462bdc28583a70071001e01f801302c2005c0148593003a00dc0258031005a165c006855f0aae0014103800b000e00ec012809b05e6009c008807d002a29fc1498106802b00545384031802e) (q (ReplayFast.packedGroup 2 0x2400b8021000e10941a48347098a031c000802a801300240038021002e006c00b800e801315d42c585fa800f001c0308040800f005c002801908361172001c0030096002c00480070aa20bcc02440078052001a005c0030052005c00e80370bf600fc049856d09da002c01384ef09e2015c00682630495) (ReplayFast.packedGroup 0 0x200140148003003e11140214001802e000462180088003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20706 : (runProg 6 (evenMask 217) (s20706,get4 s20706 0) p20706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h62 h64 h72 h79 h80 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s20706 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4603,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1240 120),Z6521,(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z2152,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R Z296 u72 72),Z5077,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u60 Z1423 60),Z6968,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u62 (R u45 Z2335 45) 62),Z3619⟩,⟨⟨Z714,Z5364,Z714,Z714⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7445 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2579 49),Z4050⟩,⟨⟨Z1021,Z5542,Z1021,Z1021⟩,⟨Z1852,(R (R Z7677 u24 24) u64 64),Z1852,Z1852⟩,(R u120 Z2878 120),Z4333⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4914 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1315,(R (R Z6789 u16 16) u80 80),Z1315,Z1315⟩,(R u75 Z2225 75),Z3393⟩,⟨⟨Z465,Z5105,Z465,Z465⟩,⟨Z1447,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1447,Z1447⟩,(R (R Z2459 u16 16) u64 64),Z3707⟩,⟨⟨Z894,Z5421,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7466 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z2648 60),Z4088⟩,⟨⟨(R u29 Z1056 29),Z5603,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1930,Z7733,Z1930,Z1930⟩,(R u113 Z2934 113),Z4404⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4961,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1346,Z6830,Z1346,Z1346⟩,(R u60 Z2254 60),Z3496⟩,⟨⟨(R Z510 u106 106),Z5138,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1475 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2509 113),Z3761⟩,⟨⟨Z933,Z5448,Z933,Z933⟩,⟨Z1799,Z7498,Z1799,Z1799⟩,(R u62 Z2743 62),Z4152⟩,⟨⟨(R Z1121 u24 24),Z5667,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1972,(R Z7781 u64 64),Z1972,Z1972⟩,Z2999,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4997,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1395,Z6863,Z1395,Z1395⟩,(R (R Z2294 u106 106) u124 124),Z3566⟩,⟨⟨(R u75 Z593 75),Z5317,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u29 Z1508 29),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨(R Z988 u67 67),Z5511,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1828,Z7612,Z1828,Z1828⟩,(R u120 Z2817 120),Z4270⟩,⟨⟨(R (R Z1172 u7 7) u24 24),(R Z5754 u106 106),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,(R u39 (R u8 Z2037 8) 39),(R u60 Z3072 60),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4652 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,(R (R Z6749 u16 16) u80 80),Z1254,Z1254⟩,Z2159,Z3325⟩,⟨⟨(R (R (R u71 (R Z349 u67 67) 71) u72 72) u103 103),Z5083,(R (R (R u71 (R Z349 u67 67) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u67 67) 71) u72 72) u103 103)⟩,⟨Z1427,(R (R Z6981 u24 24) u64 64),Z1427,Z1427⟩,(R u62 (R u45 Z2339 45) 62),Z3660⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5375 u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1643,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1643,Z1643⟩,(R u113 Z2602 113),Z4062⟩,⟨⟨Z1026,Z5554,Z1026,Z1026⟩,⟨Z1866,Z7697,Z1866,Z1866⟩,(R u120 Z2882 120),Z4346⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4939,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1328,Z6795,Z1328,Z1328⟩,Z2242,Z3433⟩,⟨⟨Z476,Z5110,Z476,Z476⟩,⟨Z1456,(R (R Z7199 u16 16) u80 80),Z1456,Z1456⟩,Z2473,Z3716⟩,⟨⟨Z907,Z5426,Z907,Z907⟩,⟨Z1712,(R (R Z7470 u16 16) u80 80),Z1712,Z1712⟩,(R u120 Z2666 120),Z4099⟩,⟨⟨(R u93 Z1076 93),(R Z5618 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z7741,Z1943,Z1943⟩,(R u62 (R u60 Z2957 60) 62),Z4427⟩⟩,⟨⟨⟨Z183,Z4970,Z183,Z183⟩,⟨Z1356,Z6839,Z1356,Z1356⟩,(R u60 Z2259 60),Z3512⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z5143,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u93 Z1485 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),Z3765⟩,⟨⟨Z953,(R Z5457 u106 106),Z953,Z953⟩,⟨(R Z1815 u67 67),Z7519,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u120 Z2763 120),(R Z4163 u106 106)⟩,⟨⟨Z1135,(R Z5688 u106 106),Z1135,Z1135⟩,⟨Z1976,(R Z7826 u64 64),Z1976,Z1976⟩,(R u127 Z3042 127),Z4491⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5006,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u75 Z1406 75),Z6908,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u45 Z2301 45),Z3577⟩,⟨⟨(R u75 Z600 75),Z5330,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u93 Z1528 93),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨Z993,Z5516,Z993,Z993⟩,⟨Z1832,(R Z7637 u24 24),Z1832,Z1832⟩,(R u127 Z2828 127),Z4289⟩,⟨⟨(R u71 Z1180 71),(R Z5796 u106 106),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u8 Z2048 8),(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2212 u11 11),Z3335⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24),Z5091,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24)⟩,⟨(R u60 Z1431 60),Z6994,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R (R Z2381 u106 106) u126 126),Z3675⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5384,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u95 95),(R (R Z7456 u16 16) u80 80),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u113 Z2612 113),Z4070⟩,⟨⟨Z1036,Z5587,Z1036,Z1036⟩,⟨Z1870,Z7706,Z1870,Z1870⟩,(R u120 Z2886 120),Z4352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4947,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1335,Z6807,Z1335,Z1335⟩,Z2246,Z3452⟩,⟨⟨Z496,Z5118,Z496,Z496⟩,⟨(R Z1463 u124 124),Z7276,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R (R Z2483 u80 80) u111 111),Z3724⟩,⟨⟨Z923,Z5434,Z923,Z923⟩,⟨Z1751,(R (R Z7476 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2682 49),Z4138⟩,⟨⟨(R u93 Z1088 93),(R Z5633 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1954,Z7751,Z1954,Z1954⟩,(R u60 Z2962 60),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z4979,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨Z1360,(R Z6847 u64 64),Z1360,Z1360⟩,Z2275,Z3531⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z5152,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1500,(R (R Z7420 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2518 113),Z3793⟩,⟨⟨Z960,Z5468,Z960,Z960⟩,⟨Z1820,(R (R Z7577 u24 24) u64 64),Z1820,Z1820⟩,(R u120 Z2773 120),Z4168⟩,⟨⟨Z1145,Z5711,Z1145,Z1145⟩,⟨(R u39 (R Z2000 u7 7) 39),(R Z7841 u64 64),(R u39 (R Z2000 u7 7) 39),(R u39 (R Z2000 u7 7) 39)⟩,(R u60 Z3054 60),Z4515⟩⟩,⟨⟨⟨Z281,(R Z5022 u106 106),Z281,Z281⟩,⟨Z1415,(R (R Z6935 u16 16) u80 80),Z1415,Z1415⟩,(R (R u45 Z2312 45) u61 61),Z3595⟩,⟨⟨(R Z617 u80 80),Z5342,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2555 113),Z3873⟩,⟨⟨Z1003,(R Z5525 u106 106),Z1003,Z1003⟩,⟨Z1836,(R Z7641 u24 24),Z1836,Z1836⟩,(R u120 Z2870 120),Z4314⟩,⟨⟨(R Z1196 u95 95),(R (R Z6297 u16 16) u80 80),(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u120 Z2073 120),(R u62 (R Z3183 u61 61) 62),(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4908,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2218,Z3357⟩,⟨⟨(R u65 Z441 65),Z5096,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1441,Z7017,Z1441,Z1441⟩,Z2435,Z3682⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5403,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7461 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2616 113),Z4079⟩,⟨⟨Z1040,Z5593,Z1040,Z1040⟩,⟨(R u109 Z1905 109),Z7710,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2893,(R Z4395 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4955,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1342,(R Z6818 u24 24),Z1342,Z1342⟩,(R u60 Z2250 60),Z3458⟩,⟨⟨Z506,Z5127,Z506,Z506⟩,⟨(R u29 Z1470 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2505 49),Z3756⟩,⟨⟨Z929,Z5443,Z929,Z929⟩,⟨(R Z1760 u106 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2720 113),Z4146⟩,⟨⟨Z1114,(R Z5656 u106 106),Z1114,Z1114⟩,⟨Z1968,Z7770,Z1968,Z1968⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4986,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1383 u11 11),(R Z6855 u64 64),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R Z2290 u106 106),Z3540⟩,⟨⟨Z581,(R Z5172 u106 106),Z581,Z581⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2523 49),Z3813⟩,⟨⟨(R Z983 u67 67),(R Z5489 u106 106),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1824,Z7584,Z1824,Z1824⟩,(R u39 Z2803 39),Z4254⟩,⟨⟨Z1161,Z5720,Z1161,Z1161⟩,Z2030,(R u60 Z3061 60),Z4520⟩⟩,⟨⟨⟨Z292,(R Z5037 u106 106),Z292,Z292⟩,⟨Z1419,(R (R Z6941 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2330 45),Z3615⟩,⟨⟨(R Z692 u16 16),Z5347,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2574,Z3877⟩,⟨⟨(R Z1010 u24 24),Z5533,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1846,(R Z7660 u24 24),Z1846,Z1846⟩,(R u120 Z2874 120),Z4326⟩,⟨⟨Z1232,(R (R Z6313 u16 16) u80 80),Z1232,Z1232⟩,(R Z2133 u106 106),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R Z4594 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4604,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1242 120),Z6589,(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2156,(R u127 Z3300 127)⟩,⟨⟨(R Z297 u72 72),Z5078,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1424,(R Z6976 u24 24),Z1424,Z1424⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨Z715,(R Z5366 u106 106),Z715,Z715⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7446 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2587 49),Z4051⟩,⟨⟨Z1022,Z5546,Z1022,Z1022⟩,⟨Z1854,Z7689,Z1854,Z1854⟩,(R u120 Z2879 120),(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4915,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1321,(R (R Z6790 u16 16) u80 80),Z1321,Z1321⟩,Z2229,Z3395⟩,⟨⟨Z471,Z5106,Z471,Z471⟩,⟨Z1450,(R (R Z7191 u16 16) u80 80),Z1450,Z1450⟩,(R (R Z2460 u16 16) u64 64),Z3708⟩,⟨⟨Z901,Z5422,Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2651 u56 56),(R Z4094 u106 106)⟩,⟨⟨(R u29 Z1057 29),Z5608,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z7734,Z1936,Z1936⟩,Z2946,Z4422⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4966,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1351,Z6831,Z1351,Z1351⟩,Z2255,Z3498⟩,⟨⟨(R Z511 u106 106),Z5139,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1477 29),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),Z3762⟩,⟨⟨Z934,Z5449,Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z7501 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u62 Z2752 62),Z4154⟩,⟨⟨Z1122,(R Z5673 u106 106),Z1122,Z1122⟩,⟨Z1973,Z7797,Z1973,Z1973⟩,(R u60 Z3009 60),(R Z4487 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u75 Z1396 75),Z6866,(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u45 Z2297 45),Z3572⟩,⟨⟨(R u75 Z594 75),Z5318,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2529 49),Z3854⟩,⟨⟨Z989,Z5512,Z989,Z989⟩,⟨Z1829,Z7615,Z1829,Z1829⟩,(R u127 (R u120 Z2818 120) 127),Z4272⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z5756,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,(R u39 (R u8 Z2039 8) 39),(R (R u60 Z3075 60) u64 64),Z4533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4654 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z6763 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2189,Z3327⟩,⟨⟨(R u8 Z366 8),Z5088,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u60 Z1428 60),Z6982,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2357 109),Z3671⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5376,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1647,(R (R Z7453 u16 16) u80 80),Z1647,Z1647⟩,(R u113 Z2603 113),Z4063⟩,⟨⟨Z1032,(R Z5566 u106 106),Z1032,Z1032⟩,⟨Z1867,Z7699,Z1867,Z1867⟩,(R u120 Z2883 120),Z4347⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4940,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1329,Z6799,Z1329,Z1329⟩,Z2243,Z3434⟩,⟨⟨Z478,Z5115,Z478,Z478⟩,⟨Z1460,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1460,Z1460⟩,Z2475,Z3718⟩,⟨⟨Z908,Z5431,Z908,Z908⟩,⟨Z1723,(R (R Z7471 u16 16) u80 80),Z1723,Z1723⟩,(R u120 Z2667 120),Z4103⟩,⟨⟨(R u93 Z1077 93),Z5619,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z7742,Z1946,Z1946⟩,(R u62 (R u60 Z2958 60) 62),Z4434⟩⟩,⟨⟨⟨Z187,(R Z4972 u106 106),Z187,Z187⟩,⟨Z1357,Z6840,Z1357,Z1357⟩,(R u60 Z2261 60),Z3525⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z5148,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R u93 Z1486 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),Z3769⟩,⟨⟨Z954,Z5458,Z954,Z954⟩,⟨(R (R Z1817 u67 67) u103 103),Z7546,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u120 Z2764 120),(R Z4164 u106 106)⟩,⟨⟨Z1142,Z5693,Z1142,Z1142⟩,⟨(R u39 Z1980 39),Z7830,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u127 Z3043 127),Z4494⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5007,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1408 u95 95),(R (R Z6932 u16 16) u80 80),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u45 Z2303 45),Z3578⟩,⟨⟨(R u75 Z601 75),(R Z5333 u106 106),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2551 113),Z3864⟩,⟨⟨Z997,Z5521,Z997,Z997⟩,⟨Z1833,(R Z7638 u24 24),Z1833,Z1833⟩,(R u127 Z2831 127),Z4290⟩,⟨⟨(R u71 Z1184 71),(R Z5797 u106 106),(R u71 Z1184 71),(R u71 Z1184 71)⟩,Z2067,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2213 u11 11),Z3337⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5092,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u60 Z1432 60),(R Z7000 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2383 45),Z3677⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5385,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z7458 u16 16) u80 80),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,(R u113 Z2613 113),Z4071⟩,⟨⟨Z1037,Z5588,Z1037,Z1037⟩,⟨Z1871,Z7707,Z1871,Z1871⟩,(R u120 Z2887 120),Z4370⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4952,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1336,Z6811,Z1336,Z1336⟩,Z2247,Z3454⟩,⟨⟨Z497,(R Z5120 u106 106),Z497,Z497⟩,⟨(R Z1464 u124 124),(R (R Z7398 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R (R Z2484 u80 80) u111 111),Z3733⟩,⟨⟨Z924,(R Z5436 u106 106),Z924,Z924⟩,⟨Z1754,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1754,Z1754⟩,(R u49 Z2688 49),Z4142⟩,⟨⟨Z1091,Z5638,Z1091,Z1091⟩,⟨Z1957,Z7752,Z1957,Z1957⟩,(R u62 Z2965 62),Z4446⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u72 72),Z4980,(R (R Z192 u67 67) u72 72),(R (R Z192 u67 67) u72 72)⟩,⟨Z1362,Z6848,Z1362,Z1362⟩,Z2277,Z3533⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z5158 u106 106),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u29 Z1501 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2519 113),Z3794⟩,⟨⟨Z967,(R Z5474 u106 106),Z967,Z967⟩,⟨Z1821,Z7580,Z1821,Z1821⟩,(R u120 Z2776 120),Z4170⟩,⟨⟨Z1146,Z5712,Z1146,Z1146⟩,⟨(R u39 (R Z2001 u7 7) 39),(R Z7842 u64 64),(R u39 (R Z2001 u7 7) 39),(R u39 (R Z2001 u7 7) 39)⟩,(R u60 Z3055 60),Z4516⟩⟩,⟨⟨⟨Z282,Z5023,Z282,Z282⟩,⟨Z1416,(R (R Z6937 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2315 109),Z3596⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5343,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),(R (R Z7437 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2556 113),Z3874⟩,⟨⟨Z1004,Z5526,Z1004,Z1004⟩,⟨Z1837,(R (R Z7642 u24 24) u64 64),Z1837,Z1837⟩,(R u120 Z2871 120),Z4318⟩,⟨⟨Z1228,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1228,Z1228⟩,(R u45 Z2084 45),(R u127 Z3242 127),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4910,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u75 Z2219 75),Z3359⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5097,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1442,Z7019,Z1442,Z1442⟩,(R Z2456 u64 64),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5418,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7462 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2617 113),Z4080⟩,⟨⟨Z1041,Z5599,Z1041,Z1041⟩,⟨(R u109 Z1906 109),(R Z7711 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113),(R Z4396 u106 106)⟩⟩,⟨⟨⟨Z141,Z4957,Z141,Z141⟩,⟨Z1343,(R Z6822 u24 24),Z1343,Z1343⟩,Z2251,Z3488⟩,⟨⟨(R Z507 u106 106),Z5128,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1471 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2506 113),Z3758⟩,⟨⟨Z930,Z5444,Z930,Z930⟩,⟨(R Z1762 u106 106),Z7490,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2726 113),Z4147⟩,⟨⟨(R Z1116 u24 24),Z5658,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1969,(R Z7775 u64 64),Z1969,Z1969⟩,(R (R Z2996 u106 106) u124 124),Z4452⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4991,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,Z6856,Z1388,Z1388⟩,(R (R Z2291 u106 106) u124 124),Z3542⟩,⟨⟨(R (R Z588 u11 11) u16 16),(R Z5173 u106 106),(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z3817⟩,⟨⟨Z984,Z5494,Z984,Z984⟩,⟨Z1825,Z7585,Z1825,Z1825⟩,(R u39 Z2806 39),Z4258⟩,⟨⟨(R (R Z1169 u7 7) u24 24),(R Z5732 u106 106),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,(R u39 Z2031 39),(R u60 Z3066 60),(R Z4527 u106 106)⟩⟩,⟨⟨⟨Z293,Z5042,Z293,Z293⟩,⟨(R u60 Z1420 60),(R (R Z6942 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2331 45),Z3616⟩,⟨⟨(R Z694 u16 16),Z5352,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,(R (R Z7441 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2576 49),Z3878⟩,⟨⟨(R Z1011 u24 24),(R Z5535 u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1847,(R Z7661 u24 24),Z1847,Z1847⟩,(R u120 Z2875 120),Z4327⟩,⟨⟨(R u120 Z1234 120),(R (R Z6321 u16 16) u80 80),(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2145,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z4595 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4650 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1245 120),Z6641,(R u120 Z1245 120),(R u120 Z1245 120)⟩,Z2157,(R u120 Z3310 120)⟩,⟨⟨(R Z299 u72 72),Z5079,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1425,(R Z6977 u24 24),Z1425,Z1425⟩,(R u62 (R u45 Z2337 45) 62),Z3633⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5367,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7447 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2588 49),Z4052⟩,⟨⟨Z1023,(R Z5552 u106 106),Z1023,Z1023⟩,⟨Z1859,Z7692,Z1859,Z1859⟩,(R u120 Z2880 120),(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4916,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1322,Z1322⟩,(R u75 Z2230 75),Z3397⟩,⟨⟨Z472,(R Z5108 u106 106),Z472,Z472⟩,⟨Z1451,(R (R Z7195 u16 16) u80 80),Z1451,Z1451⟩,(R (R Z2461 u16 16) u64 64),Z3710⟩,⟨⟨Z904,(R Z5424 u106 106),Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2660 120),(R Z4095 u106 106)⟩,⟨⟨Z1065,(R Z5610 u106 106),Z1065,Z1065⟩,⟨Z1937,Z7735,Z1937,Z1937⟩,(R u62 (R u60 Z2947 60) 62),Z4425⟩⟩,⟨⟨⟨Z165,Z4967,Z165,Z165⟩,⟨Z1354,Z6833,Z1354,Z1354⟩,(R u60 Z2256 60),Z3500⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z5141 u106 106),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R u29 Z1480 29),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨Z936,Z5454,Z936,Z936⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z7509 u24 24),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u62 Z2754 62),Z4155⟩,⟨⟨Z1124,Z5674,Z1124,Z1124⟩,⟨Z1974,Z7798,Z1974,Z1974⟩,(R u127 Z3037 127),(R Z4488 u106 106)⟩⟩,⟨⟨⟨Z247,Z5003,Z247,Z247⟩,⟨Z1401,(R Z6868 u64 64),Z1401,Z1401⟩,(R u45 Z2298 45),Z3574⟩,⟨⟨(R u75 Z595 75),Z5322,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2531 49),Z3858⟩,⟨⟨Z991,(R Z5514 u106 106),Z991,Z991⟩,⟨Z1830,Z7620,Z1830,Z1830⟩,(R u120 Z2820 120),Z4274⟩,⟨⟨Z1175,(R Z5769 u106 106),Z1175,Z1175⟩,(R u8 Z2043 8),(R (R u60 Z3077 60) u64 64),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4655 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1261 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2210,Z3328⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),Z5089,(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24)⟩,⟨(R u60 Z1429 60),Z6984,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2359 109),Z3672⟩,⟨⟨(R Z722 u77 77),Z5377,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1650,(R (R Z7454 u16 16) u80 80),Z1650,Z1650⟩,(R u113 Z2604 113),Z4066⟩,⟨⟨Z1033,(R Z5567 u106 106),Z1033,Z1033⟩,⟨Z1868,Z7702,Z1868,Z1868⟩,(R u120 Z2884 120),Z4350⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4941,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1330,Z6800,Z1330,Z1330⟩,Z2244,Z3439⟩,⟨⟨Z488,Z5116,Z488,Z488⟩,⟨(R Z1461 u124 124),Z7245,(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2478,Z3719⟩,⟨⟨Z920,Z5432,Z920,Z920⟩,⟨Z1735,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1735,Z1735⟩,(R u120 Z2673 120),Z4104⟩,⟨⟨(R u93 Z1082 93),Z5620,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z7748,Z1948,Z1948⟩,(R u62 (R u60 Z2959 60) 62),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4973,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1358,Z6841,Z1358,Z1358⟩,(R u60 Z2262 60),Z3527⟩,⟨⟨(R u75 Z548 75),(R Z5150 u106 106),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u93 Z1493 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2515 113),Z3773⟩,⟨⟨Z958,Z5459,Z958,Z958⟩,⟨Z1818,Z7554,Z1818,Z1818⟩,Z2770,Z4166⟩,⟨⟨Z1143,Z5708,Z1143,Z1143⟩,⟨(R u39 Z1983 39),(R Z7831 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u127 Z3044 127),Z4495⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z5014 u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1413,(R (R Z6933 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2305 45),Z3589⟩,⟨⟨Z607,Z5335,Z607,Z607⟩,⟨(R u93 Z1531 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2553 113),Z3866⟩,⟨⟨Z998,Z5522,Z998,Z998⟩,⟨Z1834,(R Z7639 u24 24),Z1834,Z1834⟩,(R u120 Z2867 120),Z4294⟩,⟨⟨(R u71 Z1190 71),Z5802,(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R u120 Z2068 120),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4556⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4906,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u93 Z1286 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2214 u11 11),Z3339⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5093,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u60 Z1433 60),Z7009,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 (R u39 Z2384 39) 45),Z3679⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5397 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z7459 u16 16) u80 80),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,(R u113 Z2614 113),Z4074⟩,⟨⟨Z1038,(R Z5591 u106 106),Z1038,Z1038⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7708,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2889 120),Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4953,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1337,Z6812,Z1337,Z1337⟩,(R u60 Z2248 60),Z3455⟩,⟨⟨Z499,Z5121,Z499,Z499⟩,⟨(R Z1465 u124 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R (R Z2485 u80 80) u111 111),Z3735⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨Z1757,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1757,Z1757⟩,(R u113 Z2708 113),Z4143⟩,⟨⟨Z1095,Z5653,Z1095,Z1095⟩,⟨Z1960,(R Z7753 u64 64),Z1960,Z1960⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),Z4447⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4984 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,Z6849,Z1375,Z1375⟩,Z2286,Z3536⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5159,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u29 Z1502 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨Z969,Z5475,Z969,Z969⟩,⟨Z1822,Z7582,Z1822,Z1822⟩,(R Z2785 u126 126),Z4171⟩,⟨⟨Z1147,(R Z5718 u106 106),Z1147,Z1147⟩,⟨(R u39 (R Z2002 u7 7) 39),(R Z7852 u64 64),(R u39 (R Z2002 u7 7) 39),(R u39 (R Z2002 u7 7) 39)⟩,(R u60 Z3056 60),Z4518⟩⟩,⟨⟨⟨Z290,Z5024,Z290,Z290⟩,⟨(R u60 Z1417 60),(R (R Z6938 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3613⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5345 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨Z1005,Z5527,Z1005,Z1005⟩,⟨Z1838,(R Z7645 u24 24),Z1838,Z1838⟩,(R u120 Z2872 120),Z4319⟩,⟨⟨Z1229,(R (R Z6305 u16 16) u80 80),Z1229,Z1229⟩,(R u109 Z2121 109),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4911,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,(R (R Z6787 u16 16) u80 80),Z1304,Z1304⟩,Z2223,Z3361⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5102,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1444,(R Z7035 u64 64),Z1444,Z1444⟩,(R Z2457 u16 16),Z3686⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5419,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7463 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2628,Z4084⟩,⟨⟨Z1042,(R Z5601 u106 106),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z7715,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2928 113),Z4402⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z4959 u106 106),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1344,(R Z6823 u24 24),Z1344,Z1344⟩,(R u60 Z2252 60),Z3489⟩,⟨⟨(R Z508 u106 106),Z5132,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1473 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2507 113),Z3759⟩,⟨⟨Z931,Z5445,Z931,Z931⟩,⟨(R Z1763 u106 106),Z7494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2731 u125 125),Z4148⟩,⟨⟨(R Z1118 u24 24),Z5663,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1970,Z7776,Z1970,Z1970⟩,(R (R Z2997 u106 106) u126 126),Z4470⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4993,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u75 Z1389 75),Z6857,(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R (R Z2292 u106 106) u124 124),Z3543⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z5178,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2526 49),Z3818⟩,⟨⟨(R Z985 u67 67),Z5509,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1826,Z7586,Z1826,Z1826⟩,(R (R Z2809 u56 56) u63 63),Z4262⟩,⟨⟨(R Z1170 u24 24),(R Z5733 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u39 Z2032 39),(R u60 Z3067 60),(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5073,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1421,(R (R Z6943 u16 16) u80 80),Z1421,Z1421⟩,(R u62 (R u45 Z2332 45) 62),Z3617⟩,⟨⟨(R Z695 u16 16),Z5358,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2577 49),Z3879⟩,⟨⟨(R Z1015 u24 24),Z5536,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1849,(R Z7667 u24 24),Z1849,Z1849⟩,(R u120 Z2876 120),Z4331⟩,⟨⟨(R u120 Z1236 120),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2150,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z4596 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4651 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1248 u72 72),(R (R Z6716 u16 16) u80 80),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2158,Z3318⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z5082,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R u60 Z1426 60),(R Z6978 u24 24),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2338 45),Z3652⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5368,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7450 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2591 49),Z4058⟩,⟨⟨Z1024,Z5553,Z1024,Z1024⟩,⟨Z1865,(R Z7696 u64 64),Z1865,Z1865⟩,(R u120 Z2881 120),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4938,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1327,Z6793,Z1327,Z1327⟩,(R u75 Z2235 75),Z3399⟩,⟨⟨Z475,Z5109,Z475,Z475⟩,⟨Z1453,(R (R Z7197 u16 16) u80 80),Z1453,Z1453⟩,Z2472,Z3715⟩,⟨⟨Z906,Z5425,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7469 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2661 120),(R Z4096 u106 106)⟩,⟨⟨(R u93 Z1070 93),Z5612,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z7740 u64 64),Z1940,Z1940⟩,(R u60 Z2950 60),Z4426⟩⟩,⟨⟨⟨Z181,Z4968,Z181,Z181⟩,⟨Z1355,(R Z6838 u64 64),Z1355,Z1355⟩,(R u60 Z2258 60),Z3505⟩,⟨⟨(R u75 Z541 75),Z5142,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7412 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨Z941,Z5455,Z941,Z941⟩,⟨(R (R Z1814 u67 67) u103 103),Z7516,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R Z2757 u56 56),(R Z4162 u106 106)⟩,⟨⟨Z1125,Z5675,Z1125,Z1125⟩,⟨Z1975,(R Z7822 u64 64),Z1975,Z1975⟩,(R u127 Z3038 127),Z4489⟩⟩,⟨⟨⟨(R u8 Z249 8),(R Z5005 u106 106),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u75 Z1402 75),Z6871,(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u45 Z2299 45),Z3575⟩,⟨⟨(R u75 Z599 75),Z5328,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u93 Z1527 93),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2532 49),Z3860⟩,⟨⟨Z992,Z5515,Z992,Z992⟩,⟨Z1831,(R Z7633 u24 24),Z1831,Z1831⟩,(R u127 (R u120 Z2822 120) 127),Z4278⟩,⟨⟨(R u71 Z1177 71),Z5774,(R u71 Z1177 71),(R u71 Z1177 71)⟩,(R u8 Z2045 8),(R u62 Z3176 62),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4656 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1266 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R Z2211 u11 11),Z3333⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24),Z5090,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24)⟩,⟨Z1430,Z6987,Z1430,Z1430⟩,(R u109 Z2364 109),Z3674⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5383 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R Z7455 u16 16) u80 80),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R u113 Z2605 113),Z4067⟩,⟨⟨Z1034,Z5572,Z1034,Z1034⟩,⟨Z1869,(R Z7704 u64 64),Z1869,Z1869⟩,(R u120 Z2885 120),Z4351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4943,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1333,Z6803,Z1333,Z1333⟩,(R u60 Z2245 60),Z3451⟩,⟨⟨Z491,Z5117,Z491,Z491⟩,⟨(R Z1462 u124 124),Z7275,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R Z2482 u111 111),Z3721⟩,⟨⟨Z921,Z5433,Z921,Z921⟩,⟨Z1750,(R (R Z7474 u16 16) u80 80),Z1750,Z1750⟩,(R Z2678 u124 124),Z4126⟩,⟨⟨(R u93 Z1083 93),(R Z5632 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z7749,Z1951,Z1951⟩,(R u60 Z2961 60),(R Z4443 u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4974,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1359,Z6842,Z1359,Z1359⟩,Z2273,Z3528⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z5151,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z7417 u16 16) u80 80),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u113 Z2516 113),Z3774⟩,⟨⟨Z959,Z5464,Z959,Z959⟩,⟨Z1819,(R Z7567 u24 24),Z1819,Z1819⟩,(R u120 Z2772 120),Z4167⟩,⟨⟨Z1144,(R Z5710 u106 106),Z1144,Z1144⟩,⟨(R u39 (R Z1999 u7 7) 39),(R Z7832 u64 64),(R u39 (R Z1999 u7 7) 39),(R u39 (R Z1999 u7 7) 39)⟩,(R Z3049 u124 124),Z4496⟩⟩,⟨⟨⟨Z267,Z5016,Z267,Z267⟩,⟨Z1414,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1414,Z1414⟩,(R u45 Z2306 45),Z3591⟩,⟨⟨Z611,Z5341,Z611,Z611⟩,⟨(R u93 Z1532 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2554 113),Z3868⟩,⟨⟨Z999,Z5523,Z999,Z999⟩,⟨Z1835,(R Z7640 u24 24),Z1835,Z1835⟩,(R u120 Z2868 120),Z4296⟩,⟨⟨(R u71 Z1193 71),(R Z5838 u106 106),(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u120 Z2070 120),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4563 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4907,Z35,Z35⟩,⟨(R u93 Z1287 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2217,Z3352⟩,⟨⟨(R u65 Z440 65),(R Z5095 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,(R Z7015 u64 64),Z1440,Z1440⟩,(R u45 (R u39 Z2393 39) 45),Z3680⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5398 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,(R u113 Z2615 113),Z4075⟩,⟨⟨Z1039,Z5592,Z1039,Z1039⟩,⟨(R u45 (R u39 Z1885 39) 45),Z7709,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u120 Z2892 120),Z4378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4954,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,Z6815,Z1341,Z1341⟩,Z2249,Z3456⟩,⟨⟨Z502,Z5122,Z502,Z502⟩,⟨(R u29 Z1468 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2486 u80 80) u111 111),Z3737⟩,⟨⟨Z927,Z5438,Z927,Z927⟩,⟨(R Z1759 u106 106),(R (R Z7486 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2719 113),Z4144⟩,⟨⟨Z1102,Z5654,Z1102,Z1102⟩,⟨Z1961,Z7769,Z1961,Z1961⟩,(R (R Z2994 u124 124) u126 126),Z4450⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4985,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z1382,Z6850,Z1382,Z1382⟩,(R (R Z2289 u106 106) u124 124),Z3538⟩,⟨⟨Z565,Z5160,Z565,Z565⟩,⟨(R u29 Z1503 29),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2522,Z3810⟩,⟨⟨Z980,Z5476,Z980,Z980⟩,⟨Z1823,Z7583,Z1823,Z1823⟩,Z2787,Z4172⟩,⟨⟨Z1148,Z5719,Z1148,Z1148⟩,(R u39 (R Z2003 u7 7) 39),(R u60 Z3060 60),Z4519⟩⟩,⟨⟨⟨Z291,(R Z5036 u106 106),Z291,Z291⟩,⟨Z1418,(R (R Z6940 u16 16) u80 80),Z1418,Z1418⟩,Z2329,Z3614⟩,⟨⟨Z671,Z5346,Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113),Z3876⟩,⟨⟨Z1009,Z5532,Z1009,Z1009⟩,⟨Z1840,(R Z7653 u24 24),Z1840,Z1840⟩,(R u120 Z2873 120),Z4322⟩,⟨⟨(R u120 Z1231 120),(R (R Z6309 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u109 Z2122 109),(R u127 (R (R Z3259 u95 95) u125 125) 127),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4912,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R (R Z6788 u16 16) u80 80),Z1307,Z1307⟩,(R u75 Z2224 75),Z3392⟩,⟨⟨Z459,Z5104,Z459,Z459⟩,⟨Z1445,(R (R Z7188 u16 16) u80 80),Z1445,Z1445⟩,(R (R Z2458 u16 16) u64 64),Z3688⟩,⟨⟨Z883,Z5420,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7465 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z2637 60),Z4086⟩,⟨⟨(R u29 Z1044 29),Z5602,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z7731 u64 64),Z1924,Z1924⟩,(R u113 Z2933 113),Z4403⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4960,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1345,(R (R Z6828 u24 24) u64 64),Z1345,Z1345⟩,Z2253,Z3491⟩,⟨⟨(R Z509 u106 106),Z5133,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1474 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2508 113),Z3760⟩,⟨⟨Z932,(R Z5447 u106 106),Z932,Z932⟩,⟨(R u39 Z1770 39),Z7495,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2734,Z4151⟩,⟨⟨(R Z1119 u24 24),(R Z5665 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1971,Z7779,Z1971,Z1971⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4995 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u75 Z1394 75),(R Z6862 u64 64),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R Z2293 u124 124),Z3564⟩,⟨⟨(R Z591 u16 16),Z5314,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2527 49),Z3820⟩,⟨⟨(R Z986 u67 67),Z5510,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1827,(R Z7587 u64 64),Z1827,Z1827⟩,(R u127 (R u120 Z2815 120) 127),Z4266⟩,⟨⟨(R (R Z1171 u7 7) u24 24),Z5738,(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,(R u39 (R u8 Z2034 8) 39),(R u60 Z3068 60),Z4531⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5075,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u60 Z1422 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2333 45),Z3618⟩,⟨⟨Z696,Z5363,Z696,Z696⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2578 49),Z3881⟩,⟨⟨Z1020,Z5537,Z1020,Z1020⟩,⟨Z1850,(R (R Z7672 u24 24) u64 64),Z1850,Z1850⟩,(R u120 Z2877 120),Z4332⟩,⟨⟨Z1238,(R Z6449 u24 24),Z1238,Z1238⟩,Z2151,(R u127 (R u120 Z3298 120) 127),Z4599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20706 ok20706)
