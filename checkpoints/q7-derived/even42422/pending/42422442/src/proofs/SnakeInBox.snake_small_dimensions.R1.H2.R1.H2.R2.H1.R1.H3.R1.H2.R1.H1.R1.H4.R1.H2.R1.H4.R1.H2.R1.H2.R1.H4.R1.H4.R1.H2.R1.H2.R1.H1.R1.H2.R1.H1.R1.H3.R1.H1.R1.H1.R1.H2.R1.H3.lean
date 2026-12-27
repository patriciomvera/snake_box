import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 9002983994349209714758) (lf 57349)) (node (lf 88255274378863047984037892) (lf 8855220860888101011472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 7822320306140008218676) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 6789140490831622602772) (lf 16443613413) (lf 16443613413))) (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 6715425574329711493144) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098123517960) (lf 137999849668640) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091627) (lf 1098969576328445984) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 13087703092) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 131953475846196) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 16846323828) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 107763145932836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 900819991971561526) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 918839882200645672) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686305) (lf 13288128560) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1204359) (lf 3342661) (lf 134156391448686) (lf 1204359)) (node (lf 100617059360903) (lf 918813494055895056) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7822320312737077985344) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 9002839851673342902292) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122169894) (lf 8265042148516679974936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1130533259848810532) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 1062950674377408544) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 138551351017536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667223) (lf 666607513789169672) (lf 16577667223) (lf 16577667223)) (node (lf 1135041812513849524) (lf 8707908128071660404772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 18143619751945) (lf 131954482479182) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565532897432) (lf 1135023662652096552) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401457348696) (lf 140746883858444) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 1071986461069115440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 109961363914776) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129453998121) (lf 1153055654958497812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 14227767336) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 2056240) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 2097184) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182836929063844724740) (lf 100066497314856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 123159530176596) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 1044909887320227848) (lf 5973385241) (lf 5973385241)) (node (lf 7852597337) (lf 7969822193439333613606) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507017) (lf 9664004112) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 8855301941074556616748) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 118756651761676) (lf 843843) (lf 843843)) (node (lf 3178785) (lf 135252279214136) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 3020251147) (lf 6715389545532692463640) (lf 3020251147) (lf 3020251147)) (node (lf 13490512007) (lf 16845471756) (lf 13490512007) (lf 13490512007)) (node (lf 15772246187) (lf 135249997512726) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 864780748853870616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446953) (lf 100067235512366) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 1130512371275055172) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 828752495148138532) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087250813060) (lf 107213927071788) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651826838) (lf 864786790262095912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 1153012773199069192) (lf 778333) (lf 778333)) (node (lf 14020088509751603462204) (lf 8560262118987189125158) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12751913102) (lf 864770297587630096) (lf 12751913102) (lf 12751913102)) (node (lf 12685058221) (lf 7822338317239982850094) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 140747018207246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 127556503011396) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 130856380121176) (lf 548869)) (node (lf 125906229502117) (lf 7822230214356251344912) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568160) (lf 9298077846437966217268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 6789149498030877360148) (lf 16443547813) (lf 16443547813))) (node (node (lf 13745036271621) (lf 3506545) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062952877763674276) (lf 7084369463003828371480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 2056224) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639725) (lf 393248) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143082831885) (lf 12886237248) (lf 18143082831885) (lf 18143082831885)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1130537661385048152) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 8560181053094384680996) (lf 8389566549) (lf 8389566549))) (node (node (lf 1499287) (lf 918839888039215168) (lf 1499287) (lf 1499287)) (node (lf 4362543145) (lf 1135012667535654952) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 135249057988616) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 15838576688) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1335435) (lf 3260743) (lf 17181884534) (lf 1335435)) (node (lf 1035927981531652258) (lf 954842291477528592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 1080969471202017344) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 108861583835156) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943849737030778894) (lf 1134990677303214104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772246155) (lf 140754334023716) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 13153894432) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9731948680) (lf 15033983072) (lf 9731948680) (lf 9731948680)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577519767) (lf 675614713043927048) (lf 16577519767) (lf 16577519767)) (node (lf 974963) (lf 9003074047650059616292) (lf 974963) (lf 974963))) (node (node (lf 48929945329673) (lf 1135023667417153620) (lf 48929945329673) (lf 48929945329673)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 1585320401457315872) (lf 7969732107153134878732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293449) (lf 7305793459875714990136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 123155503644696) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840311429) (lf 1130511267736879112) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789388489) (lf 738672805482364950) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 24740152582155) (lf 954870333050617872) (lf 24740152582155) (lf 24740152582155)) (node (lf 26941189333009) (lf 95669054717996) (lf 26941189333009) (lf 26941189333009)) (node (lf 1062962225558880396) (lf 138004682096688) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407344877742) (lf 140753461166112) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190675) (lf 13086867496) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338862825528) (lf 1153022670817132582) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007061) (lf 100065222246416) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 1008900880974069804) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 17181016076) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 9076770962947600744504) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 774702704026288152) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 137998641659924) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722712109) (lf 828752495148040224) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 918828891648401540) (lf 1135014318682636312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91882494649641645491191824) (lf 11677581358) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 1130537660042870852) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 1062939679261065252) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10256632912558071889926) (lf 1135014320024813612) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 1135002771930857512) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 1062924286098276360) (lf 778323) (lf 778323)) (node (lf 141304224653533) (lf 1153049059096592422) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53330676293649) (lf 1134986279256391696) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362592311) (lf 8265096203806836424750) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 135253084520516) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 129757942218856) (lf 548883)) (node (lf 1026919682161262724) (lf 8264961079325340647440) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 9298239976024551850036) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 828743699055116308) (lf 7986815079) (lf 7986815079))) (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763625100) (lf 9297978751853001097240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 1130494776941264932) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823917) (lf 130849266073632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26940249612303) (lf 13423370312) (lf 26940249612303) (lf 26940249612303)) (node (lf 134702322573477) (lf 131953610063926) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 1130534364192292972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676543674628493180980) (lf 129753378816036) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 31337759301653) (lf 1080969474624847936) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719541) (lf 1008916274136809512) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 639588115048153100) (lf 14832804045) (lf 14832804045)) (node (lf 141303352131776) (lf 1044953867785797680) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 1153049062452035672) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 8855446040869469945872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 134150351650836) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3441023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384938639) (lf 11543085096) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 16845684774) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584210991) (lf 1044943972181000224) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 116561923440716) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254427353238) (lf 738665108095631368) (lf 135254427353238) (lf 135254427353238)) (node (lf 16577781943) (lf 972868784883105830) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092911641) (lf 6346364587667236257808) (lf 48932092911641) (lf 48932092911641)) (node (lf 516123) (lf 810742496161595436) (lf 516123) (lf 516123)) (node (lf 15101296856) (lf 9395634188) (lf 15101296856) (lf 15101296856)) (node (lf 3244303) (lf 7969885253729721565240) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 819738698689347608) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 1130531058946473992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 101165136543766) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743115) (lf 10201096216) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695688721) (lf 109962706092076) (lf 62125695688721) (lf 62125695688721)) (node (lf 61028197523471) (lf 1130512370469748792) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 91270471270436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 138551552344104) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 819749693805658152) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 1153011673687425032) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 108862791794726) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667668) (lf 9664315408) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 7822230230848925761582) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 738668406630514702) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 1153051259327840312) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 6715398552731947221016) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 1130537656821645332) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 1098968476816801824) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448974183116652550) (lf 11544059948) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1130531063107223622) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 140748494602276) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834835) (lf 864786796906020910) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 954862082686615592) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 101164197019656) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 972878680487821360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 303139) (lf 774698305979777040) (lf 303139) (lf 303139)) (node (lf 516151) (lf 819754093462863924) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 6789077440436839301140) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 1153055658179723332) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 17181769832) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 7822284257551779889168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 8265060179407863906358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 101165002326036) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060943) (lf 8265006119719660945432) (lf 61026184060943) (lf 61026184060943)) (node (lf 972888033719779464) (lf 1130512369127571492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127590605) (lf 882806686598234144) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26940249612297) (lf 1335374) (lf 26940249612297) (lf 26940249612297)) (node (lf 134702591025317) (lf 12885540928) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577667283) (lf 6789032397843495747592) (lf 16577667283) (lf 16577667283)) (node (lf 139104664461493) (lf 17181212708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48930482233367) (lf 112163272900684) (lf 48930482233367) (lf 48930482233367)) (node (lf 864792845495992472) (lf 1135019264605519912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794719) (lf 76969035431948) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 1153055659521900632) (lf 2483101701)) (node (lf 31339370061863) (lf 95667712540696) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161895) (lf 9002983966861419020308) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 116561319460899) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 12885426216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1130538757541249062) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 15838576672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 945853788350218387) (lf 107213926793256) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855654) (lf 14227767374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 882780298318970888) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 1098969576328527910) (lf 7986913337) (lf 7986913337))) (node (node (lf 84122774184073) (lf 7526956208386795044880) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 101164465455116) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 127555697705016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826477860678582280) (lf 1008889885857480728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217785703672605851654) (lf 1130538755527983112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 108861718052886) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 878296495538143256) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 123156845821996) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879339913230) (lf 1130533261190987832) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171696) (lf 8781397866791225835556) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 954846693886673028) (lf 864785697394393132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 954857684640038952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 8560036922513145774088) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711436585663037532) (lf 129753513033766) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12751913102) (lf 138548129792016) (lf 12751913102) (lf 12751913102)) (node (lf 8389107757) (lf 864786791201767470) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 90169483231246) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 108864805060676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 783709903281045528) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 16845553686) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 11140382752) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956871) (lf 11677491246) (lf 9731956871) (lf 9731956871)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 16846094424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 8707691955289546227748) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253527) (lf 1135002771931029550) (lf 1253527) (lf 1253527)) (node (lf 3825655833) (lf 900819985864507432) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 1153022668803866632) (lf 2056395) (lf 2056395)) (node (lf 210014640652350) (lf 1107986671322202160) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1400995) (lf 6641611572038928285712) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 864790089736650804) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 9932374036) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 134153707094086) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 9003056051943247773766) (lf 90117)) (node (lf 88255274414891845003001860) (lf 9297942718657935556624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35737953509409) (lf 9298059832039456702516) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676933) (lf 90169885884436) (lf 15906676933) (lf 15906676933))) (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 16844718112) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873101) (lf 101158828245024) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783705509597364358) (lf 12215148598) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 138550545711156) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 16846340214) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 1153029267752779812) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 954863187500105782) (lf 1237139) (lf 1237139)) (node (lf 3825639465) (lf 954868679756480552) (lf 3825639465) (lf 3825639465)) (node (lf 8389402717) (lf 129751499767816) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686273) (lf 140750776483888) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335431) (lf 3162439) (lf 135255903092846) (lf 1335431)) (node (lf 127005875364007) (lf 8265060158517142978576) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 8265060184905422045248) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 9076626827968315326484) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957880799342247591950) (lf 918817892102406168) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302231115) (lf 1130534359360454692) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 1098979471933243424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79724123619464) (lf 14228676692) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 112163608428616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577618119) (lf 6789068426640514777096) (lf 16577618119) (lf 16577618119)) (node (lf 1103514964915290292) (lf 8781695104366632828964) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31338296188949) (lf 138546787237955) (lf 31338296188949) (lf 31338296188949)) (node (lf 105565532881048) (lf 1080987063388209192) (lf 105565532881048) (lf 105565532881048)) (node (lf 12986944728738600517664) (lf 738667307924226060) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3383707) (lf 140753326932016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 112160387203096) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1130494775062216712) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047028777) (lf 1153056754470141972) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624500363) (lf 774708755769425936) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365777) (lf 15033172008) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629901) (lf 138003205521456) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080995317913796782) (lf 140751984590880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182981044251920580612) (lf 109955994943523) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 131955623329876) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 738665108900970504) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 8560118003799113007142) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007063) (lf 94567664025616) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056383) (lf 7822320301741961707564) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211553) (lf 17181376568) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 1130533258238197772) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 17181098006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 918841536568459288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695639569) (lf 105564793733166) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916691) (lf 16845930564) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 11006246948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 900815587817930792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 828737101985349640) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 8781623047872106397734) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342700049) (lf 900799095143464976) (lf 35736342700049) (lf 35736342700049)) (node (lf 16980091061) (lf 8265060175009817395246) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 101164599672846) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 129755526299716) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 134154915053656) (lf 155655)) (node (lf 810742502000967812) (lf 9297969740255699828752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779502624) (lf 1008905279020580916) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369543845) (lf 7969741118750436147220) (lf 15369543845) (lf 15369543845))) (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 7527091320773662916632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 138003205521440) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 118753161773088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 12885450816) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 12214452278) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1130538760896692312) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 9002902910864219226148) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 954868685058244672) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 918844280247222312) (lf 4362543129) (lf 4362543129)) (node (lf 15101305045) (lf 17180983304) (lf 15101305045) (lf 15101305045)) (node (lf 141304157569216) (lf 15972810800) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8707908156658962727000) (lf 1597579)) (node (lf 1035923583015338118) (lf 1008885487811280912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 8560181044298291658772) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 8265096191712208519192) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 137999849750566) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1044942872669356064) (lf 1957999) (lf 1957999))) (node (node (lf 9731932296) (lf 16107462768) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424645268) (lf 131954818023496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135254427451590) (lf 6789077433839769534472) (lf 135254427451590) (lf 135254427451590)) (node (lf 7986896951) (lf 1153055656032239652) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092846101) (lf 1135039060579942512) (lf 48932092846101) (lf 48932092846101)) (node (lf 499739) (lf 8855220876281263800364) (lf 499739) (lf 499739)) (node (lf 1585320401323098144) (lf 747674507178983436) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 131951596797976) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 1130512367248523272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992019110461640) (lf 90170020102166) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217707533) (lf 1080953530431176720) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688745) (lf 98967589650476) (lf 62125695688745) (lf 62125695688745)) (node (lf 1062970472097464460) (lf 138005084799024) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 140753863868448) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 116561319460904) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 138554572243056) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272277) (lf 8707601867903835865096) (lf 15101272277) (lf 15101272277)) (node (lf 1693418338862694456) (lf 7305793449980110340134) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007049) (lf 105562780467216) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004373065187498) (lf 8265096202707324796972) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876163) (lf 8707836057283482812428) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 9003056044246666379320) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 8264916047727113371672) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 11006148640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 327715) (lf 1171471) (lf 1171471)) (node (lf 91882494649641645491159056) (lf 116559910174766) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 64327403610181) (lf 1130538759554515012) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 1071946878650023972) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1252030384833748998) (lf 810743601377476654) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 31339772813337) (lf 819754091852234792) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1071931485487235080) (lf 778267) (lf 778267)) (node (lf 141304224653501) (lf 1153052357631524902) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297071879269580816) (lf 6420241635954756255760) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 17181032462) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 17181474884) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 130857453863016) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 9297978747454954586128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 864791189248278582) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 1071938082557001748) (lf 7047274567) (lf 7047274567))) (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 7527136356769936703512) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 137999715532836) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091597) (lf 134148203610144) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 18143082815497) (lf 13691543628) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 1130537662727225452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 130852890460196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346069) (lf 1135012670153392192) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 1135017065582231592) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (node (lf 1157563658807279808) (lf 1062968266563715120) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1089541) (lf 3457353) (lf 8781713147352444665944) (lf 1089541)) (node (lf 31338833174565) (lf 9298239956233342550032) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 9298113886230101524552) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 135249863294996) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3473791) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458745999) (lf 11677319208) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249052438445024641036) (lf 1130531060959739942) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856700463) (lf 140750776483872) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 123158993305676) (lf 65424767508503) (lf 65424767508503)) (node (lf 135254024700054) (lf 747672307484590088) (lf 135254024700054) (lf 135254024700054)) (node (lf 135805928259766) (lf 1044926379994775590) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846089) (lf 6420151563962208682000) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 7822230229749414133804) (lf 417835) (lf 417835)) (node (lf 140752589652184) (lf 972854491231944716) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457297) (lf 8560181064089500958776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 57728186064937) (lf 864774695634141208) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 1130533257969762312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957033582792) (lf 7969822184643240591382) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112709673787531) (lf 13087473688) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605737) (lf 112161729380396) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920488879339946054) (lf 16845832248) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129722695729) (lf 7969741127546529169444) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136316053) (lf 783720904101576748) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 864785690750451752) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272217) (lf 747672308155727880) (lf 15101272217) (lf 15101272217)) (node (lf 2056435) (lf 8560181054193896308774) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667656) (lf 116557896908816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389140541) (lf 7084369475098456277038) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 9529720846) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 9003083065844430651448) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 7084333434206809341976) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 140754333892628) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 140748494503968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81605370723237347941498886) (lf 11543273516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1130533262130511942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 101166076067876) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893331) (lf 107214061289518) (lf 10268893331) (lf 10268893331)) (node (lf 4362543159) (lf 1008905279020367912) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 7969822176946659196936) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 1044936275599491120) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 319523) (lf 8264916043329066860560) (lf 319523) (lf 319523)) (node (lf 516143) (lf 7822239241346715402292) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 7969669061156398088212) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 118760544075846) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 130857722298476) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8265006115321614434320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 1008906378532208694) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 7969822183543728963604) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026049810471) (lf 8855301930079440338968) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 16845668388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 12348489760) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035172900632860393480) (lf 639043) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 116561118134336) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352151) (lf 76974940848136) (lf 14564352151) (lf 14564352151)) (node (lf 139104664330421) (lf 8560262117887677497380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301641) (lf 1080976073842098252) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897460) (lf 123151745400872) (lf 105565532897460) (lf 105565532897460)) (node (lf 778319) (lf 828739301008474124) (lf 778319) (lf 778319)) (node (lf 3416479) (lf 1071984262045827120) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 9076897090125446414440) (lf 4630585349)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 1130481580922486792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258185) (lf 9003056024455457079316) (lf 7047258185) (lf 7047258185))) (node (node (lf 11476770955) (lf 878285499884830736) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 13422362664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 140754334040102) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 15972810784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 95668450738216) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 15033172046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 891787497707929608) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986815065) (lf 1107976775717486630) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094462613) (lf 684626313432203280) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 876645) (lf 8707691942095406694412) (lf 876645) (lf 876645)) (node (lf 3277079) (lf 129754720993336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678565896) (lf 1134990677302902808) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736542807803314182) (lf 140754333794312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 118757322850326) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 878297595049787416) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644899552838074382) (lf 1130534360702631992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662138928) (lf 9002758795676143108132) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087250813074) (lf 900827139401121836) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925158) (lf 1008900880973791272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307448473) (lf 8707610875103090622472) (lf 119311307448473) (lf 119311307448473)) (node (lf 1711436585663037500) (lf 130853024677926) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1228942) (lf 774698303698042896) (lf 1228942) (lf 1228942)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 91268994875406) (lf 1925283) (lf 1925283)) (node (lf 3375401) (lf 8560181070686570725444) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 8264925054926368129048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 1130533258909286422) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016382146554406048989228) (lf 1044926379994693664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96216999387271) (lf 13087653934) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 12080234548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 16846225512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 9002839860469435924516) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 864790095440904244) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 1008906378532012072) (lf 35737953542185) (lf 35737953542185)) (node (lf 137453719142602) (lf 107761266884616) (lf 137453719142602) (lf 137453719142602)) (node (lf 210014640521278) (lf 140749836845104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 7822284277342989189172) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 972858889278324756) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 135253218738246) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 127557845188696) (lf 155653)) (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96716463925156082222497824) (lf 8265060178308352278580) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676901) (lf 7969732111551181389844) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 7822230218754297856024) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 138001057775648) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 107756703318048) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 105565330604086) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 2097403) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566579) (lf 108862657576996) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 12282159239) (lf 12282159239)) (node (lf 3825639449) (lf 1008911876090232872) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 130851011411976) (lf 6241820749) (lf 6241820749)) (node (lf 141304224555201) (lf 14496235568) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597575) (lf 3211591) (lf 17181818990) (lf 1597575)) (node (lf 127005338427527) (lf 8855355968876922372112) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 954868679756595264) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1153022669609173012) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 954846689524039704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1130537657895387172) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 140749836845088) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724123619464) (lf 15033720928) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 13422411848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14161600663) (lf 81372987424776) (lf 14161600663) (lf 14161600663)) (node (lf 1135041811574325428) (lf 9076843009546522525732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48930482233365) (lf 138551552344142) (lf 48930482233365) (lf 48930482233365)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 12986944728738600517664) (lf 6789140486433576091660) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 140753461166128) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 10201186328) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 137997836484616) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807456308923179341512744) (lf 828744798566613014) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 909820592747806859) (lf 878301992559493136) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62125695688749) (lf 16107044904) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 138004279394352) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436268718) (lf 140753058463776) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 83418980840614172431630340) (lf 109962102112296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 138552693194836) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287234073) (lf 6789140484234552836104) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852466233) (lf 8707691956389057855526) (lf 7852466233) (lf 7852466233))) (node (node (lf 101715094446217) (lf 95667175669776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 8855337969871575646252) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 8560262128882793775160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 7379472332187444281368) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 1130537656284774412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 747687700647411744) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 83568118751256) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446929) (lf 109962840309806) (lf 62126769446929) (lf 62126769446929)) (node (lf 1990867) (lf 1130522266879852612) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 972867685371478052) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1252013892092182534) (lf 1080971124496269356) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 1008901980485435432) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 9127198728) (lf 761931) (lf 761931)) (node (lf 141304224719069) (lf 8707908129171172032550) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53328528744465) (lf 1008885487810969616) (lf 53328528744465) (lf 53328528744465)) (node (lf 16980091053) (lf 954858784151945262) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 118756785979406) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 130855037943876) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 135254426697816) (lf 155659)) (node (lf 1026919682631049378) (lf 7084369458605781860368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208975238511067168) (lf 8265096207105371308084) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892455) (lf 8781397857995132813332) (lf 1892455) (lf 1892455))) (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674252) (lf 819738700300075032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 138005219033120) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 127550328537120) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18143082831881) (lf 13087801408) (lf 18143082831881) (lf 18143082831881)) (node (lf 101716973740181) (lf 116560447045686) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 1130533264412213352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 118758262374436) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619768341) (lf 1008911880586788928) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825541145) (lf 109956397858856) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 8560262102494514708488) (lf 15101305037) (lf 15101305037)) (node (lf 141304157438144) (lf 16509747248) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1335443) (lf 3342663) (lf 9003056061838852423768) (lf 1335443)) (node (lf 1035927981061849222) (lf 1134986279256702992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 9298113881832055013440) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047))) (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971431) (lf 9298113859841822457880) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1130504672680280102) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 140750642249760) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (node (lf 118761350283414) (lf 82472499068936) (lf 118761350283414) (lf 118761350283414)) (node (lf 974903) (lf 828753594659766310) (lf 974903) (lf 974903))) (node (node (lf 31338296188937) (lf 83572547584016) (lf 31338296188937) (lf 31338296188937)) (node (lf 516147) (lf 7084360466799689891884) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 91268860657676) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 1153029269094957112) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 138548666662936) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 16845438984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957033582820) (lf 6789149499130388987926) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887797121270329483274) (lf 1135014318145765392) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416622097) (lf 100067101294636) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 17181925424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 747687701318516772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 131954482479144) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 783720896249823272) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 8781388844198808289288) (lf 14564368585) (lf 14564368585)) (node (lf 1693418338057388088) (lf 107763280150566) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 828746454143238280) (lf 109960827043856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 9003074034455920082956) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 9076843020541638803512) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 15771984011) (lf 8855211858086892765208) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 1130504671472320532) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564993069) (lf 1044925280483049504) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 43433863553039) (lf 1335336) (lf 43433863553039) (lf 43433863553039)) (node (lf 91882494649641645356941328) (lf 123156980039726) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 48933972254741) (lf 140754334285892) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 1098968476816900132) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1252030384766599174) (lf 819750800632234030) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3825655861) (lf 864790088797028392) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 1098953083654111240) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513900345131228) (lf 882806686598234160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1297089471455625232) (lf 7084324422609508073488) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 532543) (lf 9298167915131978907694) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1153052356020912142) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 8707836088069808390212) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 134155988795496) (lf 1106053)) (node (lf 1368103) (lf 7527136352371890192400) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 7822284278442500816950) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 1098959680723877908) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189316623) (lf 864774696573861912) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 1130504672546062372) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091565) (lf 135247849455648) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175837705) (lf 13690830915) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1130538762775740532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 134151425392676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143619768329) (lf 918844288233209928) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 954875276826345512) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353229) (lf 666609713886167052) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 1071975465952673840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3375437) (lf 1153051261475323992) (lf 872488965)) (node (lf 22542605918217) (lf 10200875032) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 8855446071655795523656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 17181081620) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609030) (lf 3506559) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 855780147877691534) (lf 12080021544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601153036) (lf 1130533259983028262) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076637231) (lf 14496235552) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 131955086458956) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 74770012176392) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 1062940778772693030) (lf 7986913385) (lf 7986913385))) (node (node (lf 84628054252200188107210760) (lf 6715299469142098378768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11584834534455200006170) (lf 8264952087519248678956) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17181712604) (lf 1044912086343614476) (lf 17181712604) (lf 17181712604)) (node (lf 3522833) (lf 9002902921859335503928) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 900803493189976088) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 131957033566408) (lf 1153022669743390742) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112711552835723) (lf 89620398538776) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055115281) (lf 11543363628) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322848423038629232654) (lf 1130522266074546232) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171752) (lf 8560036937906308562980) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136283269) (lf 810742501865848876) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 900814488306286632) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 6789149491433807593480) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 118758396592166) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850651272) (lf 123154966773776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 7822239238048180518958) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1062927584633028622) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 9076897063737167347768) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 7379481339386699038744) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 82465519788054) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792233005) (lf 91262686642208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956875) (lf 13087637548) (lf 9731956875) (lf 9731956875)) (node (lf 16308936883) (lf 105565196386356) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 1130534361642156102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 7969822192339821985828) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 1080959579020197934) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 1135006070465789992) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 8560117987306438590472) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 1062950674377408560) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 8855211853688846254096) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 81367081943060) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 127556637229126) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 135255768875116) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8855301925681393827856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 8265096208204882935862) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 8560117993903508357140) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605869320014209028) (lf 3375485) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049777679) (lf 9298023787849274884120) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 1130522264732368932) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127393965) (lf 972878680487821344) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035244966473436872712) (lf 1597518) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 134702859460757) (lf 123158187999296) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577667271) (lf 78074452492296) (lf 16577667271) (lf 16577667271)) (node (lf 1135041812513980628) (lf 8707836070477622345764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945346057) (lf 1135019269370642508) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 131948912164904) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 9395503116) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1108013059601662000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1153056760107286632) (lf 1409392645)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 1130485978969063432) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584161865) (lf 9003074038853966594068) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624254603) (lf 10939924496) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 13690830888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 138001057775664) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 16375513120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 98966985670696) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104703966975552176150) (lf 16107044942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 9127067656) (lf 5973385289) (lf 5973385289)) (node (lf 7986815033) (lf 140748628820006) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280507029) (lf 7822104113566684741648) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 864785691690139692) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 107761535320076) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 130854232637496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 6420241640352802766872) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 1130493675819008012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 127553416003606) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 810737553325326360) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672337) (lf 138550008840236) (lf 62125695672337) (lf 62125695672337)) (node (lf 7718215763) (lf 1130537659237564472) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792527921200) (lf 9076545771971115532324) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7822230218758660702340) (lf 918841537910636588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 1080958476085461032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 8781397851398063046664) (lf 123709622395033) (lf 123709622395033)) (node (lf 1711436585662906428) (lf 135251071254566) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1556630) (lf 783705503087001616) (lf 1556630) (lf 1556630)) (node (lf 12953559213) (lf 8855301942174068244526) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 1153012773601722382) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 9002902928456405270596) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 8855220865286147522584) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532535098123534404) (lf 1130534358420930582) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 110016824881924623630434348) (lf 1062940778772611104) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11745239183) (lf 12080930868) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 16846258284) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 1153022670682914852) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 954870335466537012) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 1080963973643681832) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 108860778528776) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 13153894448) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1351717) (lf 7527055287578597376016) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 8265006135112823734324) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1098959680723746836) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 17181491270) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 129756868477016) (lf 286725)) (node (lf 99517413499013) (lf 7527082309176361648144) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 8855355988668131672116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 8707601874500905631764) (lf 16443547845) (lf 16443547845))) (node (node (lf 13745036271623) (lf 3482023) (lf 13745036271623) (lf 13745036271623)) (node (lf 846771849111306380) (lf 8264952076524132401176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 138001997414432) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 108856349163552) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9346855575561) (lf 13087719478) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 109963377180726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1130533263338471512) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 7969885242734605287460) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237127) (lf 1135007169977540662) (lf 1237127) (lf 1237127)) (node (lf 35737953443865) (lf 1080969471201902632) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369941) (lf 134149546344456) (lf 8389369941) (lf 8389369941)) (node (lf 141303419248833) (lf 15570108464) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1204363) (lf 3227975) (lf 17181868148) (lf 1204363)) (node (lf 819750800901554310) (lf 9298077826646756917264) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 1008911876090347584) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943850287122137102) (lf 1008889885857792024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 1130538757407031332) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 891820483057057824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731948684) (lf 15033172035) (lf 9731948684) (lf 9731948684)) (node (lf 9002839869819446395028) (lf 116561655005256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577618071) (lf 7969660047360073564168) (lf 16577618071) (lf 16577618071)) (node (lf 2023543) (lf 1153049058962374692) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1080980471888609364) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 1585320401457348640) (lf 90169349013516) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211529) (lf 140753998102576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 116558433779736) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 1130504670667014152) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404873) (lf 972859988789952534) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 16912449576) (lf 35737416622121) (lf 35737416622121)) (node (lf 990904631520952460) (lf 138004547862576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957436235950) (lf 1099008059235991584) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10182981059645284720644) (lf 112163272884264) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 90169080578056) (lf 6510288921) (lf 6510288921)) (node (lf 7047159865) (lf 9002839861568947552294) (lf 7047159865) (lf 7047159865))) (node (node (lf 119307280490633) (lf 98965710602256) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 8265060173910305767468) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 9002983986652628320312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 16845488142) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 90163174998048) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891447050372) (lf 107212584894488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 112161863598126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728659) (lf 1130531062973005892) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 1044925280483147812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1252030384833749010) (lf 1135001675037114412) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 35737953558581) (lf 1080959575597105192) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 1044909887320358920) (lf 761883) (lf 761883)) (node (lf 141304224719037) (lf 9076843010646034153510) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293657) (lf 1080943082922639376) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 1008901980485697582) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 127552879132686) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 134153572876356) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 17181638744) (lf 286739)) (node (lf 1026915284114751620) (lf 7822239221555506102288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806208974138999439392) (lf 9298167918430513791028) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7449944167) (lf 9002758786880050085908) (lf 7449944167) (lf 7449944167))) (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 8264961083723387158552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 17181925408) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823949) (lf 129749620228128) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854089) (lf 13422362691) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 1130537662458789992) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 1008913531800387648) (lf 13745439023113) (lf 13745439023113)) (node (lf 94298575369917379513745432) (lf 954873077803057192) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16980386013) (lf 1153049057083326472) (lf 16980386013) (lf 16980386013)) (node (lf 1157563658807279808) (lf 2097200) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1597587) (lf 3408201) (lf 9076843038133824847960) (lf 1597587)) (node (lf 8486322024707295297670) (lf 9298113855443775946768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971407) (lf 8855446045267516456984) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1130512369261789222) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 13288128544) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 13690847308) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254427451542) (lf 7969669054559328321544) (lf 135254427451542) (lf 135254427451542)) (node (lf 16577880247) (lf 11140464678) (lf 16577880247) (lf 16577880247))) (node (node (lf 48930482233353) (lf 684626310882066448) (lf 48930482233353) (lf 48930482233353)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 140752589652184) (lf 828739301008605196) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244301) (lf 108863999754296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 810731499300388888) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 1130522262853320712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 1044917583901753366) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797121270329483268) (lf 10939990040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446959) (lf 105564659515436) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097415308) (lf 1130511270958104632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946225) (lf 6789149506826970382372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 138549404860456) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 810742494416699432) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 9002749773083725561864) (lf 14564368537) (lf 14564368537)) (node (lf 1693417238545760312) (lf 1153029267886997542) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 112159850332176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 6715425586424339398702) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1153052355886694412) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 9003074058645175894072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 9297933715856727310360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 16845537300) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 1062939679260966944) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863536647) (lf 1597480) (lf 43433863536647) (lf 43433863536647)) (node (lf 3691421747) (lf 131953073193006) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 16845946950) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 1107975676205858852) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10268893331) (lf 819750794189783086) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 900818886352863272) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 140746615554056) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 12348489776) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516176400) (lf 7527046280379342618640) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 675621310113693716) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 1153051260133146692) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 135255500439656) (lf 1138821)) (node (lf 30239724216359) (lf 864770298527350800) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 140747420860436) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026184060967) (lf 7822284261949826400280) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258756) (lf 1130511269615927332) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057627309) (lf 17180262432) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26940249612301) (lf 13691805772) (lf 26940249612301) (lf 26940249612301)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352199) (lf 630578717843881992) (lf 14564352199) (lf 14564352199)) (node (lf 139104664461525) (lf 135250937036836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188951) (lf 1080973874818842696) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288703129) (lf 1008918473160097832) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338127) (lf 747674506507845644) (lf 6510338127) (lf 6510338127)) (node (lf 3326211) (lf 140751984590896) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 9076897081329353392216) (lf 1409359877)) (node (lf 57727112241189) (lf 94568200896536) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1080987063388209230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609028) (lf 3539327) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1071961176664260774) (lf 12214255656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1130537658029604902) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 15570108448) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 94568939094056) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 828737101985218568) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986913369) (lf 1071947978161651750) (lf 7986913369) (lf 7986913369))) (node (node (lf 84628054252200188107194376) (lf 7084234350616960499728) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 8855247897879028072492) (lf 1564861) (lf 1564861)) (node (lf 17181712600) (lf 1071933684510490636) (lf 17181712600) (lf 17181712600)) (node (lf 3195157) (lf 118759604551736) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 954846689523728408) (lf 57728185999369) (lf 57728185999369)) (node (lf 43435608825863) (lf 1130537656016338952) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925227) (lf 107762206408726) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 107212584583192) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 116559775957036) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322920488879339945998) (lf 1130531062167699512) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577312605488510992432) (lf 8707610890496253411364) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 819749701120606252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 918828887084204072) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 91268592222216) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701))) (node (node (lf 12819030159) (lf 131951059927056) (lf 12819030159) (lf 12819030159)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1071934784021987342) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1153056756886061112) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 7527055291976643887128) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 1130493676490096662) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016824881924623630630988) (lf 828753594659684384) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 96216999387275) (lf 11678277678) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 109963242962996) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 140754334302278) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662547) (lf 8560118002699601379364) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282175639) (lf 1135002774548742190) (lf 12282175639) (lf 12282175639)) (node (lf 3825655849) (lf 864791188308672552) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 8707691939896383438856) (lf 2056403) (lf 2056403)) (node (lf 210014640652382) (lf 1098979471933243440) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1368227) (lf 9297933711458680799248) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 7527136372163099492404) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 828743699054985236) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 129755660517446) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 17181802604) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 7822320286348798918672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 8855446061760190873654) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 8707691946493453205524) (lf 7986798631) (lf 7986798631))) (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 91276186993368266130636814) (lf 7822320290746845429784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296242312) (lf 1130531060825522212) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167116) (lf 1044936275599491104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035244966473436856328) (lf 14228414548) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564253847) (lf 5534689829625983565832) (lf 14564253847) (lf 14564253847)) (node (lf 1135041812513980596) (lf 1153040262869221412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846103) (lf 116553870327875) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717040857240) (lf 1080980466318344232) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800609) (lf 1062926485121400844) (lf 53332555800609) (lf 53332555800609)) (node (lf 3482023) (lf 140753058463792) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 1153056760509939822) (lf 2483134469)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 137997836353544) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161833) (lf 9003083046053221351444) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476787339) (lf 9664225296) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365801) (lf 639016) (lf 26941189365801) (lf 26941189365801)) (node (lf 121509793800333) (lf 138001997414448) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268774) (lf 16509747232) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46732801155093) (lf 107214463729704) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 16912449614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972287513) (lf 972852292208558088) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986683961) (lf 101166210285606) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462601) (lf 8264825971336519286800) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 108861046964236) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 134152767569976) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 6641602569237720039448) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 137998104920076) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 129752439291926) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 878301993096364056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 98967723868206) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933395) (lf 1130538758749208632) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107241) (lf 1153012775078117412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 94568939372588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 819750793317302312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627771322520) (lf 9002758780282980319240) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1711436585126035516) (lf 17181229094) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1556622) (lf 819734300642836496) (lf 1556622) (lf 1556622)) (node (lf 16980123837) (lf 7822320302841473335342) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 9529851918) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 118760409858116) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 9297942723055982067736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101460469257547055112) (lf 137999715434528) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824881924623227781164) (lf 1071947978161569824) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11745222795) (lf 12080144436) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 16846274670) (lf 121510599237781) (lf 121510599237781)) (node (lf 16309182643) (lf 7305793448880598712356) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 864791194952532022) (lf 12282175639) (lf 12282175639)) (node (lf 4362543157) (lf 900825483422728232) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 118756383326216) (lf 6510321749) (lf 6510321749)) (node (lf 1720439936224313406) (lf 140750642249776) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 29140078370853) (lf 8264925050528321617936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564847) (lf 9298023803242437673012) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 140747420729364) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 8560262136579375169606) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p32852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x592289c4e10a25475e2fd8650a3ab07cc8e747d383e60a5410d80f10fa6474e44687b0a3a307cc11f821b141602628e7c61500d608728e6c1f3025e0644197821d239705a43ea91c990f61eea8e3c49501690cae03e8464864f0cac1dc8326a38b162c2d850cd810643328e1c1790a5d47068e08bff07b22eb28e0c3d3079e0f445dc51bf809202b400f80e2a37b46ec6fb81a91d3946ee0d381b31bf539ce7658e73060a37fa8dcc1f500a6082a8dbc38d07122a0a392c13102ad1c862c585570b611aa639285c90e411a9635485c70d4946d62c787810b691f9644387e4985b1c2c3868c2ca3671e2c2db51b184be0a928d7c60b042546b605c80dea3571bd4303871ea3531b2437451a7876e077a8d2c58f0f15468e1a58345079546861fd8358a33f171c360519d8362069470c519b8a72291a8ccc0cb1665465e40488709f7f3efc80a90050e8a3ee27dfcfbf20161d0c7db4fbf8e8e1d047df51958dea42a28c9c13102b945de8bb8d93022e377a8c8c0b901c5463e3a8878ca31b1bd4391518b9f123e2c3668f86a3131a743c44137826e15ea8c3c633045d46161fb90e2a30710a42c5858d08a546061fc841aa2ff0cec45887ff912a1ffa8bec5c50d8145ee144829104ca03828bcc73306ae14b288dd11b03d2079451f5177822204246d85175817203828b9c1f904ca00c28b8c6230d7d45be198821ca2db0fdc20a50378046178222cc42308b13f2681b87430e823f2281bcfd50e8e40da8b5c42300de116a445c87b111545a617883caa233070488c51678e721cdc7e2516580b205628b1c1f70c5e17828b0c1f3032a0cdc049915f843a282e83387a49413457c50587091411457e385870d145d457627e91488f8f025c3e3889b0f4d1fbe44687eea2b7191410d9159a0ce21a28abc8990fd5454e8a29153012d4556411915391321e928a8cd01229f1cd4681514d84c60ad2638ccdd05fe31c28a5c4f31146212e44a884aa29310a42489147809e114237dc5e10ea61bec2bd51458846208c22d5143891e192a8a0c6230c99227e1f584068f37227c3cd88570b49224e451874b0f3b1e74449513f8b061d6289ec421086d44ee44c8822a27344e489d8e7b046239b289dc249047a399289cce671d1a08dc73a420183e2080289bc073015d44d64d7838b13c144ce08981191b6137c60d08195035a37c2361c2b50d8544c6311864aa25f07dc31785e1004a08b237bc7530dee15ea896cd9d0216374a895c71b0ee144a6098815881d305e40f040e581ca005c074506d87fa41b288fd11f0b49449e2c8843d098d43fe1f590fea24b1c5c38985e0a2470f6433a875ea243169c88fc40b223b217442f88128a6f15fc29b85a0a23729240f18b1c8ee716543b9441f8d5e40920b0c7510ee21dcc37a86010bc1056e0ad801902c110760fa804d0c120c6410840b7883e0edc20e40b5816e005405a511980e602d288bc059089944562d391138efa44468288854a21f21643dec8950f7944362fe844aa21707dc1a6822ca21317ac10051078c5208b2882c2f90795440e178835aa20301640ae50ff87a6102a87ed0fd1f6e3ee439d8fc0a1fb43f4802873f202d43f63a3873d201943ee270857aa1f3180c25e8452a1ef098c14350f58c16016c22750f390a6207a878c89b0f8d43be31390ec8f9b13b454f47998f321f32876c42b08c943a63168635056d418e21590e89087418c42150eb8cb61afa874c63508c9439e319822ca1cb07dc11741518296054401850e384c60aea870c5910a1d437e86585a6a1bb07dc31a822ea1b7138428a47af911a1eba86cc3df083520fe456883e90eb223443a50d78dea1c7286ac58d098d434e2c783e321a31d443b950cf9136206a866c63504591e7e3cf88428fc322843f050cba0a6215a864c81f10a61f2a863c595099943161ee9092a18705e40e950c19036226c43550bf8c7e3e6a85ec70b07ae1d7285dc63f03fe3b9a85cc63f0116359a85bc65b0d4142d645586d8a167098c15b50b18b8a1cca32ac63f1575194e32985c50ca942be31f90a6a15b17442eb86bea15717142e386bea0b7166c82d50a98c561cca853c6af213e429636d88ab915622b443f50a3811634d2442c79f11094286828889ca13f166c3bbc6af0eed42761ee8414a1370e5c826509986fe101a84bc1f903f60f2a84ad0910811424e131828ca123410c3be50478d5e411a847c4a70af542363a883e50d3a1dd2845c63f0db51e8e3d187fb067542268388408a10f41c42035085873a3a0a841c10103bd04de09b81dc8fef22843fb5081885a10bc2bd507f81ba081c147507d861641ca83dd0550db941e60408464a0ef0bc4839507587a62cb2839c26307c20f2a838d053101941be52081e3139941b60bb81dca0d7181c22850698f8a419e44c87ce8d8f1dec821840c8d8b1b142e786c6902b22dc20387a18f422052832c6b10e5a1de2431c6af0b361cb43bb47958f2a218c2e15063910e22ca830c77d20bf0a9482ec8b30fd3221c3f4505b8d5e1df23f3c8ad0fcd41660988030a0af138428850559102414e450889ea0a322b4455504f8aca135a826c3db0829412e1f08288a093170c434889910c5411e1f6859b0efa41162059043915622b4405440f8b2e169a206c40f074a1032820c2cf0d661b6a2d5c4a5098916a62d585610b51) (ReplayFast.packedGroup 6 0x14142f68f00a4db0c5418683caa4d7485c04ec1f3013949a632c867aa4cf0c6c0ad52618c9a194c2fe8498a4bf04bc0b4516fa2de3c5a1a1c34307954976211833723ba490c90bd2171055495e6ec9251821a39aa336c4c1089d12fe25f866ca49f17f492745238a4615ea923c62108460cb48fad1f3248516f62788f14890b046473540119e1e00442de925d0b7a178c0fb8629045a1934328832d23ea3c5c8c68ef32216392c2428f010bde480e2838f10890b123c2428f0d24523c128fac62903ee497c2de45ed8be63c522dec5bd24a217b28b7c73f1de5454e1a98355079517b62dc8f0500c617b48a95155a1d63c4a8a9c5bd0bc645522decf110bde3c0421485bd0c4e491a2dec5bd1e0917b63129153240516f60318f110bde3c042f68f150bc645bc78685bd240200022dec5bd0b7247d28b7c429010a123c280845100aa04ac4e640119e1e45bc0085229833a187492b516fa45245bc314925ca4a707dc1165229a4ba494c914926724ca3c0478686271e2207dc116809b065a3bcc88592611c95499e9328f0100763c349338ed100c208fc77986611036226c3d392010129499e31381f724bf497c11652658c4e1214931c5fd0ca149860ce805f084200ec04a87a70f4a226c44c881b0f7247e421b843902d23c5425784e909da04b46d38e0300a20c6c0af525f869e46347795229a452494e782918d1de6494c92eced124b708ec771525780c6108c22d88231052226443d87a50f76495a92cc1a11cd5494e031842303ee18a4885822d1c960cb41a78f1723ba208c414889910f61e943dd92531e1a067492bc09524ab00140b4525380c648d48f38094a31b094477140119e1e00448c692518c4e45be2fc9154813b187c8b7409b8e7e3c5a000c09b00020272927c4850c9549361a7822ca467108401d8438a44f1b7c875518d9e1e46340085225818e04aa8c9c42924654636782806323263b440f98621249a490c10d832d244e48d490186251e321b94912918ca44f018c9138096a49b018c925c42323e5464e2fc862922ab141c3264617a3f61a7a2e0c6f50ec61c72283c6e51e3100467878f1122aa48a478680111da2018430b8ef30a0e1e9c44d881b0b8243bc2428f01084200ec21c843723f213b433084e9095e3c547018f171b4e0c6c19b80511c9606ec8c9518d9e261ca614b8ee28cc3108433045078856326c04d8097035200cc01d80351c063c0424285fd08a2113c27085070cdb12e42bd45c180c207cc3d387a91136214c40d87d7043a170430f8f1721de12147808661807610e48fc84ed231a3c5418d8e028c2f48a478680610366026c3d488530fae018439f8f191e2e185c19785291c95185e0f9821d0432186c1498f130dc61b12008cf1124523c3431381f70cc23bcc8858e4b045a08ac02f819d065a0d3c149809b1e2e1e9c3d487a51136214c44c886510361fc43dc81690022003c00286270e6e3c5478c85fb23ae19342428ee30d961b8c78082e71e2610dc33686170e5119860fb86612199492613583caa48f1214232518d807610e48fc84e91e2a17ec8c64661865a48a478681b303ee189c215873f0e8a3c6478b8f1506ae0d4c1aa85fb0dea392c2f0805f01361e9444c87b902d21bd464d812f1c061424291857b0cc20f2c18e87670e3d142628487650e3949160f9861f066e0872914c6270856122423247298e52170a8aacf0f1e0a45547878063246a025c3d488530fae48a419692431da218a492286191e263c6437190ab0c9949160318f0f22a748d48a9523380b248ca911c5c30dc6488a921c1f30c420872914c063246a025c3d58809105a108c8ee92291e2d4906314910aa47f13a428184391e0148f62018e6aa4533c64914923b0c323c4c37190aca477108c22d5235806600ec01b9234a473188c36452378136025c0c78033007648d67018f010a0610a42fe9233891e11428afc1f303360cbc8af809aa45706b473551559e0a018c786922b1de648cc76881f70c52442c1168e4b069e067478b809b22aa4882919cf0d1e0a018c9009227013548c6789922f8dc63c62916c295043548ae031842303661cfc3a2809b1e323c5c78a87ab0c4a17ec404882d08b6186478986e30c9948a621190a91e26186422d52278c42108c8fa52039e0a3c340318f172442208c44c87a52405489631081f3084642a42eb86c108b60a4c41592170435488e32c8f12a443108c8ee521f802a0094303850108a148768678824a437202441652198a0a0c6c0ae521790a61f5a90ac18b038a380c909c12f23c1484623584210c8a1b2c3668f1323e6483e0f9821d23ca086c1968f170526483631590a90bae1b02905c03b086d48262eb86c8a40f146c2bd4009a27621a2003c07f1da20204782862100f23764000800700120a54902c21b23e747cc3ec5203813648060d78e6aa3ff39ac08c8ee2a3fb0a5c10d51fb8bae1c728fcc4210be613ac21c51f7813647d63d591f3901220b422d4145860605128a3c42b090e451a8f8c08320c547be2a791ed89c214ba8f5c42100da11ac8ee91df02d147a63038501229141ae214906aa3cf065473551e5866e47528f1c7470e823bcc18d8f14806b00e401a8da6a3c3108c22d816523bf472441451dd8c3a116a8edc1c106c301cc059435f86be0efc1b05191809204848c851d980ca)) (q (ReplayFast.packedGroup 6 0x12542498a0703723bcc7868f011c0647fc768862100de13b4022842308b6209444d881b0fe610e2503cef31e0a49d472591f9092a01b40c5842324f63b443108a06a4f73bcc7258f051e1a18a494291f9865a0cbc8fc47f38bc61fca93ac1051cd602c402492751b4d49e60248da71cd649d608b8ee2801f00446a38f0f001e488e2158627091a119290ec1f7219948560dc80b2a3f33b44883c1f7220d26e602580ac905303dc01842e987ba0a1a007cf050022351c78782e9001e062c4148e4b24823b444dc849509263c3478091f9015a012c90a8e02a3f31884037818b0846029c73581a51c06116c412889b103648746d3804123f23c5418d8724a43b01bc0908ee31bb20a5493c49b99052392c0c589b8a42b069473549b9a4823b4432980b51dc602cc0248da7009e3c04019862100de108c22d882511361eb409380fd15762b9414b82bf1e2649d406748299052125478681991cd520a60c580b300961ec67018147831a39aa007cf0f0022351c1748f05001e12542498f0d1e02051c0a181bf015a012c0248e031b4e13b44de851309c217ec28785910a5626e431284af240619320a1cf0d0022351c78284231c9601b490a862108b6209444d87b7028602b4019804b24f6380a0a1c42300da116c412889b0f6e0714701812f008a050a0a3cf0f0022351c78282e9001e124c78084951e1a02ac91188291dc64904768862100de369c02084230f620e7c17e814706363c5422d921d23f1051e310806f1b4e010421181471c051ec603783510f623c5c14b92211e26209444d881b23f23c5478c85fb0dc64502414cf0f0022351c78282e9001e124c78092231b4e010405380ab092a3c342118e4b00da4854310845b104a20a444d887b10361edc3dd91f91e2a4a1c701831b073e0cb40b4812d02ad4a1e020927b825e050e2768142a42b3c3c76881f70c524852911cf0505d2003c055849502423b8c6ec806924463b44310829501e2392c93cc7b10742486e1fc81de828f13b422d882511361edc0a347b18c4207cc1968351043e3c5c3ec921b244103c6034842308b64784413800d111a1ec4078522383ee18a48859215845a0d3c298400f939a003c72581bf1481278e13b8f10801f003c768862100de278c6d38a410846072c0e280a51e1a380c097803d08b6209444d87b7028613a427784ed1e2a3c042fd916f885211424f1c049242a02ca007c653084607dc314910b045a19448eb8e4b065a0d3c2f185f91e2a01b478b8f110de618748ee88251052226c43d88650f7605a400792231e310ba677982e913c645ba93ac4af23a71b7c788516f831602cc0258e03034639aa4f1c4951e1a06c473548d7813a14262908f1685d33bcc17485e30a1212542498f0d1e021fce2f787f31e2103ce07991d3104d1fce39f8f191e2e1b945bc45099de6194431486251da23c5c19889e30a110ba677987f305d2392c8b792751da2235c77182391381235e782916f24ea3b442498f01092a3c346d384230156235c7714b798c4a193246bc23911ae23543a2873f1e323c5478b85fb0dea18945bc864d0bc2207c36586e50cae214c788887704ee12bc33d5275892a3c348ffc1f70c524a24116516fa2de3b444f1d28724f2278c0528a54a2df07dc314822d0ca20d5c2fd8f1722a71ce478a4b79808210dc21c84af09d2170478842e99de63c14211806d05d23b443108a15865e281e22d882b10a61f5c94392428137189404d45099cd63b447798ee30472100c5bc927516fd0ba6782806d0fe6369c779842303ee18a4939822d04563c0419682e9092a3c348ff8e03009649ec8a980ad1e1a0fec3148e6b1dc6100c7808da707061d1439f8f151e2e3c642fd86f50a1219343728f11099e12bc50a909b140d454e782842324e63c04196806d092a3c348ff8e030096369c02080ab024e108c196806d23fe380c64d82ab05623c4c30c916f08b6454c4128829113621ec40d87bb087247e40b484e91e2a04b418e815ca4f7125478692731e0218a46d387450e7e3c5478b8f190bf61bd4284864d0dca3b8c78884cf04ee12bc5ab826305150ba69398f01008218a40fb822b0526108c32986510d9617e478884af086e207c42987f11dc609dc91e82e88fe73bcc78287f324f63b44943c2391dc549ee77981f70c5208b493d84951e1a4a1c725928986ae026a943cf0524f61254786862903ee08b41968ef3250b01b421187451e2a3c642fd864d0dc63c4c30c845b105221ec3dd816aa4f718a40fb822b045a0fec0248ef30162194409085fb1e2a49ec725835725071ce478b527b82c607623f9c0491de61fcc76881f300de188493d8e4b1cd649e424a8f0d0e7e1d1478b8f191e2a18942fd864d0d961b8c7718f1308060a5c940c21b05d6455e8ab87cea4f3476c93c8f0d1e2e1d1431291d71e2949fe8548f12a4fb0eec15a527b9da218840378ef3084647d619791f4a4eb0fd41ac83b908291fce02481f70c5208b43f98e4b06ae3c5c93c849524e949e68ed92758e7e3c323f9c62903ee08b411583fb052601b47359275092a3c343a28f150bf61934771840308461b2c17587f3101220b422d92778c3248c293ac16313c604840ec52738c5249c62499262a3ff0114276812f087205a440c88990f7100468ff8010a4df0cbc10e466d8852015433645ed8a06) (ReplayFast.packedGroup 6 0x115c735864b0806068c2e88623071e3c4c39c82fd052e3c6478a871f05d61d8c3678f10801b02bc0248da71cd6100c0d1811703d5001600780f11a8e3b447798ee30472188403784230002119c7878e4b065e00443e887cf0faa226c44c887b10361edc40187bb06a6178c2fe85fb0bf23c0478a8f11000a380c0a181050b7237643e9800d02d916e60908e6b1b4e065c2018041095e0e3c386843a800b17ec78a85fd1e02064404a804500090d4e0078ed100de3bcc77182391c9600443ea887b0f761f3c44c87eb0fb2202441680f11a8e1884211800108ce3c3c1a9835f239a117470181c70096050c08285b91bb20a54268850722623c4a2dcc32f0002119c78784570c9639ac2e985d50c46065c7898169052e04b44148a7086a7003c768806f1de63b8c11c8e4b00221f3c44c87eb0002119c78786250c960d4c6ec82950a0e044473545078d9648f417543539c963bcc00780f11a8e00042338f0f1da23b8c037823900221f3c44c87eb0c4a192c22b814306a5115e3658239020a04847358da708060bac176829704ee474c7894353801e3b440378ef31dc608e47258621239a380a078ced11de63b8c11c806f0002119c787846d1e02194c21485fd0d96194431186251e263c5c14b809d0f9e22643f580f108a248f402a82eb022a369a007cef30002119c78781f70c5208bc786800f00c601b403484571a8e392c6ec91db0ca208ac8eb804b00923b8c2fc82ab1e2a380c1938da71e220a2c1818277176108be0008f0f08e211a46a392731e01003e7798f0f045e003c787862903ee08ac11683fb03b1003e7878ef3001e08be2908f17045e17ec8a9422f9e1e18a400084670ca105962819192828b22b440283b481e303c4779400f9e1e18a4779800108ce003c78b91d722a503c62809152801f3b8c787862903ee3bcc0008467001e49cc328822b045a475c78085f905560d4c78a8f1101e2012c0248e03064e369c1458095060612bc13b8baf1766164426740f19e1e17e47888f150b963b8c779800108ce02c4059812101ee071c6d3828b0062380c19382770272025418184e31765003e7258f0f0c5207dc779800108ce351c236923504a2066c78084290bfa450c365848501261e9c3d487a51136214c44c87b70fe21ee40078451232601546d380f1065a08bc149850713c60b9a078ce4b1c0604bc7798d47033605a2007c4e90a0614047018f15000b04bc0a240019e1e003c00285bd00fa376403b8d470102392c0418ed100ba3b8c2f68f0d033a08ec08780f100020cdc3d387a91e2e226c429881b0fae05942dc861b0cc23c4c780922f061917b6771823b021e48dc3d488530fae059430f851d1e2d16f604080770106351c02e807d1bb23b44779823f1c96066c19780f11dc50c36313924e81e307cc08782950002282c10c4005801e3c3c782800500ea3b440388dd91dc60a5431080731c9601747358111061a3c340cc80f0861b3b8c6ec8e4b052a18840f984952496087c19683371e2e043631286510b921cca003c5ed22923c02002cf0f001e351c0028ed11e0a188408680071dc50ab61f08328800f01e46ec805d0476043c0b287cf11321e94003809682cb07cc11d922c821b351c72591e7000a3c1476886210846017422d882311321e947718d47047603ce2428000812b17f42fd85bd1e0100166a3800500ba008c03f807b021a01fc72587f31e1a01ec6ec80050c523c1402e802324a2067464d809502ca000c7018a15073e0e84114830d062a0fdc14983cb055a3c4c26880f308b12856196834f24523c5a3f9c07f1c96479c002923500f6376403f8e4b0c523c1402e802324a202562118c9b012a1eac404882d23ba116478b8f13069e0e7c1d0822907b60fdc15683cb061a0594701410d9bb2392c3148d471e0a043493092511c96351c6ec810d1e1a062c31487f3065a08a4149927701e11fce72592291e2e0d3c11483ff03b1059601b8164821b062c91a81c91cd6380c0868165825e059404a40059e0a001403a8ed10c423bcc0398e4b0846017450a40059de63c1402e8d470fe6463478681b3000a3b4411f91f51c9601e46ec92511e0a18846a3842300ba47da002cd4700f637649288f051a8e1fcc8c68f0d00fe392c77981b300ba47e400291e10c3247428fccf051a8e1fcc8c68f0d00f6376477981b300ba02543d58809105a11648e8cf130c5248bc930518d9de601748e8807f00f23b446ec9235245618848c651d1a46a3bcc02e8e4b23f2474476851f9833647e28e8cef31c96066c91a842300ba0054010807b1bb239ac08680950f4e474444d881b02b217b491f44598c32134422c51d19c0604bc02e81658f4a22643dc81648fe705f43f9518da3a20a5477147f39a8e3c1472587f3231947d621191f4a31b3c147798d47231a392c02e8d4722be3b4403d8e6b1dc604a420189e123ff0fe40ec47f38fe6074a8fac23f23e91fce0c58ef300ba48d43f98ed123f308fc04c8a0b0021457e11f862122bd47d631091f48fe701ec92b4011865e490a007cf0f0022351c911800e8287071c02580ae801f003c08280111a8e47e478780111a8e003c3f98105031606fc0e591ff0162124c0a151ff8022351c787800f0fe606fc0e5818b020a013c0a1c1431e011fce08287f323f349e40564a078dea1cca3f9cf0524ea))) (q (q (ReplayFast.packedGroup 6 0x18042e040359a8e024c24280f31c96000401a8f050b7314a43d240f38002095401a8f050f4e3b442dc847b033a03cc000861503e609543d488530fae475410d91e5065a0a5c78b8f130e82465478a47f38f4a00023f8c0010e82281c78a445188a2000201ac00108f6108c309806308b6480401a47d383ee1fca3d3c00103ee43341a787a58e763c5a242c001012611463a38ef2871f07cc8fe4093890a3c346a38001071e119c23c8f010f4e147428f8f171c96479c2dc842b08a2380c01b812f1cd600043088255023245840498ed10f4a07dc8668899065a1ee63dc816888a30004281805908a2181c40f47a780021214786861f1de5120e3a18f14871f12147868d47000209542418e03006e1f4c77985b90a3a147c78b8e4b031e04bc04c87a90f4a0e3c4298899128a1f5c3dc91e502d23b4419690cc8b73018440281f71da10e3e3d387ab1136202440d8871071d120e2428f0d1a8e1fc4779851f1c96479c28f8e4b00be000428e8f170c22072412a8a550e6a120c2a68f151e323c0418d85e90b721aa432287630da63c4240fc7351e290e3e000825509060e3c78084ad084217a4905480580c2017c7688e4b0fe70d3486647f1890a1f4e78680010c3f147430f45078bd2183c3688644890b3c346a38f0500c600042398613084609543e987f11da21214779845b1056208c01a885311321f5c3d29243065a0e7c8f38e4b0a423c5c39a8f150636380c01b8506890b1fc47688d471e0a018c00084730c26108c12a84851c96148478b926b08b51216031800108e612148af47f19e0a1f4c6a38063000211cc309842304aa07dc3f98ef308b620ac42987f1100a392c03f834d045a0e84113862f08020a4c2428f130da20baa402c0011e0a184c2118d4708e6018c22d91e70069200e319924c8fe73c146a38063000211cc309842308b648ac01a47d39a8e018c00084730c26108c0c5803508b51ca600086618c2648ea30fc73d1e2d17b600086cb0da61b448aa8f108b7b016489445b98076000412a886f10a61ea4283c485012d0e3e00084831e0217a423386110c8a1cd436586d30da23c6478a8f111e260d4e300865b061b1d8c34f416d8f56465c3224035800211cc12a882311321e94079400d8da61912002c12f032605a2000cf0f000a189c215800108ce00341c78d4680230714008400d801a496c78780050c4e10ac0008467006a16e20a1ca0b012500d60b6800d00c23c3c002842b0002119c64d83371e2e0d4c7868477033a3c042fe830d0d963b8c0a1801500fa11442278dd90b22043c14a8523097212dc6d380351e22024c13b87a905ce214c3f8421988ce43b20b6cee31e1e0014313842b0002119c10c8f1702da3c3428385b9a0f2392a283c00d03e6018430f821d0faa21ec3dd87cf11321e94283416d801a07cc03082191e2e187c10e80050a3e392c8f38f0f246a1f3c44c87a5001a01840b64219800a003403081f30a52392c1a98f0d028601f46ec829504321f3c3ea889910f61e943dd800d00c2141e002819d028601f46ec810f24aa024a006cf0f000a189c215800108ce003476844ff80d64732232c62708af10ac1c7c07708c90d4e28e800482870014000846721de3c3a006c08308c90016002805d1e0a108c78781431a8e01cc03a80711c963b446ec81f30c420d4c31186251e263c5c14e84d1066e00321a9cee30286351c78780011e0a119c32885f91e22194c00280711bb201d4768805d24620a54310842309a20d4c43c888d104e11721a9c4d10cb21b3c35c4143800a017478280011e1e11c42368f0d1e0248d40078e030286183431486230c4a3b447898f1703e63b8c11d82970136086c72587cf00f222646ec87a5021e0d4a0a1c1431e090d4e92c8092845f226c439416d890a024a006c21f242e1172002cf050002119c7878005001a3c342388469045e351c7808ed1009e49c40f9806f0c4202cc3118625031606fc0e28f131e2e392c701812f066e05a43dd887b0faa1ca410f400d884600042338f0f1dc605b40e58653012a02cc3658e03009e01247808da7001a183431486230c4a3b447898f1703e60a5c037872d043e1f4444d887324060cbe13b85ef095e49a2006c00108ce3c3c32986cb0ca2178c2fc8f1104ee12bc006881f10a621dc33d8659246105b677180011e1e351c031846d246a3c040078e0302da183431486231da23c4c0f9823b052e086c3e788990f4a39ac08c81a10125026e031818f025e026a0b6cd4702873c3c000846708da050a0b2d15705cd026e19b91cb2485001678280051de63c34787809b0002119c7878f0d08d2050e9318f0081e307cc9404005800a3c1204ac1c70023012c059400f8bfa0592006c5fd1e02178c04a804508750016787800d0bf63c540028ef30a424a0a006c00f01e2351c00281c11da23bcc77182390c4201bc0f984230002119c787800d1bb20a5410d87d90f9e202444c882d0fd60044283864b0c463c4c04ec4d108b90046082810b015e01246d3400d801e03c46a3800503823b447798ee3047200042338f0f19360034098804b028600443e788990fd6115c32585d30baa00c4060920709fe3c642d6855e802301bc46b400d801e03c46a3800503823b447798ee3047201bc00084671e1e380c2908f17066202743e788990f821fac401800d020a) (ReplayFast.packedGroup 6 0x1f5443d87bb02d204b40978e030096486440f409d80023bcc4248e4b1da23bcc000806b0c3e0012003c451006a001400081410a3a3c5c308809d1e26001c7688ee3026308f4395409d891601dc006c62d21d9001e245807720c5001601a80011e0a001c002846f08d63c3478091e90a1100160038f05006a000422d8ef3000a3c3439d87411e2e3c541aa83510dea027476840059dc6001c22d8ef30262380c0a080011e0a184c211803508ba3c5c39a8f191e2a47a47808045000a3b4411e872b228a3c4c44c881910d210dc0068645095a3c443658352845b196c34f4005800e116c77981311c0600d400087351e2a47a478080451e320504039800503163c142118c9b03ee0bac1a6882507420e7c113822d11361044209830f0ba2174c2e285cf10360f2c21c843704d213a4256871d09561d94903445d8a42001a22dc007001300043a388291e19001e0028e4b0f623b8c01a804b1c9600140c58f050002326c003846708de11ac321863b0c7a3c34780842923d2140c78a9149089a157c3a187350b8a171c30184ad0b1a3bcc78b8f1106aa1464768857b1cd612e422e8da6800f392c782800100123b4411e925d1e2e116c2f185e70bd2001c78a8f011e1a142c37a91e30e45116e7828001047a497478b86130846116c415885310de1ea2004c035000a062c00080091de60d5478b87350e763c54786866d8a0a499a004c0011e0a184c3a38f0d05d600240a080010e861cf41868f151e2e3c6478885050125199e056804f092d1986301866c8b830fec83b42eb800219847824141806a00042f385e91e2a47a478040059e0a00d400080051e1a11bc3a3873b0e823bcc78b8f1506aa1bd4768809d1416491a002c0051e0a00d40008c9b038e001c175846708d6190c31e8f01085247a42819149222e3c542af85c50b8e180c25681410b1a1d0c39a8f111c963bcc78b85190af639ac25c8da706aa3b44771845d8002184c2118277022e17043e887d90f9e226c404889910e620b43f5867b08ba0b9c35a82930d923c4a2e0c00123aa0cb4438435580ea199a175c005000e3c141758ed106aa3bcc0988e4b0b823c5c37e889910d23b8c3d4c0010c2608f439586451e261b2c315920f0f721ca640487d88dfb00043099144801b08f400645c18002282c92e4131806a071c02580010262486428443558002184c211873d04823c5c2908e4b23e61ea2175c035000a071c0258f05000201d41758e4b06aa3bcc33380951e2e124439a8f011e2a141418d839f02ba0cb409691ea86ab001400380011e0a184c3a1873d1e2a3c5c78c85050e5220ac429886f01263c44771830d84a60032175c001111a20a47794141809644a201ec3410795001e01a80010bc617a4003400580023c14701835510063b4401e846f0e761d0478b8f150dea0274000846f0c26108c19683511c9600148ef845a813b00048548f131dc607cc3098423047a0a5c902403d90063b441aa8f0500023c34186846708d63c04321863d1dc6000401a91e91e2a3c6439a8f171c061484725812f007a0cb42e0403d8002184c43887d10fb21f3c3ea889b1012226443d87b7105a1fac3dd88651c0604bc01a81cb0002184c4f1810505d610041ce82fd0dfa3c4c04e8dd90242369c01e8140813b108c04e46fda3d242a42e486fd22920ca42a583e30f19278e01a804f039602bc03891d91bb121c60f9821b10cb0a4c14b8f130faf18ac90490a88b83472c8ea430d806a0d5478681cb10063b4470180011e0a0c3472585c11e2a3b8c11e8a5509223c04278854d14ad17060008a0b0b823b8a3dcc0010c2617b643885ec8b83497478b812f0002184c01a91e90dea3c042f480450b820cb493f872b83e6278a2e0c0010bd2497478b8613084647543dc87d12422226c788881b0c023c6421c84e90b810c367868001061a142678a87350a110c3670180351e1a235c7808045000207cc309842308b62094415889b10a6219440d87d710de2854505803511ae3c042908f170e560c3250ac0012486282e11e8ee293c70a5c368915a928b4564322430d861a3c623dcc86911321ee246bc04f0922476a401c355000200d403a86671e2e200c01a835500ea3c1400081cb11ae119c23580b3009e3c0246bc3551c0600047828613111a484c725488d800200d403a86671e2e1cd478a81cb03ee3c1464d834d044e08b41cf83a10c5e0f6c18783f71e260f2c1558dd909a21cb454648798182040a1aac35508a121263a38f0c8907166488a43559de60004782803506aa11ac78091e909050d56779800106aa392c414c73d0a11209e056801702050d5e0fb835721cd0d567798e031e0a00d44138ed100ea0d52413c0010482209a1aacef300023b8c1298a351c063bcc0008ee304a6209c768873d1e2e15540008ef31dc6094c735840316fe07dc319822d06aa153c3a1841521363c541ef86a8904f00043098423006a49743d487431e2e1f443ec8f15113620248f4881b10e23c042f48045242210e478884e901263c622f6c5ed0c89208e0fb834f0c6608a2401c73b1e19199e0fb88028caf2284424445188a23c32186c001084217a421b85c30c8a12b432b86cb0cce3c44300830c900b108421c421d83e608723d4c1f30c2a49ba3d3c3e307951216365878a81e701fc0fb8357230d00d601a8ee28127)) (q (ReplayFast.packedGroup 6 0x16828fec72d235e46328fcd18d0e1222bc829913ea3ef0de4396918d0e1215048d751f5842e2aea8afc07122bd47ce34b91eb81b60a328f3c587217942d685a877ca3cb0f7c8ca51e387fe461a8f0c59b23bf128c8e851dd8d6e1df28ecc5cf0c95475645791d3a0a642f28e3d1c716792e765ce86b716cd47463be884309ad473e19491cd878a0a228e5c5870e121d7281fc72d207d471e35b8aeea37742843ae51af8e96465e3ce88b0a32b0fdc20d51938b3646361f8872d0ef5461e07e81dea2f3152c2d9516781fa0aea8b0c79d1145457e02680b2a2b719d45a551598c62115a8abc7270ef51e963d288a6a2ab182410651538f3a1d3a8a2c44f0af5450e143913784ce1a7a898c5110a1a44ae02c87dea22f180438f85d70d3d41361fa83912099445602b820aa21b17fc106510b8bee00fa884c5ff21f3013410750f5848a00fa82cc07920b11e9e391871d05e21e9a873c0b902550ac60c482b0a1cb01f4006482d89e220b24efc03708ee277a86ec053041d3c563058f149e27015c78950cd802a084237cc3cb0df20bea84ec07f221542360108156a107015c304831f042141e602a844ca0ef17ac01f50638c16016c225416d8c2611cc01c85eb02d93c662eb85c70e453c5e2f5860f0da2278c01f4f1580b645ba0b6c16d012d145e28b857a9137016c44d450b80b2142a1c7c61b071d3c4e2ff8f11862e0842787c08121dd3c362fb913c9e0b129421c4f0185e20d7277bc5fd091e1942779c63504553b8e0e091369da344f48608644807f00fc13982009cd7125402691da9c9718241084e038b8a43b26ecc3e12125369e06d84c89a8f054c82b417382e604e264dc17122e52ec603981bf0165285602680751135282e2ff820e93c743c443586448f3320843cc820293bf13b440248178c46205a456c04d028d22862fb82012192201244dc6290bfe2266929822b0422170410748958c160842446c3dd082a0f0414648878c16083a43dc073037e02b2439c04d041521c603b848d016121be03b922290d3013c24980b0899f1854121821a899313242b884ce90cf1a5c37442b1856218bc872441787ea105a432c5a50c3e215a42fc2f106412176319822a90a709ac2f04851827200c23b3c7670d51213e2e7869e909342ac8a048458c46489a41ec5f90c9920ee2e083a0906f162c28748338b1a1312418c049024d20b62f9880490570a5410d48298bfa0a2a40fc0750165206e3128650902f1b8c325480980ea02c23dfc7bf1dee3b3c11e8ee0900f15d426348038b1a16c2400c2db208d142e285906a8ff7129c06247f98fe217a4022886b219e20123f9c067052a185410d47f18bd219123efc60305151f763e786528fb31b8c32947cf8f0e02da3dfc7bf1dce08e476a47bf8482094c76645e58c6645e2098c61502610c362f2830c865f1b3c19747bb8e6a459a0f8c1f122111ee60d691ba8f6f1d4489547b58bfa450a102c1f10409080e0f88202886b108421a443b884210ea10fc1f3043d086e0f9821a8f670ffc84147b1902e20023d6c8170f691eae42f885c8f53217c42247a590be20f23cbc85f0f7d004e40480128eeb20243d5477390a620aa3b8c88710751dbe44388328edb221c3ef472b910e1eca380c89510611bf644a87f88d6b22543ee461f9142187a1dac8a1076919b645088368adb22b42b64663915a1fea31dc89b0f59170e43385c28adb213c2b6461f90a215b21dac8070769004e3cb801288b301a422c45ed8a9647122dcc1cb238d14660379242865710ac195450983ea46ba255c7510ee5122e214911688bb0fdc84e445b885243e2229c429221911463a9870084df07e4137422b83ee08aa114c1f70451113e21684aa842707d4109421183ea0842106c1f50419083e0fa820e844f07dc113444d88521132225c42908a510e63aa8662886f1d443b843578ea21dba1a9c7510ed90bee0fd82fa841707d410542eb8ea21dd2145c429089d0866214844a813b01fc1ab403580fe4902004c08321b9001e21490f4800b16548464001800200d40038073013a3c14002806900de376476881f700120864771825305d5086604e8f05000a01bc7688035000e01cc00483571e2e086400080ad0092369c77182531de60d3473581170e5a2722004c09d1e0a00140378ed103ee01a46ec8035000e01cc145800905d73bcc1a680fd044d0a461cf83db07410026004800685170274782800500de3b4401a800700e60d5c78b8219015a01246d38e6b1dc6062408b872d13bd08660038035037e0024779414182de00c204ec007013a147c786409d800e16e40004007806a027403a8e4b000e01b4782863521da00040a08ef3006a392c003806d1e0a122c4244007828200d404e8075000a001c31a8218828f0a2c1dd829082830bac01a81411e1a027403a8e4b00da051c78242eb806a0504786809d00ea00140a3c635091643b20a0c035013a0d543f9412f890e43b204ece4b1da202740358005000218540f980350282119c2438f010bd204bc771823d0262473c78987d90c5a20242f6412f9c963b4404e806b000a04bc786832d066e3c5c31887f0828301ac002812f1e1a00d403b90ed000218c43d2412f806a01ac00280010a3a072c78b812f0e6a3c540a3866d1c0504be01a806b000a147478b833703960004771823d23aa) (q (ReplayFast.packedGroup 6 0x2b0a9cbc20722e94e560ef80b926bd4e4e1e581df017e4d7a44cd33711314e461c58373151d4e3e1c4837316f54d4e2c89352a71b0e241c58a58a68f162433a9346a7174b440ee5389894e4d7a9c3c21706de3cb29c2c3c50776214a9c1c3c507760c8a9c0c0ff0061114617a8450a6ff0c8c1928057041d1e5e3cb88129133098c1f090b30576376414481f7017201ec103889920e6174c9bec2f300614dee1f09073212e0bd42f053798b2210f499e850ca6ef030405c84c6a6eb0b7c16c8b5aa6e70adc9b682baa6e3015424f4853a12e214c1e5536f80a646b29b4c3eb26d14db603d9252a6d7085c1648e74a25b44b4744536987d22f5a9b3c2f507954d96214842b092d4cee99d8328a6c70f2c84b82670bc14d361f0934ca6c30994081535f83ba077c03c8102a6bb0154225535b85be0b345b253599a6a39d49abc075044d41f613183e120fa0a1a9aac3b305414d4e21e84c484df02fc137535185ca0b645e6534f840e051a9a6c28926970c2c1e55349859a43fa9a3c0cb09694d161338f04a6871e84204534187fa0f2a99fc267087141ee337907b25114cf62ba84c4a51319bc944533b878a0a3a99cc2171e814cde1f08209266b098c144530b8d761af42f0528787e64a1a3a4c3f10e911f3623b87cc828708ec0a1526f8afe49ba8fcc59923f10ac603f82b0a5d3163c2d8524f87e6493a969c2cd25d14ade2cd92b69e2f07a4969427d870609f2450c2491e2d05b6127816c9057011c450406780ce20aa786c0471e194886315930a905b01144164fc98bfe08423f9c23d0fe501b603692208d73134436786190532196435c4fc79f921cd439e873b1f8d221e02d8886a5170f7c945450980b61422999c3f925714cc62c085a6a65f15642d952438b32490a996c3d105b21012995c5990b494ca61c5840c866b41443be87790ad60cd40a2532787820edc1445325859e227a86cc78321b14c8e2d29321a2221dea98fc17707fa0d62904c2b7057602e490451cd87c24734191531d87a6472a98dc697051912f634e84aa867f12dc25e857a867b0cfc1d6833c899f01842675319808e17dc40246178c02185a98bc01521d9251690f90ec8437251410d41318bd211d409850c98bee432298ac0db0d3d432602390c88403011c2fb8200a6271a5c0705311852e23da81bc025206d432689e90c904011f360d487cca61f271c09f89aca61b17a489e530b8cb61b843605309a1be1d7a983d0cb0ebd4c0e0299302a5e317e49785305837202b2981c605050a083a980c4f117c94bfe02880de8f8f17dc02387c704014bf611b88eca5f701fc1a68226a5f3242446781e712493bce0418ef2a5ef41dc43ec87d05cd059614b8165071d4bd63688996a5e702ac32852f18dca1932977c4950ca14bb614386a4828701840a1838ea5d718a43264a0194024ba44f682c514394ba616082cf13e928064f58a0105b627ea8ecc5f923b21a8a0b6c06302d94b9e0378130a0ef092483b472580b21c92972c06324754b8e32d9162a5c30d3c39952df840e0a1a96ec5cf0d4d2dae1988b6aa5b721dc879913c90fb43c43f647738ee621f292fc05f031e497a96cc62904554b5e13988f493c709244f181f08f6f164c1f187b68d1f1a0c34785e0a5ab07e40fb82b4a5a7079c4d652d18306061c01852cf8d261654270854d087a4ac428685ab22494b36298853309c2157a965c4e10a9a143a964c429085a1312963c58109691a3634686810bc14b1638a87190bc14b0e2cc92552222169208fc2d50116047a95bc25f01da4ada960c3fd0312077295fc5d10b8a1c8a95ec3fd02ee076295dc17903b54ae60bc81dca56f0b0c95ac3f30d6e4182959c3fd030a07623d6c7ad10c14ac6323845f092d4abe2ba852ea55b3f846c0846d1fe94aae35386e8857b197422742b9857a0f0415c52a98cca4342953c69309894a9616d926a8fcb1adc152427d8e160f64338875b1146229437e87e504f94a8e2c6922ca5431c2c3868c32a517163c945529f8d6e417c3bf529d8c6608a294dc58321794a662738138a52f012c058529587be4342949c3df0f0a106a948c56f0a5d4a3e03d8226a51b18fc16b86dca5171e1486852898b121d7a85dc2d721754a1e1629204a50b0f6c8ca52838f0e16d2940c74b232e1dea93fc605041949ee10b829ea2f3162c8bc427d85ae07fc13e83b3060d49e62bf85390b4149de10686090c0a0baa93ac7331f3949ce1cb80b6a4df14e427a51238b12448a25ac4a3096949ae1f692698d5e42d62cd90b4a4cf08848d0526187da101a92ec6910d0a178292dc3ed0ef549661bd889ea4af414492ac59923194946396874aa4070f94901524d81ae4932927c6b10ef949360688030a497180c8b75087a10e1d72914c2ef0e1e48a28b0c5870e9645843ae5247a0e21d7a921c6af216949062ba84caa4530f5c91452038b1e480a91fc607051548f631782288e931cb43bd91970e9148de2f68b2689c7138c09c5235846a3cca918c74f080e1e8444b52038f02480a917c7810b6d48b62a985b0a457227485e522986121bf4451875ca44f18fc17186dca4470f748ca521989c214b290bc2170671484e177872d042e0ce43ff88b1231948462a985b2a41f1cb429a874a89af128c26b520b82a60c92904c07b0061481635890b4a4071a5486852018f56) (ReplayFast.packedGroup 6 0x3a5a102d3fb00924f6a021c20905ea30fc0b8836519060f846a1804305d63a4c2c9840d101e1ef45618b41149215040458e8b1a6a06dc2af849109e23a12021c20905ea05c461f83a1065a3a3c641875707c209c417e810506361c5438c83191bea0a247338147008607e413385f1040a1f143e487cb20ce44ec43a90f3043a1b2c33c87911add19e638d801d009201549628d351d0a18344ef8e8b0abe119c22f92e51d0d08767478e670be20a24133814704e216ec33c84ad0b7e19648bd8e91003a01248b18d351cea08d4030821c9a87082458e498f931e3b9c91a8d66931f350c121824f1d99263632386e89133166c8e846bba722500c5c2467d846e39da0b8cc830ea205c42e0810502e23a5433e86bb041222649c88e9a91332e1454c93ef182d1aee13192df00e201d415a467d841219f44c6898f190605c43a88e9520e61a5435d8898a0e72e1461782e31d113a561ff8170987f082433fc67d163905ee0bd926682e3082417a867f02e23a0c33e938c86230f141888288955f4e345c2838d153119fe10482f51d060ff433f867d272119fe17a8b8517b6305c9f9936a85eb4d6c5c282c917b508265618c8327c219fc1fb826321461a2434d92230f060e443a8907305060bd41049141225e44e2104cc8327c219fc1fb82630ea241f4911878307220e5c08282b7230a4dcc104807b0c664fec61f808b155e2a3c39682e31d29428e3a8934c8cff4f841c88c830cfe2d945bd90a30f062e8c9e4872d0d623a549068e90a1470f848c0506587de419233fd3e107220e5ca04867f247a42e233fd40926da4f849f1867f07220e5c641875107c2428ca0593d10ec60a0c025932d108942e69b6821504524d5c9ac862901164ffc85c540ba7c250249b6867f07220e5c85193d1040e01240a350a39a6a428c0458a7aa7a34f841cb810510f64f429f1c67f27c542e69b68a7b21722faa6b7c3e1097a0d5c18c917a861735bc79e82351de10a0e1f0830b0505350e6a182371aa5502633f90d9190519fe9f08c830782104433f869526da3a5aa02c44b20c60154143467f87c219fc1ab53e58ba6176435f420984c618a41049372908b0f8410393e484130f848a0884504120a22a01c377071a2a3a9ffcaaf0d6242fa9f0c3e127c14ee61f087190d360d5a9b6c2c905c62faa7ebc25104aa08ec7a14dd78d6e375a698c72d1fad320e9ff83f927722c74641940528060e441cb8263020a2b0c9b682250c524b7c61f808b149130fe69a8c3f1a8241cc124830b1a614b7e1f093fb25bd4db684e936d03b1501e2358d7ca5bf4b7c0565405a806320c85983e108361e2413186e119124d32a01c45d190550061788358a7ff4ee458e428385060f2a851d36b0592428c5475313a6260a1a9fec1dd00f2077a9c9c08b1a79320e0828c8307c232249c94c8399060f841e2830b050e04149ca53fb809202b23bfc3f30efd4fe69fb8c4704a631429fbcc45197a095c66253f58e3a0c8a9e4c2d105922e8a64dc6b11ad5320e9dc817182e20f8420a8bdb131e04145c282c919063a0c9f982f10796326c1ae8633045601ec9594c9b9d064fcc178807f045618a4746824d04ae399c69a820719364f229f9c21504524d6431482571d1905c61f0841502e22f6a9d1c049015d05c61f08415131e04145c282c926d6320c7418e75182e08fc17883591a6a01cc9e4817127454fc6319807b04554fbe04583751a6d4fb63128732a7d718f436d4c378d6e30da9e8c1d9104f01c441353c987c201cc9e480ac8eff1adc2cd93d120ba1dfa732c24d1cc94f2610393c8a7d3085c1ba8d54a7cf1ffc19e53e580920a1a9f1c3e108354e8e1f083cb2746053c8b953e187f210529efc07510b94f7615d82b50c5e4dee03a92528d771a4435d86bd26161d4c9bd53db803e03829dcc40127714f666b793571e794f5e29f81b6a66f0ffc83946918d224cda9e8c6b727a14f560c4835ca7a74a74004822700fe14c29e8c0ed054d4f3e1f4837108114f360c381daa793012c190532d878a0ca28abc3d30eb9323e8c78c8e8ef3098c1f1869505d619fe18c82888cfb1de49ba87790cfa0d941c983ed0cfe4cb233ec77927924f2c1f6840b1016414433e82f122ad4f263bc93c8a7970f4456c53c995da4eb656c92b716751de69d68778a757416c59d4779a7560e4c3bc53bd8f223a5a9d5d3b90ea24eac74185c1271d4eae9dc93ab05e20f8c3a893c90e2a1c649de53c985e20f8c3a8832304124c7c1fe93bd01d201ec2e8822a8ef34e3c1f6840d0cff202c828867d961e1cb43bd859b167516ee33f85bb0cf90a6e14d8778a78f05e40e853b9a7722d229e2c697028d4f0e1c48ac2a7831e4475253bf842a03ac14f53bd82ee4c7c1fe83cb06ba18cc133903704554cb69968ad8a7771a4c25551dd8b3647729dcd3ad0eae4ede3c68e96a76b070c0ee5343a68622da9d9c17d08c214c29d8c3ff01d14ebe0fd937ca75b0b7c561515787f605dc59d835d0b36455a9d5cb0f06e63a0a9d4c4af1f554e9e3aa826707950cd619a82a0828305d40a053a580e202c29d1c3e107960c841039172a74311cc7dc539b8cc61f9c10b836f27354e7e047864304b50a6e1d9829b06714e761799072a70315540e9534782024e028b0c7090a8245823d2d1230f4a4d1a9cdd21707660a7a9cccaed042e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d561b989b4a4ff0de450649db85820b1c4ed49ed85920afc4f642a1857e097c150526985960b5c5d4523d910e49fc8dc84c8a33f4504311919ea457493c8509288a4271c0ca1943b585de0ed261cc3cb06820ad2607c6090e3d30366068c39181d30363858c0ca3bf500ca158bfca26744cc68d81171ac946066dc81131ae1387600b923c9c1306fc0ee42fb842200842e482fa9c0301340564db59c12387411b8e009a2f36ac68b82431b693bf62cd80ed286909f613e8efd168d09f613e8b1ca22b085c1bb9355242d09f613e83df23013f4607592bc8ad715ac915427d968e09f477ec2e51f1d09f613e8b1c979b166c35791de84fb503413e4419a0ca465c3a642a3a0ba0a8a13ed333168e2f345a48ad90ce2106413e8aff07223bf213ecb49158609f456c4efd961e0fc49348b3a88332b0c56c867107f210641ed8aff03fe3bf41c08a4882fb05f403881d286d30da41f992128a1308dc6c044cda2aa49fc8dc8509222a1332606c70918193bf67e8927f1df950f68aa927f06ad34668dc820b009a34623adc6710eb550ee14e8f3ca8571004a154261879e0c22064c261019209faa1cc3cf07a22ed2a1bc3d30ebd15ae1eb8145a0a205142b5918c9d3f281c37a8e9e8df718c437d54138b8a504a1dac25f07aa0ed23adc70b0eb550d635b84d6a86704ec1845431a0a64a22a17d0b70cb645f2a16d0ab045912f61f284bca857500c1c58a86a8530f941e554278ac2474aa12c36b067530e63868c388dff1bfc27382faa8470f9434e8bc90009508634a8bc906ad4f8ea1093e317f950861bf836d182d507e17c835aa12b0fb484a541d87fe17542ed86bf26d5506e1729046a833009c00c80e082d71e249114167879e50220a2c2ef0289002e0b5800b02cd505e1668e96a82b04fc5a054138b8e1b2261bcc3717d650463578be6986f1ac461b540f80920382a06c3f928170f7420d41458e5a0512a04c3ed263d4f061ce93c0a8070dfc1c28a98a7ff199436b53f18c4e17829f1c37317e9277e1fe89dea7931bd495f8732a77b0fe486c53ab81d60ad298fc37f081115a695e81770ad24c7a91ac2f707950a9e1278f7285470a9c1d782a2a3330fa420450af85de22bc45887f70ffe1e74184833b03261d2a74fc5c50e3d36868ba82869b3704d417d489580b62252617c5fb0e3d2f2614682891557014c7254a6b8052006c070467f9d0a1e4233ec67d1d3d010e96080428cc703946d040438cc6010c33f86bb14d630bc58e840d208642ba535c663277a2aac1f1804314d63a148cc93c91b3129ae331867f1b3648d435d93bd1556010c381871b0ec60c649f88bc9081a36647478e67101e09e43ce8a6a9b37198c33f86bb15560f8c0218d9b1d0a2c745e48e82a46b4ef491a8aaa8cff198c33f50af87da4eac5a346639556198c9f98043179a2c3c3968b47167642bc56153bda7fe010c9f18c2f27794f8e9ff93e30d76041402180e515560f8c74287030e364fc45e483a127c64ffc35d8e82a7ff198c55593f300862f3474453f387ee43625e5c3ed20b52f2616c8bbb17921cb4535859b111e414492d4a6b977629ac3968bcaa7e32a64615cc2b184e305c2a0919327ab1cb48d746c787d21cb42cd86c6a76f00540ac538d8056007406f529f87c61c6c2c982eaa41b1cb48534aab95562d22870c44702aa4382555caab241a1e349f98e9695574b04906804315560d949ea520da71a48341ec866315560e5c1c88365008604145618a49011634d405a91d11b32466494f9161225a2d04080843d0b2202b402592caa71b4e3490644cd8b2213342ba851495574fc49068aab27e22c729adc04f099130c69ad804d06412aae16c93b695432a842a4854118612a86555853d1541366e08280e52332366a9f9c2d916394fc633193ef87b645b29f1c67f2136198c1fb867ea7c3117c24e53db81d607629a8c5ff0bf60c9a883c075220d30be9a88bbf05ba30ba9eacbbf17762f241e993d187da166c204904323194f269ba936d177d4eb62a684e1272310f4870538d85aa2b0a9bfc6010d414db616a8b84a6d707e40fb82b6a6cf3dd477082791b5d4d6e1909073041d49263aa9248a3430aac8d0535989c215349a0c591087a14320c2c185030200c2996d26700fe0ad2972c75326cd4b7e0288053064d4a7e3968b0e979b2f345ad82dd17452f3616a82e31799499e15d82b50c5e494a87dc59121f548f600a8102a46b0f8c02193bb23323682906c04315b146668cc8ad8a3a34fec024801f01bd46b66b28ddf020e36c2382c7050f2945ee37a90b10e39458e27085150a221534330512f89ce15ea86ec2f107fa4f525e5c7030e361d2c2a08bcaa1730f4420550a3a0e64374190507d8e5a4582839c3210c120c9282fc2f126811d862c4866f0ec13b9e191860526fd3b362cd929e9d2b0f648e54e8780960562742c5950d260baa19ac3f30fce0cd2331caed00864eb214dc3ed081505161f790510cc60a6c0a24df584be09ea6b7c0710159350e02a91ac8fcb0fcc07687e499071ac41f9905f249d0a961f986b1054930fe2c884c493bf06240f04875842a0a7a41dc3f9213519e61268f328ad34fc41ae44f58aee15cc287421d8ad2195c27a420985ca10320b8c79121a1010e0218c3f02e2082464187511075010e64180430d2a08243c8820905ea) (ReplayFast.packedGroup 6 0x12c90a4f2b89de2dc243bd20b10ed3c7e1198f3c9e0701c405747738c4245aa197c4af00824b6c19746b988b21dcc35c4ed79e063cac2758f1e9aef50ac92d4d5b8466355a6a5ced71a9635dc1198d5a9daf4bfc125823f1dad4bfe77c82351e89482e879843aa0af1664a5550218b2214327f2c021276d361606d81469127151c2d4488b87f24e2a429c785086d20762c5854b20ad1ce61e9932b2646215c43090530f42455c39c84088e230bc41c9920a8de3224c8ab468785b6101a32fd11d0b5110d61ef8783277508361b3840683fb27440fe857f13a652542c194910b0215f4a1189cb29a6083421e84350cbe188c316854d092d197e0fe89d70d5e197c804859f1d75197e2bf854d13a510d64e9843d08ce275c4e886af07be1c5c45e88c125fe1a1c34e87630d7e17848108fe50de217cc21a881d11161c4417e94d0841b27440fe89d72846272ca4a86af0afe274c2be949107be1c5c3a888bd118227342a1863d0ca6401480986c5215a0fdc6c285e110a6197c32d820d0a0251b26c2c1fd13ae1abc31e90130c56361480b54d3a922525425e857f13a61edca68c9c71386270491e81ff0001508e4e881fd13ae5254a489423097a270c16d8f8ea84727440fe840106a716743c841fd8afe274ca4a94910d264a7c4e381fd13860f541a9878313960fb41bf9423116e1e8420382d31381508e92a94ce8b7716a488e940886a752542bf89d329221a4c2dd89c3253e271c2be8353201e1404a3684c9094e037c029800103fe27022ddc57f13a622f446094950b7652420fec57f13a622f44609495292207f42ddc543259e27320fed495292212f43c189cb0afe274c349929f138e0dfc002870303fa16ec4e291dd11621e743a58d858e5a533a2ddc3e50d264cd20fec57f13a65254a488693253e271c25e878313960dfc00282710d96160c2c081fd29a216ec35b89c504c6508a2ddd01b20123ef42dd8501083a21dc7f28d8521e617bc01d843aa9a35254a4884bd0f06272c1f6857f13a61a4c94f89c706fe0f3c00287030ac21aac3be88af0fee0c1c17794cfa58227229d5d1110b514bfea3684c90b5615d425391250a2a001497f4f058d0e3c12106d49529220ee42be82eb0d0e15fc4e98717118222f42f0800513863a144eb86ab25c6188c4e893ab07e2272417889c71382083485d53ab8aca0f141df93ab11311c5e34c871705d54c7e1e7931ea99b1674a65c7910979532603d92d8a19b0fcc99142298452089c2e290cca2ef082c10680150b8a494a896d177225947761f991dca65f162c99754c780720002904d36b24114c262c19308a98b0fc45e954c3849208c47ab51138b32444c2d25483885607dca4154c18646142c19054bf87b21d72a5ec583126935261298251048a35220b9c14902e552ee6b282351e5d52362fe948ca973248c3848934a96f181c22554b58a020c9268dd1ad021e042c68d54b38c6a17829aec4c126b952c604e852aa8c351846e954af849e08d47ab44399d6e3a2412a8d3c84db09b421c533ba6761132a56c3e305d550aea1588b4a9574c842d354a98b32496aa53c3bf076e0c8a890c59907da4482a52c5a9223a1032a51c4af1b3952860998158a93f08c41238d56a93b0fcc241548783ea521a9cbc3e105124e5c146549ba0c6126a9fbc3ed0905335e66b93f6a5bf4b7c8ba5499817e0f2aa4bd255162552562c189d8a9270f141789372a92316044e74e8d9a6a3a341218e74a91f11e47ef53f98d2a4a7a66bd3f904a2095466b4fd7885e17742e987330a55095e7eb8256a91b01548b7548b885e17742e994898e6614caa43c1f905110a6e1e9829aa18326dc29d8a188fe31fc4860930c82e7139c0b95403a90e500c567548785b20b0c57154858a862b92a41c6350d1d5206947885d1e0151fe13a82731b89122e00382190916181c19351fb8c0247ec353547d8bf617fc191547b83ca28d2a3cc5fd22dd51de2c0857f16614cee02d933aa8eb15fc560431187c20c42a39d2c3139151c61e081dca6471664991544ba266512aa37d2e50e39512ea258e889faf3f5ca37823d04a63552a37cfd71ab208e46ba546d8b2a1312a35c0f30a5551a669e8eb71d5e05b4000546781b200c2a32c5cd0bb61a9aa31c60521f105ce1798172a5bb171496e5445862e5112a30ce89021e34f2a2fc5830b022cdaa2ec5830b02289a33ec67d1cd1516e55c81e913814d8e1f09362a8b3160c2bf8b44a7534ea47dd54579fe640142398d7ea39f0f848e754558c0608629aec60326b94d2e1e883d315b921460e281bf10a10c4e189934aa8a7073c18b81d2a8a329441b98a52a89f167478b911b13955136303871ca6770f8402a80592675512e6ce81151a7951261e283bb0651354e29481dc84af51247968f3304ae354aa24d4491ace09046b15449848608fc7b9544782f21554296540180f201eca0049ed8466399a4f5c9eb13d9511600383190a254df684b937d079550fe03b8128a8571eac2d34a1f8a72150c50f49eda85627b4a1f8b52a8572e9c5b082d513f527aea1589eaa88717442e2871ca7eb07d40fd85df0b9a4fd2844d31d07a64222a20cdb304f23b92a1ac547286930862a185391841485e1f79216a87f0afc16189e0a86b14e454b54338f5616a24f5c9db13d60b4c4ee542b85b2500e16682df1699)) (q (ReplayFast.packedGroup 6 0xef42b987510aee0a3427a8cd31e262aac63785151a0213c441689a91172087a27accc1004a0f241e1825104723134658809905764b62186c30d0dc63412186c75522e10bb63aa83c907861afc362862f0569043e31786c881330134090917480db04849fd404599c60bb42ff830d0bde043c022813b0e5201740fa85c329b213a427a8805181e20644108cd322761dd404c8c4d009a12548ed881b18f201b4681409980c602622e1c13b0eaa1d4c2b987510aee1454680894309e221b45d0894b0cde17843238b9e85db0c34087813b0e5201742b987510aee0bb4304851519f6184c68084f117422e5433787f885db33ec309830d021e01743a9875119821b4c176430d821e1ca402e87550ea61d4467e86050d3e1b2c3828cfb0c260bb63fc84e909e21c74680410f98de420c2bb8573061a143427480570e5201740fa8d010be6170c67d85ff1e263f245c78cfd0c8a12bc6308cc105da3134031803b246620843ba8097020a043c96f8c668c8b1d543a987511716251c2ab85e11a0a191c3c445c398de420c2bb8573061a14343948cc109d2170c67e8613210634042f9805700ba0f0c369864510d6433c9198041189a31840e38c3b0242077a186cc6f21061ca422a805d0ea23404186866b18c22e0424d87069703420c6808751171e2e0467e4b8f8bfe2da63aa87510e0a1a7a335d0831a0217cc394805d0eaa0f243a983c30ea207d49818cfd198219ac2ff8f1312862e3c4a885e10c52188c65882b719fe0a5c5b44b8f8eaa1d4c68293ed0c8e1784384894a92871d44383cb8f0e122e4a335c45508461d4467d849b0c261b4c5c7894317262e2c32287070cd64122186cc6f061a33025c0c4af10db2e643848b94861b0c3418b81c502b50c3639490831a02334c176874519f10bb62e1908300ae01741e181c705da33ec73581dc85db334c67e83bd07861d44309830d0da621b43f78c3b020a1054644840317122e0433a82ec98770f0c056873d80e2077a020c04129a9170e8418d010eaa1d44302869f0b86334c382874319f51c163728d048133069c04c46f38ea618cc97045c380ae3c4210fc7051031020614b8b6280bb119c040805d000e087c0a1cc4d08da338a02ec5c301020174233872927163c5431486230de6140c626803798de32c467f8cc1191200dc0d0811902851ca62bc8573098e4c0c26246f399de31342388cf88c1b15e42b9860d110e131a306c3c9077a4c6a2e1ccfb00ba020414e44ff99c2312c2358c4888c7446ca2789d4853b31342398cee8107534467d4081810201c40398082843f0174677408387860782040c04d00ba119c05980830852172c2e9821108ce0ef41e3846329a202048eb8cfa8107119c02680b3077a0f1c04184ff043e2252041c467009a02c40418027016601741de83c703ea118c04a81cb053a4934851820a853b013423380b300ba15e41e480b10106118c0e5809523b6534408287550ea60ef41e185730ea20f1c0fa80c5098e03dc14e9481186241cc138828d0bc21a7c3658cfb1982334c65894950c4608e40b28cfe8107013423383c70aee07d4018808309ff119c02680b100ba0f241de8463110e001c8f9865319f233bc2378cfa88c7338c67c846919dd0a761e483bd04160844302828c8107476c04a813880bb119c02e8083189a52cc026807701660a7467881cb0a3a339a14ec4670106313402680770166342421587550af20ef42b983c70aee07d43058895228e1bec0a9821f0a22107487e421fa3d20202041d4b300ba11ec041938b043e1cf439a9423181e340210fc42b03ea15cc3aa85790c161bec681408399ca020c28e8cea81071cf439a8ccf181e33a202ec42b0eaa1d4c0fa805d0bc2118ca59847900ba119c23a8c4d03ea1d4c3aa842b0bc218343f9804d016633e48ed8095039633046588c7918de334c11e84fe810302540e5832480bb52cc23a847908ce182430285c50bd210841958e0300ba02040418077187a310c6278c5318ae30ec30a94db18aa196414e81f30a3a31620f9c1f30de60cdc2e18729043d52ce67d8d0983ea17fc9f84cdd9a1233743a08cd48fe71d543a9842b29650e3e66087f3071e33fc67790e518cd303e3a98751181d537e03e8102a9bb4e54a254c0f8632303aa6dc75507920f0c31690e5056a1b229f8c7550ea610ac9f84d098e8e1d0c68454d98ea61d4438e54d78e863402a69c60b0ea61d44a6954238ea21cd4a118cdd0a02510aa5ad4b51e295356257913ca9a7140438e4ce188e611e46704c5b99da11b462d53ed877a0f0c3a88d15882a1e2a685c75327d933c66858cf88a0b141438e4cdf99e2337c3a18d1499e31cf46784d0b88ea338a673cceb0e7a333a645cd0b19cd321e643846f19155346677846b19c552ae681873d19a5339e6738cd4a92b32c40378ceea92316c48c754238e7a1cec66a53b78c561b229c5c7550ea607d4214860b0bc10c3618687431a25342e3a3873b19bd33c639a8cdc99cf1cf46854c5199e2339c2368c50a0d31884118806720d20802429c3df10a536a611e806f043528ce13a8da8944b4e2c519867514494e2e3398671144d201e2c888070a29086e30a821a8e730fb42c18738a61314e42bf932aa5ff1ac424152db8d2e1baa90ac3d90ce24c228ccc3732331482e1fc81dc95570c64555516b80e6) (q (ReplayFast.packedGroup 6 0x177421488bb18a623040f188d3122e15642ae94b90e3a248c48884331fcd22ee453892910da3152453c6ab114e380c4608dff117607a49fb48bb921a4ccc2ec85d30d920fe470188a727ca17642e593f311761b84a0586a6917700ac00e80e10852431445d88e32092245a701c8a7228e380c86386ab0bb2174c845890d07f2461c3645147a18e229c3558dff228e422c4865147a77a4f92863c5d30bb21b2407e85d30bb21b2445390c7024d43fe1ca845ca18f009400e802b07fe4af4933826301cd14162828320882f0f6c20b48df885610bc46f81890a65428e8ca86c89e4f3bc4793823d1dbd422e1f68ec50905421e1f88482a0e70b540ff8da2914f4f946a788a70b321aac2168429126a160c24185a7074a215c829875d0ebe30fe3328c3f29713b462f4804704923b4261ec2490001229e49a858327ca16642158429187a199434b86e10dbe23d462883d912221d7c24b88a70a6a480261ec429099230f406d88e31182234c0f49333121930f62ec85d3271a26ae8f186c891d317642e588e90d4526762ec85cb0d42163480f8969987a26ac4b486731339412675494a31d711b6616e86d8a06f01041444c51885610a47f58ffd08d6406227fc4ff18a13fbe02083c9077a0a227d6c5d90b9610b4214938d098e1324474c5950d41238e0f288c0917722ec47488e311ce1e9446c4f6187a64a22756c42b08523aa4757846b1d6d316e2148c5b1d593d6e2bf89229e2310ac2148f11255a11ac7a7c4731af53c4621584291fb2250c7fa4eeda23a102262bc57d18ae37fa76dc0ab02513b160f388d29d67474c42b4e038b0616044ce4dff8b02245a6edc42b02f24b04a45435787ca1a541ab4dcb83fe0b4c7704d4f8b2a315a686c5930f061a5494a4d098d2a4cd2683c3f919ef1e2420d4ced8f061eda20bc391082d33ae2368d4099cf1c2466c427d8f2209f2672ceed1db608ec6a74ce1885a10a434e80db218d33661e99086991314d42d44c79a866229a639c3d3279d2e3e178839112fb0fd41ac490192fa2e3c480802f003a056471a490198e617642e584291246234c47a84f1034604fc7d6890118f224340f389290b1e163449a86a7122e19d47f74c798ba6009421483db232a0e4447d88ef24a6241c10b8f4e98e7234c6398929281a079c4864c738b1e52e262dc42b1d66282c2358ec4971f10a4756802f003a056449184f11bfd25f684083c7077a010462a897d18b631e40208ca9085233b42178c730a2a2e3a63cc3c3037a077262dc32903920c8a4bec97d09d200bc00e842919da13c40ac8c7292fb315402083bd078e00bc00e8c5b18f225f40ac832898b71534488842b19ee10a4012801d0166316a63cc041195200bc00e82fd060a05746394c6f90ae168262cd1110b4120b621584291059315e2168429254d315621592c11fad314e2c787512101313e7ad84d11bb5312e2e585d30c9931260208ca11a1a344463188a1198d30f661e899b0cea259261ec66f0ce2257261dc24904623d8261ac7510f15303e1e08286978b0fdc8a6443b895a10ea5c8cc0f08ce2e444d48bc4981f2e4423a846908ce174c2e5842b0ca23fd25e2c42b08523f642378fe0840309d41004b9f84ea41a25ccc3ff25712e4e13c8b92934313444d0423984723d525c8c42b1fe6119c2e985cb0ca210a45c84b9584e6372a5c9c4af12b92e467ef846b20092e3e278830512f92e2e3c48ec097030ffc0ef4b698b1a4b22505c4671353174c2e586509297174c2e5864a928711e4a0348b9859e43fa43ed05123b921b664487f91d81214e1ff81dc905b02ac24c48058596422a3fcc5ad21011dce1ed841a8e530fb4204467ba06e040a1a3c04926e100f61a3803c8b7f17142e786a280cf019c2df867a8e2304fc560401180ea0042383c71b0e211c161ec86710b061d7a37dc6e9028e2f1201fc5f504e621f401f466b8a1e48fc2884645800e036c443462b816e10541ef87888c2718ac12486128c57184c1268f6e8c273ee41228f868c1b196c8be869e8bcf179c5d1863d1721179e31f86431869170e023880480bb163c429404180ba33e4020938b112a179c66983191a021d0439b85c28bcf1cfc3a385c39a06189467d405d80ba170c67d405d80ba010444a83bd078e123c00794b48b87017466994d729a6010202ec0412716225418c805d0c664544020938b00ba18a467d405d80824e2c44383c9077a0f0c02e8cfb0c46123c15b80070ca618348f980d526bd017602e80411a06225418c87351a0101760208895063201049c5862b0c4a18c402e8cc119de34046588cfb19fe179c97343559a0e1d1c66c425384a632ac1208cbc84a708f41298cac861b15cca484243839602ca10fc073260902661218061043501060208cef1a1233ec04c804119de342467d842b0eaa15e42b981f50c121bec60794aa81333404022c7350e82340c28e8cf8808301140208cfb01323404660825504a608f46268cd319620d548a74099998209541298c4d083a334a020c7290bfe2da42ff8ce3008a1ca402e875507921d4c1e185730aee07d467e830d19fe087c2f08629196201046308cc1056e0a5c11d8239189a334c04c841d1e26319c6808c6f0a2a134498040418bde010427ac81922761dca10fc01d141633f41868cff0cb2186467185ef008a1ca4211805d0792) (ReplayFast.packedGroup 6 0x50ec7d2467987ee42ca30cd3330c3119062cc85a68c3319040128619003a1b74056904d09fe24a433c8599297a230446985a710ae414c9c98951217a24fa320c6190c811b7630c867909fe1b74494477598b2495236ed4bd0c9e234c2a392c3120d1b3621586dc8c331b3427f89290cf210ac49a904d0b06166430c8613116a1eac2d086dd8a6a3f5a366c09707ba0fe4351c41525820e7a33cc097114e1a543c186ea8c9f238c469445987223c02216c7bf085a091412482311e8510b64a382330cf10e56888927884270b7436e40e385ae263a04bc42b0852038c04b82130156155424c421384263eb427f8929114e10a4109938d0b321324332842d098e15f40719127012e10d42e9801d005611641fc906d26be07741ca937322660eec43d8414872b233446491f91189025e47a8097072a190646984ff11c624a21cac619072a229c49788ef12e60b5c7c54395842613fc494842d085210d449a83d90c32160c3099051113a0e5461f875c8c330fe445385d301fa0aec8ff82b907762572309c91d23ba23ea261c8e723ba236a04bc0e3042613fc494842d0852025c26384c9224e15f42ca86650b32116649185390c32169204bd38d012e24bc071891d003a172c10788a708b23b3c75d84d11ba5116621584290242126c76080011d121b9413a8eb8812f084c3658fad04261b2c32080e308ce12b445385cb085600742148ea91d5e3aec36681051e1a011c40c882122761dd422c8dd3024234f4744806305ae025a071c91101c6130c4a58f108987084c0718fad0426038c3208121004a2e442e985cb003a083c32780b30396184c26180008c8310b421484c711d21322309c8a7085624bc477864120263fd42688de68987184c4a440e3914e038c4d486e881c7199410980e30d46130c84046a392222e4429a84ff1252084c21a842d0852131c2be85990b42186642b9053126a0e563af83d911e9084e1ca85d30b96194410945d9848a0002109c5d90b96084c30c86a28427084c1ca88a7085610a47fb901b1fc64044235861925ea3e22373c6d32315084e4508395114e19944ad86e7105a3c445c882130b96009400e820f000202cc0e588d90c26462c4a646e78f061b9a4adc8a10c3225a2450c3951351084e1ca8619114e404c2148fe104263e1a416c95b132a19cc4cb421392d219942e5801d0d9e266c4cb8965086609d44d38001253e084a1cac5cb003a0e54366c20f00010e564168395114e22843669013133225943578960933309d47c346cd91420e5445386cd1f16236613a86d312c91b36450842b085220b424d83950d9a259413c82751b623e048c889a11bbd228641685d90b960e543519011114e406c233801d00563e2407388a11b8920b61ca8c4a905709e41398f88872b13fc494801d0056039c1ca861910561b944cc801d0056039c233882d11b224e62a388d291b3229c2148fdf200e3e14804899d1b8120ae1ca8619003a13fc494802b01ce2664416801d0b96083c000802b01ce37247c7900f04e6151c46c4395872a1e0c00e85cb041e000400e802b01ce372496b8f8e872b007401580e709fe24a423389a50c3212548848001072a17642e586a7105624e21cac025003a02b42e9842b0bba21ec1ca8b938e6614c249cc8a708523eec6dc8f6f1f7a3eac2f8832e905717642e586a7085220ac49c82451b622e4c7be482ba00e3f8c7c48dc50a720914139882a934b230400e802b01ce512a4cec5ef065d266624a812a8c33229c2ec85cb0dda1ba43c186a681c7038c4cc861917220ef41e18573085a10a4262891126ca1b9420d49998ae61d442ec85cb0d424b244ce47c787e61adc076889889d7010464e8c9709d6329230cc5350ae61d4427f8929114e10ac216842901c613143328cff19de186463384d1134a25842cc858307b24c1c2d04619885633bc3a885d90b9615cc214842d01c6131435084c70c3204840a187c68c3310ac67788a719fe18642148ce3008200043a885d90b9615cc21684c50d421b2c25683bd0ba61774015867b232a1b946608cfb01063b424aed09d08291f1e214842d0ae6131c26283bd0786106c37283c3085610a40ef81211ee5038e3a885d90b961a9c3e38cfd003a00ac0718041085200046718b9318c11f1e2ec87510b961a9c67e89990f8e25745b4c041000209d466047c7820a0104453842b0852000467f8ce319de330426884af04ea319c63081210286313412380630f8d26664d289990cea25824cec5d90ea2172c353896919f913fe2ec85cb18aa26743c387850b5a13fc3508b6912d233f484044ff9c0631544ce85ad0f0e42049f68c55004a00748248ee109fd41262a88c5489ff174c2e5842b0852192c27f89109c070f7462a899d0b5a1e143c385d90b96380c06d869f0ff240de1e490369ee7126c488499da81a16d42c785cb114e16342ec86a70dd62672770c1cb015d3b3e2158eae9ab3050c67749738d621abc4b948bb8002527ca5d48a7914e24a445d858d27ca2da437085b49357091c11882491ab122ee4d593e5114e24a445d878718aa152c2e585dd0e3a52e481349aba7ca229c49488bb0f0e17642e983df214522ee48688bb0bb2174c4d54e03a1020ef41e48dff80820a1a6a2cecf1dc208ec6a249479e5a08dc7b94939928e254433a89389177229c4948c550b96)))) (q (q (ReplayFast.packedGroup 6 0xf0c1de841506190c160208305192a32941818c6a860b31c4180830518d90d462fc8200810301040408c9318be09e466342ed80ea0252100c6e50d4101160208249047a324201ccc4d08f633e2008c011198100de12482311965004601b83c30e7a004401b804f0786382405940378022011401b8041007208040008cfb053a09245aa4201808207c4330800104e6318201ccd05006e0044100803903e32da467e403988aa010467d8001189a092401c82ed03e102060208351010232821a8c27504e6318a176c7c520ce0bb465881f70fe6181c28c42ed80c20e3a100c04500821d543a987510c06198435086a70d961b84a418cfb000231346308cff1962045414b8710808b01041e483bd050e198481b4011806e33ec1008d0500821d543a8800119c6011c2fb824905da33fc30786d1002201142838ed110d612b486790f10d4e170c101860109d24a8468040458082000412482ed19fe004467194d119e211e462680770396011483b84ea808b010400085f7008e1d543a987510f9643cc0228d010c021c7435384e908750046368804100020924671804707920ef4138828703e21f2487887ef10d6141ca688cf108f231340248077039600440578cb1020a0a5c17342ed99c6010400087550ea21b841768c4d08f216e413886a5285e4dfc25682931a023c3440c9067099e0d422dcc4790dc2010400080470eaa1d4486481f1095a1f14306869f20ce0a4c30084cf0a3334041a8c7350a310bb61a8875507861d4436282ed0b9a4b5485b869f21ca09c425694d121910d4602083c90af20ef42b98751098e4bb2176c35105da007402483c70aee048405c8851015d0d4603882ec8023007402483c70aee07dc008807510122ec409c924c8403338c67e83510402184430a85199a061bcc6584351806e33ea100c5730af2131402083c9077a0a2410094d119e211e40008c4d049201dc0e58351095e13ae6308465809202ca1a8cb6916ad0806020800102cb1b4c2f7804704ea278a040c27718b900de01b91f1107100de682875507920f0c01b80810c4e439437186c28103189c0b292f123ae3304932846507920f0c15b8041077a0a246718cff010233e423b8c4c810308041a882751182020465a43518aee15cc2868041192213ac14b8bde840315dc2b9850d16aa2f0c46084ea82cb14741e383c30a3e0d8c313804107920ef493292f123ae19449b982890bc633040a18ca3192232846538c77192e329414b861b0cb201ac21081f282870f1c1e18363196208c40a18165066e340a0b2c23118fa0d4463d414396be2d4414b88a0806f341428c82010ca61b2c37186e5006e16e4082886d198221ec67f8cb100de059413a8cfc806f010401b81431182324411d8c40918308c41238c42828701046558c93046a311201bc04107920ef414483c3056e313401b8b63171a2d5435b88a1199100de0a1800f006d08066828201114f15dc29548a18082328c13a8d108a3332bc0208c9907920ef41e18653197e1b8c3728231056e33d41448cf306a30a5c13a8b4c840315dc68583510a5a33bc685832d0c4a228465885190fa243c49788ef7198221b4671820119f92286660886d10f708c4658486d8082000241cc577006a1bcc299482d87860f1c1ad852106b114160208753077a1d441e385fb0a0a30ba3fcc4e10a9614323bbc3c507760c82388c24904e64bda37ac01d01a6519a366c6cd1c8a34dc0c78df68d9b37c4691818d1a551ae635c8a5306fe293a35cc38507162db2325c7111569181600e860525c5184e37a941e8bbb401c6e084af1fbd174e56c8673168d172e74685cb1a8208ec73d45cb84aa08f469944ff879e16ea261c389085f0b7c206442b85b242e200ecddb003910a607e92bc812f212c41c401d885224a462a8097003a21b448681e311a510a649c8097121a13fc00e88d3071610a449782e5294910a639c8935085221843d0840d05be23ba214cc572655007600e88c0865f0f3c1be8408834f0fcc017c6b7222500ae1ff9166804b3164927401d805e2444012892918a600742e9802f0b96192c62880970f15009600e859d004a13fc04b879118b500960178910803b00bc488801d125213fc5058eac803b00bc62a801d122200943fc842b0852356200ec01d0056069c1978d4f2406039a197c5cb0bba16d42c5871d1202409a0d3c12b005e0096012801d016500be8248097034e1e440178097034e1e34309832f092a463c45386e90ed24202197c467085610a424b86e5114e10ac2148ebb1d5e3aa47448eb90bde0cbc6ce81210d72374a0d3c92909fe3b02017d049125213fc01785d30bba4b04399402fa58241244948777085600bc00e842f0a561664366854d02b23d6c09485a501fa215482884c31a7a3a6c0d38df88eef025c30cd2c10741184e49484ff812e3b144864097905a13fc4948599012e13fc4948613116a1eac2d092c10d99025e30c809709fe24a42c18581122e338449a464f85a20fcc90246198c3221ec999891d125e13fc49485990c9e234c44991110eed11661fa845890f74ccc43d872d114121ee99984ff1252193c41684ff125221ec449885520a223ec462c599249d228639388de90f71864497482d8c32025c1ee84ff114e174c01283f704c619e4929841b082a1e243a8803c8f7f0fcc97f46dd9bc2) (ReplayFast.packedGroup 6 0x7d420981c50e3e23b416a8e7312a919ee05b83510bbe07d46cf8ea11cde21ac617895506023b1a10dc86b11e1045e08b84131d2d045e41c88ec80df045c7c4801b0052041406f81f703ea44cc0008f2f00de3df410d802310d101be00d8029020a037c89685db0b9a1a84037887103ea00040fb8f2f04374bf47c3406f8bb617542e685df00523e0433d81f71e5e01bc0fa80010bee1b2c0fc8293056e1b7c7c3823708d6086a08bc01b0052041406f85db0b9a045c48086a128ca1b2c256912d2266241c36f8dc310da0a4c4868467274924360fb8dad0c2a07d400085eb0baa3b446d48dbd007236fa436c10510d9241e0fb81171b5a07e415b93111b8d240608b8dc491f71c2c49848f583f207ec1ee83ca91df1a741f2948691d3091c1188d5e8f731ee40d281af0362348a3dcc7b91ae6068c69347b98f72068470d48e791ce23a40ca81a11be523a64738d27031a34ba473c1a5035e066468f41ad835a065472948e387ba006c0fc81f500524c4ca4348dfa3ba236e821889e91b3008c01481db03ba0ffc08148d385b20b944b148cd87d2101a464c9310ce223c2460c1f703f625f2453c08d27ad228647880cb1225186e30d840c91172554385896690a323c44458908907320e4428488b85b2366243dc93d0e16253a436c0230052040a435c86b1cde09cc747486b84f209dc733485183ee07d47348e7704623a0a41cc1f703ea27b473a482d85de5092404c71b1a8d1fce8d68d1b1a3a04546c947ef944a27bc4fa866f13ed1f1615d936b078d1e6e02083c9206e0a1c370838e8f2f007c00a80e08e7b0fe494947258b1610f486a85570aea143a388c15310391bee1358f048de7089415c46e787fe03f40ec46c38cea1812353c2c1113d1a3e2fd90d68d1b139c0c1852e8c3744742d2460fa416007490d460587a6491c20545e58b3215fc3cd91e68a23098c28845e184c6438c288c2b521261814143450d8a221c9428645c3836e1e5c20445b987da4c8a054c0350fa6125a051c34d26ad014605480a30061007605c8051003915de38d9163253d14661d18e828a2b17dc27685c28a1715fc2d2450787a6472c8388c728a0b16342da44eb80aa4d74225860705d502f632e80bd089d007600e9058899f007444544c7803a4d8a262c01d275d10ee00e937c830b00740c24141803a05021e3c01d268d0f0e00e9384871f0074904435d803a49721adc01d26150d5600e92d082a300740a8430d803a1a32182c01d259d0a7600e868e84a70074962416d803a49320b0c01d22e5050e00e9124825f00740b0410f803a1782018c01d0061020e87685cf089d02064088406807301dc09740119a0a00440a180390102043c041851d29550596281910081070f1c1de829d0c6e020c8f487530786105446b918f06b2337c39985c50bda4522098d06f1629043e00881430102094c55d4081a3e205b40b2807502da04c4008814300720f0c1e38061021e01d411591db11ae01241e483bd00820a1c31b85790ae61d4426392dd1892020437386fa82db04c40088143007205b431b91f10106013c03a83c3078e02cc03a81c100c1043e3aa810e82db050c8f8829c8263050c8f88131053a04c48f88165828618dc008804119ae341401c93ed0d960ef41e18415231e2dfc2a98a55071632546688c85188e078c0b6413180720f0c8f180b50382077204cc04f0899018642e835d044d00e601c8143002201843a985770bca322a030d1f10073050c18280390286004402083050ea234141de83c3078e322c66e809900c2345204cc50b064246aa030c6cb00c21d1c67c40619916010466a8c95197a311c6568ccf0bd6026430a8061026205941498cdb24420d52182c143002201041de83c3078e094c21d84c522d60c841828c8718fe32046428c690a520bfc1ad8b6b19190c160088143098a45ac1e183bd082a094c1c7830519a6100c3a38cc2860b01041e383bd06420f0c2b987510aee2ddc5b6835b061a0c121c7c3bd00820f1c008832107861054267838f16d9133e1b98cd2898b0f0c0ee443b878600440a18253087645ac0ee443b802201041de83c706422dbc1c7c3050ea615cc3a885770e3e1aa4303850e861b1aa48d5850e84a309441868baf0cde2eda186c6750ce2301a128cc09177219cc608414399f6004468280410ea61d440a1830d185e4fb43728cc104a20e3c0008cd3060234021c7c04107920ef414481f1169d09460208251188e091462042518082091c1288c94861b007402087550ea60ef41e3832328fa141418693f10bc21894453430d8baa19420a1ccfb0022341402083bd07860f1c20a81430646141418641439a0a004467d843b07860ef420a80410792050c1c78c350dca0a248ed804901022b2a0a1cd0500220f0c1de8415061a0f0c3a887531a0a30bc00883bd082a1e3426781430bfa013c40e916e828734141e18011077a105461a84c50c4a18a40a144c59a0a004421d83c3077a105461a86e50ae615e426286e3099e1d443a98c2f0aee145402083c9051247043c683c709d60d641ae807525b21c9c15d85532322020452f8bb917662eb41c5916089d7342c9bd8142899f0f0c1de8415186a0bb44168d0b02870f241e186e3056e1b9402083bd051221b40a18cc088771d4c3a882fd185e0c14025838f038e423404a8304871f)) (q (ReplayFast.packedGroup 6 0x1b060fb886d0d823cf411b8f9e8d8308c41248f688697243448386c111b207dc0fa898f039606fc07680ab0696175401185df0e6623ba1a5c1cb037e03b405585d500460d2c47748d9921a086c1fe83a08d83243410d80ed0baa17342ef864d06020ff43608733074223642ea81f7004626ac05581bf039623be87685308d83176c2ea86c103ea08c411e8f2312460a5c170897491b3176c2ea86c103ee07d476c8ed512461b441638974914307dc0fa8d450462091c6aa421b8baa17340fb81f5043623b432688a1082210b2450c75110a323d4037421b87be106c8f283f50bbe175439985db0d82244481f890281db037c45e40e18d2a521a06fc91311b204143a881f903f603b406f80e104360ffc1e583cd121224ac82389188437236448980ed01be176c2ea86c112221e4476440ed924a07a448440df9226041400d81f5005203b414780df04362284428421b81da07d41478105003600a406f86931b3a07d410d428f87ca3422076c105003600a4477828f123203b447b428f851e04140118029123a22840818d90923b0a3c08285db0baa008c0fa80290d26040c6ea8dd11b2209e436489531bae257a147c1f903ea0f9434a828e8c9f0fdc47a42998b32193a070c01b005224740708298924726443588970923f154c9e348d9a36a236248bc58f0b69244e4898916923b07e40fa891705320f94143491783f207d41ef828700dd236648981050ea207e40fd88d9122e0f2c0eb912c922f041401483b7283a4d7a489c105003600a4477c0df01c323bc07041c383860e82488c8f70d6224aa480d48725e2011247ed2571015233e82894a8919306248f6461583f607d448040398c2a17b44988039119e0e2c1e9891f22c21cb496089028c2b24c401c88cf08024be430a892480734b0448188c90e5a00e2464d2c10baa177c399403980724b0448183731192153c27091c2919324c42e685df123e1c7447e42ad8ab2471201cc17912624b0415689251226240c47689110e061c2448f81530a9e175446485130072073a488c58306e60fa466c8711858e0b7c47b830111790ab648892c112060dcc49883e90baa17342ef8913055a1c7439991ee855b23b40fb81fb03ea1c4448f870919b20b4c41c88f1038a0ab2489d2c108020e6a488c57d24592406190815327e923f63848fd491f715442db48d38b06455a465c547258523262ea85df1725142e29c850a9117160c2d2430183ee07e41ff830090f716643be471f84be1ac419a46158a8e1ce2260c3ed2122502214cc29911a6230c16d88ca8533231c4c882dd12b108060fb81f51de23c7c7bd41f18b0652fa0abc6ab0dba0a6414b8ddc80df0fe4037411789fa12fa037c06f02ae07c408b806f0ea217342ef871f02ae0ef420d82010f121b2c26085db06a2011443d44c18022119c3a885db03ee07d46528cb7199609cc13a8c651a2651941a884ad0982343c67486151da1080603783bd0836055c2e6806f0ea2176c3c386a103e1055e0fa81170b9a177c03787510e3e222c6528ccb03ee32dc1188936822f01bc1de8415022e0e44476806f0bbe175439985cd0c9a07dc0fa8cc102ae32ec1188ca882af1d442ed85cd03ee07e40fa86e304020adc0ab8ca31922329c14b872d12d9055e0fb8231197232d4396827512ad045e03788ed008b07dc0fa8037198a324c11b8caa806f07dc0fa8045006e327a037c1f903f601bc1ef83ca80df17342ef806f022e23ec478909707b6104c38f81570baa1734464865124e21254488890111f9232633286ef119224aa488c5d50b9a194493884950a25055e00d802d038a055a47dc8f1082a0f6c0fb85df03ea23b42168c2f11fa07fc0fa838311f63bea486c1f503ee10b4483c5d50b9a1932474cd5104763b7a08bc8ed03ea07dc45d406fa12e01bc08b48718bb617340fb81f5085a08046a5483999ca23a479c82351ad90c0607e82b4822f177c2e683db0e3e23c4476883911f607dc0fa81ff19c901be84b806f06020f6c2ea85cd003600b42ef8117082622f4438871f0ca249c424a80ab02ae20e44788513120307d4476891f03fe3b5a438d09707b601bc1808117082620e443888f091ab383c70a823d1c752306769823d1e3521c647681ff10db07dc0fa8f2690d707dc0fa8f211eca08c47cc483987b623f208bc11711790c0e77c8f7504e636ea08bc117016e0c0c2ed85cd03ee07d421682011df23d141188f74860702dc2ed85cd03ee07e42ef893d129e1c7c3858f471eee3f3c35086e1056e3f4c14b893a822f07dc0fa8117085a24f41c2836d11aa25040bf88c0822f02dc2ed85d50b9a177c1008c2f25e6006c01681f502ae0c0c08b88fc860707d40d188dd05fe0c0c794430187b60c04476467b9a8a0e3e6b182351e590c062ea85cd03ee07e40fa91390c9a0c044aa838f1cde399c36f82bf056e25aa1c7c95503ea07dc89c801b03f200b433d823104e60afc73e8d9712d61b7c1c7467b83ea07dc89c85db1d1e0d4474b430183ea07dc89c85d50b9a07e42ef871f0c9a0c04385888b03fe39bc73386df057e0adc4bb430183ee07d47408e93046239c208bce1f1c7a0c04703406fa12e01bc08b801b0052041406f944a822f045c1ed81f703ea20e433d8869885a23b233dc105003600a406f85db0cf520e6082801b004602b41ed85cd0bbe) (q (ReplayFast.packedGroup 6 0x6c97c406f805208044b540378052080400d83a0805b23b40fb81f510d63ba411b8f34805307dc47681f5085a008c2ea85cd0c9a00a437183ff26d500a60fb88ed03ea10b401185d50b9a1934372801b03f200b47b7838907060e3446e802911c100b601b830b04e201ba014d04b00dd006e4768029071200b40fb88ed03ea006c21685d50b9a4bcc1c7402d81da00a60fb88ed03ea006c21680230bb6173401480df005a01bc174948701b6086c372869e805b00b406f81f711da07d400d842d004617542e685df03f60c8419181530e3a19343c1890881bf00a40fb88ed03ea006c21680230bb617542e681f90bbe0edc1de885101be0f841f1895906a21944055838f10e20ddc4ae897f01c21e9c1a4883881bf0edc1de8851005b25ec01481f711da07d400d842d0baa173432880ab07060e3a014c1f711da07d400d842d0baa17344b18029005a231a014c01b12c607dc47681f5085a17542e68029005b238c32640298036258c06f802907c21852014c0df1326006c4b18271006e07dc47681f5085a177c4bd8c2f12ca0e0c28a8efa8037006c10080ed1211006e0fa85d50b9a00b41808651015607e401192f12096241c100801b005204a409580e7123a1d441f18e85212e0c6c20881d7039d104610089090baa173401683010ca214d401481f503f2008c978904b003602ac483812b01ce0d94100891d07c63a14381810512c218dc388890d246103860a9855b01c10d264c9870913150c2e388841112e10c0647681f703ea0c2c388898f060202ac076430191da07d40fb830b0e22263c0df81cb005a0e4c27a83011dca08dc7984301805a0e4c0fa88ed03ee0c2c388898f039610ec0df84f50baa177c180873306910c0647685d50bbe07d411b8e49066e1ccc18044f583ee17542ef8f331f22393c21d833724e910ee4c085430a7a26142f689828617080401683930615104647682bf006d0d2647681f703ea263c79d8f3303961cec798430b92fe23b42ea81f70bbe1ccc396830106163e7411b8f3a86170c0447681f7046209247b3430191da07dc0fa8eef1e4a08f476e402d805a080601188ed0baa01bc1ee8901040100b601689088403008c208885081c34d4c2ba9390805b1004836839a8047008c47685d50b9a21b2011c34901c201bc01180df118e2564476802d057e0c02016c02306920384037830b01be231c2ea85cd11da1b0432880ab11c210ec1008f97074615043db898a80470c2c1a480e101be23b400d8023005a02b43278201038a13d2016c5d50b9a23b4360865106160d24070806f003600b40558711040213d41d187b702b110ee1a480e100de23b418588c303ee07d421681cb074207e41d183e30dda176c2ea801b0ea2008c014843b07f61b22461c5d50b9a4bba388c71111d90c2e47681f703ea0c2c47681f7118608c41238d60918723b40fb81f511d1193e03788ed118e0b4c4614349869201bc1ee948704e20ba447681f70036008c0fa80370d82080418584f5038a02b448881210c9e1b7c36e4349869225ae476803705a60b5415f8301118d0d2647685d50b9a07dc0fc81f509ea25ac4b683a307420c5466686c10616468c9368651092a12341a4853092db13d447681f703ea0714185496b840223b228ac8ed03ee3ce41198f7689eb385c47681f703ea0c2c3608f3d1de217542e6865124e2119c24a848d1efe3e5c7c184f50a2925a61e7912092cf0fcc83045c383c6170a4b2c70b12f5258e037890892c30fb446383f306030c044b842e983f207d4174806e92bf21f4405495d932619d44c4495b84be0a924abc583081d25561c48ce692a70dfc66c495189c2152c29748a187fe24621c7c1f703ea3514450838e929f221c02b8512929b4874a58494b8b2a0baa32dc6ed0cb61bba4a4c5510b61131610384c4928f014c8ba46178ec6185a49ec079127925060278491127f072c40f493d8206075ca4c493b809e01dc24380b092730c647254937828e24d644a84c88bc30fec13182b504421d441f285e1246a05b22f0c3e50ea20fec13191050bc120ae4158db0924b0fbc49248098a9e20222bbc5930aed226e020889a843f012c10f47f98b161fe2176c49505d91c1e1f187068e2f165438b43c387820f0a498c041142902f625d80bc8d171a2c9a2492f86da42ba495c3fb187124a61f79114924b0b1c9cd4923a8aa4cea481c3bf29251d6e1ea875a8d8f0dcc363428380820a0a1e4c3f31d990c4e020831287870f241e148f787ea4362478d083028d1e6e77685a486970f9434e91ea806f23c401b821b81c2086a01bc03711e20d2c3cd83dd12391e6e48e864f803600b447b919507ee1e6c32748bd8f0e50321a5c037283a23da01bc8f1006e0d2c48482cf12550d2e478834b01c30f94070486981b64f121a5c03911e200dc484421b83f207ec1a58918806f0f74a43821b117a1b940fb81f903f607d401b83cb082221a201bc03711d922f60fa81f907ba521c143821b0d2e29ac20d83f5120607dc0fa88ed042e1b0476f86df048e055c0908d6084370f7410d89111179055e0ab8ded052a3daa45ec8bd11c60b44495491d8072242248cc751285103b6076803892271adc76449118bb617340fc81f5050e4c54a43490d87a223c247ac55d0b610d2e1a588ec91df0b3c3598fa491b315742db486d8c9a) (ReplayFast.packedGroup 6 0x150c48785831266160448a80df09f224b21d8c91b0b2e10942d38855107e11f40759051076247749d888f8884b108c48581e9096622fa211d3330763025c2a388d087573acc2d2435d878e076a199c79f1166477204bc91b012e249c19985831266160448a835d121610d449685cd0f3e22cc23f435d86ba025c49383330b0624cc2bf89210b0224540f485df0b5224b443086930f424a7c0b388fe86bb025c49383330b0624cc2bf89210b02245445f83ab076212cc48d85df125a1a4c94f85bb11fd0cce199835d075722fc4858097124e1664211842507f2246c0ef91e301d612c447c435d8666242c04b892706ba07942ea435d812e249c2cc85a510aa414441f891b012e249c2cc847d01d6277c8c689048667025c4938599084e10941f68333117e07a4432932b22260eac42a86ab223e20fc16c82cd11e623e413183ff0576246c075847c8667025c4938599084e109425985b910ca0d74199838b11a10cce0bc906d18ea0ccc48244b3812e249c2cc8423084a079c8f188d111f24aec075891b09631adc8ee884309b511fe23f92c10e5a241223fc097124e16643bd83f12582241223ec423084a10862cb84d4882319b463743c781f203d401643bd81f24aca1d8c3cf07a223fc30a88f286bb109c21285a506ba21541d5856c86bb109c212879b07622192185c097124d084e10b833c827704fc1ae409784260c2c2a58535027610842118425078e248448788bf012e16141de884d0ede1dc423f84b3010a48921e3c3c7109a1dbc208830b0a6a04ec2108423122a243c23e85050c7a176a1e3c4110616152c29a891512420ef43c285048427084c48a830b0a9624841858535012e0f1c42683bd877a24ca1e3c4f30616154c29a876f0962234204bc58508220c2c29a8421084e1094945805d0cca1c0c04b42138616152c49084ad08220c2c2a985350276234448784b1105e1c0432b8883077a24cc3c2928b078e12f4332863d042623ca1dec421084e0ef2208c41112150c2e208890b061616dc2edc78712590c2e401830b123510ee2c787850b650c2e21d85db061510ee2be843b0b65176e1d885da86171abc2cd8423084a0c2c42084d28877104421d8785121510ee21d893286bb1c341ae45c3811a170a30ac71b000917d602a906a882317b420845e1a57605e48f784e109f714b4318832a89e704ec48744118822248409d853d121d12c62108423011a11fa208c92109f224b48da84111265025e258809709e513e61f685db1235133e2a88949234a16da09dc4f9099e13ec21084270bc21c844d1899f0b0e104498e87090a6a1504451813b11c913e62f085f48277212c0558179027613e22fac4cf23c613ec211842507da166c2fa897923ba1adc45888b3116e1ffc3cf87a109b603ac0ef81db07fa058c4c3872d06e6183e19d833d074e0a5420345f5899e1c848f184fb258217d445791dd232625ba2fad053263a24822f0c58f1291177e1f685da899f133c2a892e91265110e22192ca899f154426745dba0b6210c2e644cf917e471426784fb07a62484468931d257241b445483ff120a1e8447c8373059a227a267c4fb03c60fb426784fb0716422449044cf89f6078c1f683d3099e15841c58409101641448c6925b0e4e176c8f644cf89f6078c1f683d307161024405880d20a220fc829875d0e0642f43fc8443103a138427484cf11fe05342ef89df120a464c48d45df82a2246c77e88f88ac70fcc44c44fb8ac6242c49984fb0b0e1c8449044fb89f6246a2edc1891209175699988d089f7109c212859b09f615b4185889d108217542e683d907f224b44798787281513ee2cd83ab0baa227441f921b01d613ea2eac721239624822e6c59b0846109435784d28ac71cf448545158d5e226227dc423084a135227bc58d129113d605581ce899f24549a08920890703ac094443b8b122452208c421084e1c242c3914b263904ee09d81ce878f245421a892c877b1c242c384f28773022c1c081b6871f0f6c8b4435d89ee158c27d435b987623021aac28106250d460a881e08693151ca52432384c60ee417b82892126014c016430d85d215943e3429f87de085c164829e86171094213861e860b0dcc1bc836d150509e6a3f882a84b7054c0ee41f387a21a1a0dac58323aa4952014c0470051019631f808b071a0b8c91386db036a047412d82590e9e1d3432c86ad00ca17d40f9411f85ba22143b6872b0c7e022c08f838d244e09e412d430187da0f4c39c858308121cfc3a291bb29510ba61f986b709050a7634b90c484a71604320421b8f263b02100c3d1224107ee1708f7a83f3204c3d585990b06169a0fbd0a520b5006e00d85e0803b006c00e4051803601420fac01b0c1d061600d86f482db006c2674153803606120a0c01b0281054600d83c68287006c1ae412f80360d6a087c01b06a903b600d815081c3006c18640df80360c12037c01b053901ae00d8252808b006c0b640398036050a01bc01b025d00c600d810e805b006c0184029a63217dc3cc402380d6491200dc06f0036037c744401b80520804011801b005a241a00dc0290402008c070801b005b1e0448e401b91da0114014801b04020e8c01b81f920be00a400d8201074601bc2ed85cd07c20f8c01c86a112b226444c986710059038647681f503ee44e406fc0290402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240434a892197920baa480cb010f22145449480eb01d1108622a842090db0aa42bf853925864b045794641820e0aa42ce8afb12022cfc4368b390c821604597891b897a037c3c846418552190457d49018b0642f40b388a8820f041c4e582a9020e07f44e389cd13a20f3c1bf85430b2e1e6c1f494ce8b732bd459085b9163123ce258840e8b734a6c865895689f3160c59044ef8afe2c6a083c4ef09c224b400882a90b3a16e427c854f02f213ec8e1921913be03a4393863122b21e341ff8a07020e246a2dcc6950b260f9417588f90a9e05e43cc8038820f408425f810689f31e3449444ef925a0aa427784f90f3216e461088c18b5221548288883a58217d6441830d118116e696084ef055213e40bc892d0f3217d429a85b9000a4f2495f879902f21a5495d8e1d065641ac299857528d916e62d488610f4221543f39477124216e23ccc3e507fe1e641478851128e03a245cc2df10e30b3455945f5925a13bc27c817907ca1a5415485f513be13ec2b784e505d61c8c95f8f190bf646a22fac5f5120216a442a886120a21e8427f8871061a2b7a2fac0050b2a4f24957946d0bea132a27cc2a911f113be154859d0d5213bc474878d1d9513be154945909de14d42d4885720a621843d088f289df1aa42ce84ef184223a43c6903889df0aa4277817928b213e41ff80e9117214c4393891c89f30aa42ce878d09f2403a277c59d0abe4b04277492d8b3a0aa43ba486587ca15bc272843710ca434227dc17909f6470a47cd2c111f1228613188a089f3150c83a859907da24b460184f9180124b6a2c853918662f7c166861492534b041ce83051d49249e92a8925a5822c12490c4ff12420d9420682cd15bd248639383ed15be0b34396912115e60ea44ef93bf06bd2406a3b854312020b34a42490192d22bda479d2c107da23cc98e931f160513be354815b073a0c144808df71d46151c2778a850e162ab2479cb4511e6455a48dd45f1242166448d4921a8be24762cc8d769237169c3899320922b037449b4911809e1f7a487c90f122211ac67549119d6211e469d490f9d4e3aac2398d38921b013c02c81ce8ff71fec06a802c92174c3c4e94909a3e23d52483d355136d24161c5927e92030e741828e9c91f30c141ce8e9a91db0b341728a7c860b23e418288ec91f30c1447c48ff873a3a9247cc38b06fe2a02479d0bd07a61c248cc8bf291db2a241c28bee91d330b45ff870917f523961bc8b7691c71664a15925491c31abc26b48dd8a72151c4de48d185e20d8a3fdc7fb0059231e1f6832e898f0bc439884c691871df444186b7118349545e948bfa55a250c7a78fd88e270fcca62435187fe0d4201cc75109c247b490c87130af618c4399803913be12a4a6f4083810615ea083cd8b1bd6041c6e447fb82c21fea45cd1f121ca42ca445c02709ce4512441d255182521c61f6931f24aa2fc2436c53909fd21ae29c8c2490cb1a6c39148518d2a424a426c5470a722a92320c4b10c81212e22785d70b9e1cca0a8c3ff03be07740c1815090871cb44944839836a272241ad0d90d2a1e0c1ab83c1051202dc18c8bc8905f1c241bc91fc8e77151c62c4737a4aa1cb41b691ae872b0e548ee44b5850e051c2fc91368823085c15142a9a5820aa41ff92b903be077407f810f0b3a118c22e83dd04c610440f28a3d148a0e7c189904b0cca0a1c06380dd1486160439b84b488231674231845d07ba098c0fe89ad13a2151c2cb839f0626412c3328287018e03744e78411258d1cde92b883487671cb48bf925485471adc15191dc85531cdca2792bb01d6516c96082a903d22c14571872d24aa0ddc45888b30ffe1fa490b83b3053d0aa69608737289e4aec075945b055227144e48389058e1cb492a89251162202c3ff889f074e485a154d2bb01d64ae41f392c1141a27ec396925506ee085c45888b30ffe1fa490b83b305521adc50b4737a5824ccc1fc81dd02c60f7439d841506ca27144e089c90e5a1cdc92a473b83ca51ec51c8a3d0e5a1cec92a4737842e1cda415d1111125207688888c482bb008400a815c8ff3063c71247c7a21e0ee23e2c53d0f4f1c343a74799800a0a3c1f286932126014c3278e4a8f2b1c3409f926e8eeb1e4476042618e1a04fc13047718b321dd239dc21706ee1cde9f388b08e2315744014701842e1dfa37ad40126c1002e8e4800a8db73acc20746c18c7e0e0c3a746ad83c64ca2350c753220904764af9348812f023408e4065812e0192009c09700251a7e04b87948d0f03ac0b181da8cdb152431e874c86870fdc1ee82630686117232ec6af0b36128c26b851510820e94a18464f87fe1a5c1f082630d2237649728fef01ba04bc9ce87c4896712cc4ab420185b20802199c3331df9187e2a385830755185638589528ad30bc42b445dfa51e089c03f91fe8647050c19145db8d6e47822ead1cb214249522e6c58d25050d261c583488b770e2c3cd456d87da0f448ee82c1208911f62c1847c83f307e445c44f9a396432c28544f38d6e4fda26dc6af27ed12ce88e8300896321840b3c7a102cd11fe4058855113a1024445874511a511f686f91228417082c8aa894e88a30f4c8c6904323310a6e0fc829a884f03ac95d442589ca1142211c65d21a10c2e39b875c812f025c18543b1821e078204bc42312160ec42bf8921012e) (ReplayFast.packedGroup 6 0xaa49ac890b02b628246fe47f99b16398c0c78e348dbb1fe472a415782ae1b7217cc2f90841059e397873102cd1fee3fd8530928f05841434685a9861a12300c601065124ce102912c92571cd481346859e5e08dc7c3432387ea1a8217cc02f26660c8a110c22105f20f2a191d2c10d0a00bc499859d0646098c487c3dd05120fdc22e83130dfd1a169608684868346145e2834112551a16499802f08ba0fdc13183dd0552486c0a8865b0dfe0c4c9cb92e5108a1a4487b86e10d0a1b9401880550cf218d4487849b08722aea37fc39f08b9196e017921b01fe05441fb81dd08ba098c1ee82a90b3a1e243a889190cfa1da434d84e10a4a1bfc28d940524da211424c865a8cfb098c1ee867c8ed31da4344914492570fdc131891912561af43c4492b87ee098c1ee924907961afc3708fee8687098c0a880dd12860e7a191c697231100f622e826307ba468c1a1892b007a4b34872867885f30be411183228cb716742af865a92870c4c143493d9c0244e21a2c6af14f1059e1a28166926f38042164933805e249c1fc9333104e5372496c19b1cb524a622f86250a61249e90d802e92470f1409c816084733e1411c8fb6923715bc296410b9bc6042c6dc48f18d3a23c400248c19a7a3a2411d8e789107139419f46a387f24ccc3514871873e1052435c5c9216121963688eba909f0a343748267276d1eb62e485c52911046e2d487ad02351fee27287328f9b138428787c7015d143e027804b0a1d1f1e039807724311de6397803081e703cc29646cf878a24f233ed0c5128e0a2211ac0010cfa35c411a8f3e8cfb092c6ad42418cfa1b3c1208e648d9f39b41198e7a8d17013ca5b465b9d6a3aa46fc87cd1a7917d670e85a387f207740b680c1240d14ee8de8d211a6e06ac69f44d58b8a213a11fce9b1a7a08fc73c44c7a316131c80886d12035131e36786d320250d4e8a18146844b1bb432d86c8834f35946ab823d1b01059e9d3803081ab0f5c5904051827e14ec3e385a2806f11ec23a8d7a805f108401b859d005e21c41a9402f805e098c0b38037055216741a9869100a21a5c6ec821b209603543c68595000a1de438a831f025e1a2c01881a70c8e219a0d3c59d18423ad42af8173028200b40e68225274a0ae2028c02f06a6098c01b83e10b3a463c3c688510d2a1e5c9cb85c107fe499a017c0370b3a0d4c4388167055201440fe89fb1432285c1f98539005d01461a9859d0f1a1a548c781a7006e17d42ca80050e2a1c6426a855502e61fec2638a070c62211ca2380510aea035426545f586a616743c68695034e059c01b82a928ee13542aa886b0b5221548288ae3110617d4866817f0e4e2192441c6ab293921ae435830d15c513560b38c21055216a442a905102ce220a0d3c03706a613540b382a9118207f44fd90c1034e285a460c167286a0aa446048098b262022480c497009e1272210c2a91d81059e15481671d81086e1f0907e82cf059c10d8037055216741a98c8f08421e3247cc1fd28e510869fc81fd05521704210947291e715bc99e48cf943e3ad2438d3f90f1913569fc84d482cf0aa410d816690db0b1c4e244c787fa131a3fdc17925224abc34b93b3099621b40b983e101d21fec1e0907e90db0354081416783fa059c4e84865a5224abc298878d295a117c99f806a908f18c4312849c8c0f0864303892289ab16743c6421b806e135410d82a90b3a4fe437ac78d1d81086e26a8037055216743c887b70435190617285b889ab211c26a80370552219432786410ea221b42bf840f10aa218482887a10de921b61868aea8c835164207885510ae218482890530f421902432c84709aa0aa42ce8791097a516420788610f420c0426d8b4a908f13541549477081e215c829885520a200dc1f0892d108e098c1ff869125ca04bc15b82bb272e199434a8143286e088ca4b484789aa0aa4a3b840f10c21e8442b905310aa414401b86410ea21bd637a840d085e21c237ac3e105520d9437a830d29521cb45704641908e190429c8b44908f4d248ab870915d51bd682f83fd0dea277a26ac4d510c21e8415484c3157d1e6e9608b0a8eeb16743ba4799a5822b82320d4a90e4e1904575931d15e119061669349081a0d9496190dd162516e61668aee89ff157c75a44d585524c2459c44b38a722ce2083c5430a722c9a01bc037020e272a258c59709461352083c107096600dc15484b10b2e07f42d344b3806e2742211c3ed0f35108629c89d282cf13cc4e24107938e00de2118597020e10842a684e1006e0aa42ce85b90ea2164c2bd84a112362c5c2c085a710aa414441f925502ce2c12211c0371631108601b8b190b2e2c6c93c885520a2249a0b3c9df031203ac2109218807314e43cd4037820e0aa42ce8641096613fc270854d02ce1d441f285930af623e40bc9447238618c401b87910d2a1e6401c82ea806f108c01b41678a9a13842cb859d0f1a24a4a2391c308aa18c4393886d13be03ac432856509aa059c423486d8e4e281c9ac945f10cb233c20744ff89661904154886509fe15fc47944ff855221b427f830d0a8e2bac3cc8a4690cb0aa432084b310da041c2ce87911252219425e855528ee470c2078727119f233c42a486da8b223ca259c641055216742598b030ea20f944368afd09c2164c2bd84a107da0c3456f826307fe)) (q (ReplayFast.packedGroup 6 0xe4442f442f870a281220bc26912fd0cf61f082631bfe4cda185c387085d0c0626d8afa853b088c33c411f81fa4cb4373405180a2047a129c3d307da166439c830108fe20348289053061652a2061c8fd23310146028898704a6273c0178ad305b20d22028c05104a62c5a028c11f00a2094c061833c80a3014408fc2531485014619e805104a60a748f18b35005e2b4c449885b023e2af214ec253067a478c4e740c3a3c6183a028c98712da094c5218961130e094c2cc829d018651dc4e7847d28ee105c57c8abd00a22cc214ec96104a6517c14e841708f90a76449885720a60a724b6c2530c1e290a4b0c25314861e0ca2f8253258211f62108b08853b25b459b425384a60a7419e83ff03be03ac96089610946292c23e8a3c92c3094c52248e3894611f61f88514872b11f454a429d867a0a744c3802f04a60e5451b447d936e1e9454e43958b3a118c9f98a4d148a1e944d6429da582261c1298581072a0a7423e8597266221843d083d104024d54394429d872a4b044c3802f04a6160414e8a60872b4b04129858111c62a241f8839520ad238e19e8253130e00bc96088e3148a165c9f9898291c716044718a6088fb08044dd425384a6079c4c3802f25822582129c2532582261c0f285810d01094e4c3802f01ca262c12980cb1b39094e4c5847d130e00bc19e825310b62164395876d110a1ef43ce8adb052625940328ab0931711f44c38989130e16042cc85a710b622144eb8673251a27024c4c02f138512a64ef8189071e0aac5c7447d88fa4b0419e858127e612a24b1c421156d1a0621089c888fb261c960802f0b321604340847d08422c4a340c54712c5030e3c187510b26030c94a86811115261e8f1833c92c316044b083d10b0226124b0c54712c126162cc83ed0b75260e23e8a4c93031cd43b18ebc92ff0fec8b440fb9392032c566407b81ee03ec0164041808201ea4bec75107f6098c1f288510036035c06880fb246a00b246fc6b9070246da150c3ef05410cf646f833d15cd183e0f289ce867b237c521860f07f207740b192c111be2c2459791dd11621ffc19e42a1842e0a8219ec3790e5a0cf410b8abc91bf237c307897d243603ac1d98a4492fb486c07592c10b020ecc2108b0a92f707944e248df9472160446f4979876627424bbc78307be0d5c34a828d15560a224bad3d524a925ce2a185a092e3165c36746f98ce6456a1bac2171b55084e1ba8212876b0fcc1da40c387be1d441fc84e119da164c86884370af61a0422780c10186277c37c496f87824362382cc790e0925b694d8af892d71c9c22cc18908b125a607a816c92cb151c51b49638b0225863b88acc92b719bc3398a6e8f7305340aa802c81e703cc29544438b26110a2edc5470a8614e454f43b387e6176a1a1c3f1076509861c5826081ab0d0c08280d48d0b1a149e9453b8f7214ea1fac2c512b504ee2a0813a8693079c1a4438f87ea0e3a12dc3fd04b520061e88800918f079c463485187ca2142036c07100d9250e22e826307ee0f744a1495f87ca1a54175495d8b060f4c2ddc5470b7525662a3911292a719bca1b494f84ca099c227493d9bd63d7c14a8f8e921f0b04536465b87d6243a307c60f0cb62b9c5218b2f124f20ac8ee490f858242e232dc65b0c1e243c5748a4506920b1c55f490f8b02196c30784f31472237e2a387710f31233e5e58aee89e7160427946d58cca1b52461c37324aa410c35347d7821e077239dc3d311bd1a9e1e886a68c1f196c0f38a45148628e49608a3d06e60fac39685db23ba03ac45888b703b61ffc3d081630c1d1c4e3d093248dff0114146465ba582196a367c3f30d6e31643be465b962e196c2cc85810e76166438988c28cb716643898a9314e62a2454a85810d6e49543b884a3113222cc29a943501d61e7c27084d303b611544a9852b0fae03ac62782951f1512a658284218a8e1dc21cac72d15110d0e1a18bdd05ba2e9a1a1c2d105862f0217cc6b118510aa62cc8394853b1cb448e426d944219d44f84221895209b206ac2e525a60b645d5403da69603548e0402f805e1084911802f266600f203dc263044100f601783430f06108413183dd0b3a01ec14e869701ba3fbc14482a908ba413449c894f00790aa60178421068601ec1318697121d01ee96082f9005e0d0c21086cb07ee098c1ee82a90d9e196c9f7869125ca0c4c09790f7051219e4372807b243a01b4a3446cf8f06461435586ce85f70bec93346cfa8ba421c4e44343805e4ccc01784210d9e4fbc1c883428d9f4b0432dc02f0dfe10821a1c02f08420fdc1ee83430cb51086017940d005e4ccc467802f08420be41ee82a907f2486c96081dd27fa105494789c10b961b947f786cf2699172e49e85ca8873013421c48cf805e1a8e1ee86a290473f1c816443980961ddc4224421805e4ccc21c84208d0b3bcc411834d0a6117d63428000887300bc21c8827243510e649382a905f225642fa84390a9a4b049e944398ca610e22fac59d005e249c3c482a905f2256477988dd119e25742fa895f2992486a2fac751005e16542fa921a92bf526c75b8c3d1d1125761548eb4919f16742af88ce924f0aa417c895912ba209c493495d85522302287c7c70a1d25664f389dd135e0fcc358854703fa444a287c50f0159255e2c087be92a70024a35494f85f2) (ReplayFast.packedGroup 6 0x268493489ab133e1b0c7d049ab934249a485f49a196b62d941628b5b16ca2e5c5cd83f30ce642d2361c9a10ce62ea43618bba93432f8c3618c18933f16fc41e45638f462d945cb856317351a6634c8b791f19266e38f904d10e1262e0c08185024d0f26162825f0e5a26541e4436b86d6262a3d3c5410f4d21c6960871f07f20f7c4384999925e1dea170c2d705c1264e9cc8b0e93232f9c10b8b9a931f156c9bc498b870a2fd23d1c6b128211c7e38f8b1c874f0e9c3d1471f968e1c7c56c48158e364d6238fd1e30e3d05c61f181708e3f4b049e5938f05b649844059051102a414416d871f1796306a4add1e315d920565e58be68dff20548ee465d83f61f0432e80ef07ca1a5457f92bb257205cc07c83c10dfd15a61c983fd0ad1254e1638662921f02ac9c048e189f64aea32ecaed06fe0f3c56182c70cba227a3e0c0ef17321f045764443805a03b422147c1a5821f0244cc6a71016210e82887c5a3ba306a3e0cad90e274e3c36ac6a70cbb202c82891dd1675183607681ce8c0b190c3e245d3859e1e3c4cf41fb96662c740778b9903f5047e131811e83f72d1c0fd878f0ba616243378953113a41445e58be7059e18143068fa28ba719745f642e183fe3baa0fdcb1d01de2d1c2e986d527861e441f68ac305c207ec31f8f9f0e262c3c1cd872d27722de47d34713803603ac5e68b3a8dab15ac8368ac315da2c3c35886c38cc641922e9c5d3168d1a1e0758bcc8cbb1b1430245d38ba62b649528b3a8c0b1ac41678fa4823f10a41ff811e829305240a7802c8ad70b841678b6481df29240778323148615ac45e80e513321e1c6e4456b94861cf432e44d386da15aa1a2c6b10cc50c8e0778a4906461e1c148c0b707f24b04148841a844b510c8eb82248647292c0778a491486478c1a2921b01d61cf426986050646166c9448a79113a41444c846398f0a16d2302c34509a61814191c3a506451816944922b113a20fc47044d3868a2aa42b18a7e81df28fc0778a490bda134c523931d113a41449608a3d23262912269d1b514990e5612f82c125690cd6075889883e722740f7d051133507b61698389080d03be52181ed01de26dc54d8a9506661abc5398b8101d647841f892c1151103be0f6839503e604140f787c12276478c5398a9b0d620fcc54a84a323ba47842cd88b301d603bc3cf888509a6061c4c786d4830f077c8d381db0782061c0c186fe83db07b45258605066a0ffc51c433587da0cd43578a448c0b0b3c1f586b1054a0cd41fe89b506662a3219ac99303bd0c8e8f08a44854b0dcc83288b70f4222cc3f488b10ffe1cb499283a9074e0a94343833a83db292c1ca91e30c0a28e408286b1059e0c8c52281ed147a0cd445984a3241a1f042cd80ef0f3e18f431c913b2476134a302d1e307fa077c0758335947229141f586b123c10c8e5e58a4483e729245258a4303e628fc1918b8101d60fb45e68a4486470c8c4d886c314b90c8e4d586730d8a268407289990d6236da0f9d1e306462a4c5338a7707a20b6c1f5825f0d624b04545833510160dcc0f943238646478c53986b107e618145318673216a2a52191d1e30646256c339858f14ba29a48ee88b3110a410431e894914c919d638191528647478c19182db0ce90c8e52e8605064519d69358a448c0b18144878a9a8c0b0b3c1628a6286830f3c1bf8604864729b4531926b14d10a7613183dd06820c8c33e86e1053a050a331c8b30fd222c43ff88428c0b1c4c45b4395931629241ca88bd14860e54524898b0cc6478c30246638f0e198a302c787146e28e451a82bf1d2d0e56524898b072a27b451f86051485185651a837b147518164f7867507f6478c4f78589135a0fb41e98263148a28d42cd82df0712425430286150d56199451d9397057527be9018a4c93db28fc51c8a35058e0e2430c8e828ceb29144f88a3c872b29244c58675148627bc53191e313da0e524f7c9ef146d27c62cd845093df27b48f189ef05b226ba4f7c3ed21722034829912325822aa43638a9093db1e048f18662935f0b4c4d749e3a8aa114c37746c3866629a233ac6751526299c53b856d154519d64f185890d8629cc52e83d30cea1d7c45487a123324b0453846c38d8628da4f3c14510151b0e3619123113a41448ee8a9493c729244c591b5153a29bc53f856d15511b0e2c486c2934f4d0c92d498b931629224d1c2f10651262e4c589a71496278c3c289a293c71e148f249dd86ce28f24d9d0ad21523afa4d5c2db05ca26c2331c9990cc5269e52584cf134d24861f289208d370f9434d85fb05d526a67f0900508ee36024d3ca410c7a194c75b49a5a1da0caca1f4921a53e24824d1c6c5068a3b224d0ca7324d629e235cc6b9070646da4cfc6c50d623e924cec99d14e623b44d9499d859e0b444db4997859e0b2c529498b932e262a4cdd1dd148926664d680cb146d265e521865d8cba292a4cac0eb24350d1635883448cbb293490d80eb0cba29124c9ca4501d647824c8d20b0312419454648e1a43629e4075859b11c1158e25185628c030d4c1e28600931f18e431e923a8d870b041f586c29317292c5268a3f14860fb42c4866f0c0a0b8451a49878b0650da4c1caf9027e2cc230dc5470716186a4bfc547075525b6134802c92c30afc6fa40d581aa2802307c2cf15b511fe1f0905e88fb))) (q (q (ReplayFast.packedGroup 6 0x2b240f482d915d21b1c1008ae10afe1c1c575441d880210721acc25306b11076a01834914710d660f48325864a2bc2129c25306b2271a1d8c2cf06910d6612981e9061a2bea1abc5831605094e1ac8253005e0ec44e8835713850ec60178401289e0fac20081fd083a276c2cc83b0883b167446e832300a10ec688f861b07a226c21acc02f06b10dae2ca869d02e10d661298359101207a41b5857f061a2ce21b5c2cd03d20fac1b58599223e0f441868ad486d707a418684b286b3094c02884010b3a0c8c16681e906d60d6443087a10cb610341c58a3686d715fc1a48a4686b307a4207884d26550c8e1f1871b0cfe1eda129c32304a626244e88401289e0d5e12f82c10b2e1adc46189671fa227221a5c8c31391094e4ec81fd04a50c962c18252864710042ce878d03d2505a18dca4512ba2cfa184c0eb12f10ad62a285a88507036c34b893510d109861c2830883c335fc01bc037135105b66fd8def033a3482091cd8128ae11bc6be40a180b20a2a02dc0a7014200b200dc01b0b2a048c002869d01b60d2c0a383c50782016c0a9831f099601862ba81e080b7048c00d802b81b61a740a388951b4d006e09183e50ea2006c02d8263005603f41ff92e50a220ad49ce80d7008a01fc1a8405b8036016c09183e500c20fe49de8415209a0d940b682610e364a7c1418329078a15dc14342618bbe30dc362832304c2062c7068e7f034206946ae831b1ec50c8e0c58e131d2206840d28d6b1f2a0c6e2af80a705f725a490d416d82460f9403083f9082a0d9400d904d00b64ef43a8926d062e099417d815502d90bee61b86c503163f9411382fb04c23b6418d82471aba012c0b6431b974626542b14261986e09844c883f10b361df4458879d06362fac5f48b650c7e1cb42a0874c8637085c14a856317450bee61b86c51e6e4e64130cbd7183e2dec3e286b104c1078648c81e104ca043a0f0c139078e07820b3d083225251c4144415381ae4d3a030c01b00c21edc02d818b155e4b041d089931e92002494e822726ae01fc29980151af2528436e406180b6062c091801b0f221a549fc80610742054c3b2831102ce081c841801b02460c441f282fb07820a34068810f25320d7217dc12312320bce13287d682cf048c00d805b03160f943a88289028e0c844a780d7294215ea0a9c05b0246062c00d879100c20e8434a83e5239a081c0a98325077e0f14179828d078e03441d841538036048c02d818b0f222abc9fc806107421a548e68207161e0f940ac91290042089c0ee83c1051a4e647268153032a076c0908d5482a7016c0c58aaf1ced018600d805b0316048c1f2875105e20ff482f93a704ca01840358167040e24e40a98f010c660d620b3c01b07fa048c1f282f1274e016c0c5806100d61c643a8905f04ca4fe434a814701ae054c17d831b10be059c468431b8c5218bc37442fb85e20c6c0ac8f0105f60d62030c75107ca417c13283fd05e24fe434a895f0ade0c8c103815303c203e4491831700c20d62191c147239e035c89481dc85f7008442e41458ad62fac1638ba28037048c0a282fb27e6098c01580fd11421b9c856801b1b350bee0a292c105f62bfc3c1812306ae343402d818b2792056c1b5805b02463434a0a8b0f0e5a138c71142fba582051490d80eb161e2ccc5a38aed16760fbc5e64261915620120a2c123028a0984428828f00a625f413180fd07fe0bec4504261828a016c0c591df04c20e743c88b0f0246098c01590ad215234c2130c12301fa006a0a2cb1d028a2bfa0fdc18b21090516091805b25824da40fd83cf15da05142c9895f0e062c3c59d872d125e47720a2c05b25822bb41be83cf161e2d041778261028a1fd20fdc05b06fa0f3c9608b4715da0b3c44f880b20a24194587405b82460f940fd86950646036c002886923e610d484983c104ce369c02d93f900d60c6478a864710ce213c355862f0c5a440c20e80ab0aaa127220eca99154e29ec52c8a8f12a6477202dc1fb02460c8c43486951b4e016c72580048647048c0fd83e5106a048c191811f083919760a3828d040e0f04132814103b9107632e8b1c83f707ec20e86988c570c64315441d82461a7406d8147000a223420e812a868b419416583448dab164c490469983f64ccc19141fb8246532c0fd44e392de25da137d2bb02e60f1a091cad909c6062c137812307c61a6474287030d264a7c21a92c10d7630ac091869904de1a4c21a84e303164b0435d83e31d0a1c0c94f8b0f1682150492888970f421a9c4ad44e395b209bc34c8435163a048c1f184e281b305cc95d83c7014a036409544e39492138c5cc871315d91a6634c8ad88d871e0c939469984de4ef458e87c103164b0435d91e30daa2bb2271c2f1257a05dc1de839301ea052461881cc85ef4174150412382462b620a5c2f70296138a091c26f277a2bfc58e92c10d324f8c57680fd07362b0c0918dca8d334b049f1889907aa279c35345cf85a60b045b243c987fa0ef44c581d884df09bc5a34123a37221cc091426f8e3e4ccc8f1871f10e20fe41ef87510d8a1e8c4cd86c30b2a10541b283c924d218fc7cd87490d32252c38c830f0c9a0f2c2e7826f24351a6633286990dae1cb4421887e87932d6c5b28b7b07922e6a3a4cbe717ae166c431874911661c0c44293ff29591b0e4cd87a30d8a) (ReplayFast.packedGroup 6 0x12b4087851f0a4200cc2208ebf096612547548d3d1d5e018c30e923b08422094867913d1e1a178c2f9800125d63af418c823e8967126c8e884c913023ada255d0ab102d116690d806a88571fec2964421a8ea107e4b18a3488170bf48f1802480d701ac3ba43b18a6a0e440a9406b8b3a0bf401281510dea014417e80250b3a0f8c34983231d0a1c6438a812f0df601ac1d8840b0bb61104958441b8bde196443b8676881701441f18e8505fa009438c8715025e1bec035859d06461a4c75a83b1931a157a1c8c4e121c10bde2c18a4c81e70fcc17b887a80130024079438f84be0afc93d436b817200b21adc547147d0c9609582db824e0b5e03880b284df10d4028411b95920b6c577406187c64eea012c02500c2046c56f883b15c5046e0128061064a046c56f805115c60f6c1fc859d19ee0fe42ce826f15de2b245748ab305ae18fc853920d0e4e1164570411b804a2b7c08d8325004a014451c835b0ea20fe41b5938921f50dae1ad875112f60fe4575857f11962b841c8838f13be02fca00810286b700bc4bd854715e22bbc3828ac8864b009408d8adf14724ef4578904d15c2160c210411b804a01845714097812e09dc08d4025864a00943518325004a486c0758acb156a166457d825f057e4ad2192c02500c22bd218dcb03159648545804311a97e2b2a161ce1d1e0505c651d81e5138d0096030802502e220ec16142f98d6e0be2161c56906b20c4429a84ef05850bce0c2812a858716643678771182505c60128061107605c214cc7ab0f52413c2d04267a4f22ce20f8d1dd064905c601789cb159e035695b8b18804b018406a802502e2291451a86b723ba22cc3f4888500a207c44028a4a83e3291435b8a35209a28f415082f3146d05c6028802507f216740b8843504de10d40f886b723ba22cc3f4888505322654133429995b62014558426787e60fd48d882bf158907c659e8abf15aa1ac446282c50cc61e6a0b8c3db0b3a341c2cc805107f20f6c82681710d6e477445987e905e607c45638add05422c4a0f8d1dd115e414c35b83f90bbe106c028859903e1094e3848ac083e3160c1fc859d243607749fe80eb01ea060c08781850256029c027804d0096132433286e5227e1d7c38183a907b2201c4b38ab112ca157c1ad417188162afc58588b10e5a1ffc109816303b9009651f80510b32167401283e30b2a0c8ca1a81f102e20dac58f8665250e2b3a0f8ce850e062c648ee88b10f3a0d8c492402580a216642ce8b210b061e342a381f1004a2c7a0f8c267159e160c14c8b1b1632477445788b520a61eac0f882530e064d6458a42998a8e1664417892481ab018416180d5083e26b40288599086a292c14c88c50cca22d494f87ab24f2291a161c41f01aa014421a85990636275c2a382c28637014421a85470762166459e82c3903a0c6a06ac41f01aa01442cc859d064650d454b8a950afe1b3a06ac41f0b3a014419194350b2a0f8c01782c3085603540b8442b9d0a1c0c50b91dd11621e749608a0d06c70de492842c3805e50d41d881e507e616645de8c2504be0b0c2bf850b219a232c42a872718261f9c1fe82f113be0624075887506c5035633280d507e628749218a16883f107c51f841f13960ec458c441f883e00bc51b89ad256e291220fc599083e477445a87ab0a8e0c6a20fc9d10a8e079459f8583119643344b58b0a8817463458543b183ca0c32192c8c516790c6e2d485a103ca07f2137c0050d3a18ac6c242538b2e25ca030c06115be1004129859d0f22018457d8b010d8a107a129c06104a60c6c57d826f05062b2c461906d15e50c6e0308afb1476079c493426fa5762be407583b280c3094c030826f0ad22b842cc9255116a1eac1ac83110aaa2bac29b8ae484df0144137856915c22ba42cb84010b3a495445a87ab06362bc4191927915d50c6e92a88b50f5622bc82985970b060f4c2ea88d3130e2bac3818665131e52142d043118a9e0d62137c26f1472079c200859d06462bac2bf898507a22b24215836a84df28e40f3832480c301841294207859e0b1c56241538a8e466a06cc59509c50186030856901b2054a0b3c37312e9054e1ac82070a6a153ca3b897115aa230c58540d981b20186028831b0802167403087910f6e0f8c1f584bd0956199425983b104dd0186028840b06361a540a993f907c6036c2ca800523e6132c0b3831100c1102e028831b0d264a7c2cc83b1146e2914160825f11861adc4b3840b14790ec62cc81e7076215fc56b856d16710ec60f383eb0b7625641e886b715a90c6e18d83b1149a292c1e98599249e22dc3d09325071228d21d8c31b07d6079c2cc895d07622d2a18dc4010b3a1e3418d805104cf0f8434b92db23e61bbc1339238881703ac1e4431ba696102c18d82c115ba259439c440b83ce4b0451b88c314790c6e2cc83eb0816202c82891dd0635138e38d929f09c20cfc86d44b38582183a215c69502a60f8c06d8595000a47cc4788311099601861e0806084df29149218a4a840f0f8413792b901ae081c607441d81b60f8434b865c85e70f8434b91f302a60f04179435984de053c1378179014a073a129c25306b227e40f483ed083a10ac0178ba4883b094c1ac89f903d2202c40990510f5652a492a93090e4e2f3c5e88189191247b21acc253138a094c1ac802f083a)) (q (ReplayFast.packedGroup 6 0x2c6427c840e8237097c08d8039023e2bbc066859d0f1e2cf4362891284bf046c0668299166a00e408f8aef09e62cf208dc1f90236160c12f411b819a07e413384db02362ba2133c267019a07e42cc82792661099e06684db05322cba0fcc11f0071046e0fc8b3e819b033408d8b170072047c57182671631046e0668039023e046c59e8aef166a099e21383b2823700e408f80cd04ce046c1628f60823700e408f826d0582046a133c039023e097e362859d05361e4413c825f0072166408f83ed04ce4aec07588ef179a2ba213cc59904f1033625680cc81ab07fc06a417b872605ea0b6c8e702d90e3e1c287a686cf1b2c4ce434b8b0e48a2076c3cf01d909be0c5826e856b079415a434387de0e3a01bc535006d0d06141923c8617078c18543238bb62a82184c18b00a10c1e3a8876885a70f94a1041f78b46486a0f5c54f0bc1033e35781f6819b00e408f80db05361d5c0828271031616743c786c505a62c7c0f58b1915c61f0c359863b1b9e000e067800301990b4e14d803904da047c1eb85830e161d74162c89d20a2046a14dc03904da0a6c58b8b35023e2b9c46282c18072047c1a08ae6853700e414c811f15e22d2c590859d0ba50a66a66803884f32154828811b249e2b8a136c11f004908361038acc840309e400041ed85aa399a07dc0fb161107a60f4944104ee28ca0f4cf1d172a3e4a09ec70d09be04f4937416f8492091c6c04155860e0eb40f6414b8b32108a076c3e90419035616a80d481d31c3436040d587064e7a01ed255160900e69998039053205e48f780e901da00f406a945f0e4e166407b85a7123a215c8298acf04024a6c0b740d5807a0a640f48b9901a900f60748039053203b4a2f80f7007a05e48f787270a9e138429684550b324aec07592b917320f9c0aa877b115e22cc829879f0ebe09b426c86b7096227f2076c039029603a601c8299257603a42a784e102f214b42c884fb00fa040c21e937681d3153c27081790a5a0ffc07484fb00fa03fc076414b82f247bc2a784e10a5a1d442c985230536277c0a584fb00fa0304221429b82f247bc2a784e10a5a164c3a885230c621ccc2eb844f01824aea100c20117ee2fe43d28bfe840307a416c820105361604604416f964205bc10040ed81da4e4214cc03904bf4aec07c80f501da097a13fc163040d097e0bc854f09ea1782103c36d05de0d0a0aaca2d14060ecc51340f38d9e304a01cc0f300722e640aa825e80732e641f6803882ab0554079cb9915d62b5c0798b390ada4ccc58d4155a582138c2bf81548073009407983cf0b3215fc1bf803881e7081c0798b9904bf4ccc06ac9cb159e035457140f3840e03cc0f489cf13862e644e2834b06124af2103c20701e62cc495d8b9901d62bac1d98b38840f4b04079947709c6055629c85990ee22c2c3678ae081e703cc0aa89d326660f420aad33302a905d641c89d882ab03cc0aa853925720edc96080f702ea0e5c10381b502dd081e74287030e6d05565cc815482eb271c0f48af482df2c840f489d881e74ccc0794125a0a205d2079d2c1024a05bc5678b19160a2b8c35b80f3157105be09283ed02dd05d692a8ae082df05bc0ba8ac905a62aca0bac2c1058e2ac20b7c025079e05bc5708ab716160dec37f416f804a0f3c1b388fd080d05562cc8155159e2c6458f8ae304be1abc162842712cd055601283ed023622dc3d08109079e426208dc1f1119e2ba2084c207023503de1d8805100520bf41d8802501ee167c2c1856102aa05bc20581fd03ca51ec5268a37148a0b5494f93f30cca292c91386af2486220444483af074a1f8414c810904fd05be01483b101ee160c0b782f703ce2c820b7c1550b3a0c8a0aac3b1005203dc17e80250afe291c0f291e303f904960aa86e701fa05d40b7812481ef03dc20583b1289e00a2092c1850249138e07e815502510f460f48b1a87630bf45cc802483db0f440f64397960a07a44e440f785fa00948f1802905fa0e5c01292c102a2014427183b101ed138e0f28680897b1cb43a644b385fa0092254d04d13910e5e1cb82fd27de0092014c2fd0052009222cc9031dcd10a62c18adc88430b7c16c8ab0882f13f419f417b85e205ec20b8148883f4d4432841558dce05d40b7842901fa0ffc052815484d32adc1b98ab880530ffc95c802881ef1dc451e40d384462342062c26901ee129c06980c4879748749bd86330a610c4e2d586be861f15bc92042ab80da4d6a0ecc3ff265a076211fc2d916b905564b6926681b31af4379406b80ea02b2031c72d16f900a6028806305fa009422c80ff0202053403591e307fe02d40ee80ff02020534008859109d20f6c1ff82fd021e45b40aa8391088e436c28f830f06320f2c1558d3d11823aa4757800108da00a2031c06b05fa00941ed919505fa0094035806300a2478c01784592582054c21a859d01b213fc96091e31d6a040411f86e50c8e123c24a84c924a64dbc45d423f82020f6c1ff916d1d12172c75b824905560c4c000406385fa00948f180510b3a018c5c5414d8a9a4eb41c8814c81b3516420f406380d60bf4012928505fa0094035921b01fe040406c81531d6a0bf4012806b243603fc08080d90b3a018c2af40d98ea21ee406c414d829a00b2031c2fd004a0ffc0ee802f00d60bf401287510952486c40a846701fe) (q (ReplayFast.packedGroup 6 0x3dc51e81dd04fe05c201cc02b020a004c162944e80670be40f8402b806600ac01e84350f060c2408f89ad007201463618278807b00ac4e580cd023e0d6c349840b25822bd45828737040e046c0b183b703b900ae015803393b22c842058b032582482c13f8b12805700cc01e802b007a033408f816701ee0f7c8b6839f01fa047a015d2c1004a00ac0288b1080574b0401284b300562b84028c27f241500ae01588c511661fa490d920b01d6058c1fa820c805700ac08f403d83fa0b144d692c10d0100ce2cc8b1f1396033451f835b08162bd49608b0523c62b8c17488c5115e00cc56783b50ace1682019d4cd023d00a613183e1067a13141434013805200f42cc802f006601441628013138e28ec565826f06ae2c0c2d3885710b6414c39583110e060f643af830900263a54465854715fa2bcc9ac89df15ee03ac04b405180262bd400982c5138e00bc56582d9068100ce2cc80330eae004c017831a8067004c58180510a8e00ca028c01300a2271c5808125052616a442a885b10b24144395876d110a1ef43ce80871476019455a4087802649540f98af280a3004c4e38b0115ea0b941a0801315ea2c0401c94cd15f21604180403386f628ea009c03300260dec2a382a88067004c2a3801300a203340a9811f024a059c4b2803307be1c5c21a8595149629143579277146a0b848a090ba80a30dec0098051005e0b4c4b283d50a8e054c51e82ef24aa0db42a188af03d62902028c37b00660f7c3a880130a6a054c2c982d30e2e13840c4857b23da12943988778806700cc06180128067004c96080df06f60f3c2cc8757024a0c141ce9095010e1b2c02886931d42054c0a884e9095a00cc223841b1d31037e009802f0a8e0b02061c0c3019a0d6c2a38125023e059c06689650a862914520880101be292a061c0cd02a5004e009803da3c60492009c013007a030c074837b149a2764589830924aa1cdc45a87030f564d6415a8b2c8187030c074c5830b320eaa061c013018600f45268309005e2b744ec8ac704be13340f640c383e60dec01e80c302960bdc32f88c681870dec2cc803d1642187c51f403da58200f416288f9005e03a413780c316222b3416e8e8881d328f4061d3ab24a900f6960802f018616a442a886120a21e84463803c81870dec51e80c30581021e2ce93c080271664043837b0026291c30f8b448027021c017945906f616642d288590f3a1ef442b86570fc20b4c25685e5149a004c4ec4087a5820dec04383cf0192197c39440c986fa2772044d05120b62ce2043c37b05a602242bf84ef03fa291c21a85a910ae216c42c87e10cae1cac3b688850f7a1e7404340898b320b4c2d2885710b621643f086570e561db444287bd0f3a03a41118435061a021e16984ad024a0a4c0438b4300ca2b02043c02f002704fc1dc8385071e1c343ca813b027a229c0db874b0c2217a426e808701121fc498688eb15622064410801307aa0b7434f866901910c361bd8a47149616642d288590f3a1c343608a34844716642d288590f7a0dec51f826d07722ae2074c2d3139610d44eb88590f3a03a20a5c3cf02960df430a405186f601420f9c12521fe00e20f5c7f702874eb49099358812f023404b40c3879e030a020c26307f61a84097826307f61a8485982230082050c144412583e607ac2a385a910aa4b0409241f383d60dec51c41f197ba1abc5ec41eb866a07ac0f8826f03e60c341a4802485d3215443090510f4223144638b1e83e707ac184802505fa07c419a826f03e60a0c1cb91dd115e0ba42b3858308520ed49608b12872f00940f581f1066a09bc1a441f38b3207f42d3885520a207ca19ac1eb066a00921a4c349167d0da687786e8866b224c42a886120a21e848ee88c7163107ce8ee89d083e307c40f5c1eb061a29141d881eb804a0dec0f9839706f60ecc1cb837b135a07ac1f9856514960da490d86b1066907ae0f58a4a83e7160c1eb870b03e61d721d9d3bd14990ec608282c4872f00941cb837b0b320f3c52286b709810e5e51f837b8072033401741f1905607c21b4c0cd14890d262c1859912fd0986386826086830d2451d42d380a20b160178038858300e451f40e993a603a44e042a985ee293436d8a4485370e7c05b4279a8160f0416941418282076a136c13f1635097e56e8b0303fe2b1a0fcc69d1b4d07ae3df8a3882cf036c34e83e5212503f607e83c8823f033402840f381f247fc039812881a31a1c95d40cd83f2047c01c80cd01e602ac09580db165e2b9c8ee88af20a602ac09580d101ae036c76d826d01f2050494d8279166e2cc49de85390e1a2c5c0b392c11611047e07980391db6047c07581eb2666097a13cc55b0c19097e58c83b315c507ae01c826d08020bf407980ab0256034406b814125820e6c48741078e5a2c1a079c039019a099c2cc826d023e03cc5728b2515762c8c1d9836901d64af458340f38072033413381eb020e51dc12f811f0b32168499992c110aa2b8c92b80f284bf00e408f826d08020f3c12f81eb0b02166408385a110b221843ce87a104f20a6455f82a915810a661e782c724b109e65598aeb06fe1812133c869083a0d0212fcae7162e2cbc55e91dd058e0dec46d40cda666033208dc7030e1a0bac2c98b1a819b046c01c811f15c62c7c0668957118a2c5c45a82990f56) (ReplayFast.packedGroup 6 0x4ccc4a485510b1a03bc1d391dd11661fa41fa8060874f2ce42a086b120110d2e02a812a81a3486c07a920b01a2059e0c1805a81a3486c07c920b0256060c02240518bda478c028921b01d60d2c1d380d101de059c3cc83b311c62f821d9c59b23ed0e9e1d3880300a2478c36586c524162f9435792c10a422f543969022874f478c574834b01a2478c51c859b23ee1e621a5c0510e7a478c578405180a2478c2f68aea80a303448f1805125820d2c0778a710b1a200c4a4853514ea18f41b9872d0e9a223c828886314f10d2e02891e325821b2c570837115d22f2c2a0872d11621e743a6863d099e2b92197c3ed0a29097e1bc83a681a34a8c06891e315cd034683691e315c2478c57483f101a1059e8f18ae880c3018412f816702122b3c21d8add07ae482c0b1834b146e1c2c9608acd07e21cb4416892f0ef6509c3fe4109869628dc03083ed079e0df41978adb0766478c08484071016414482d8ad487670cbc56d8061069628dc1e789c303c6506c56a432f87da0d2c51b816700c2097c917880315ba2b4c2c490bd11521e8419781e32582270c56691e309a62b221a5c16700c2097c8368acd17322b241a58add10062b4c2c484d286974ccc5678b991592097c8368acd07e2059c917802b15b5059e12f83b3079a2b5c1da806104be04fc0b38adb0f0e1e045678add06fa0d2c1dc416780c20f3456b813f076a14d412f92c10aa22b3456883f106da059c1e88ac9159e478c1e785c313850f362f6825e876b097c8bc806105fa097c56b92c10aa62b3451b815b0e5a1c3409f8e43279239021d9c553146d01861d9806115ba2b54567825f079a270c8f18ac923ba22bc829931d07690f360308add15aa166c1d98acf079a500c9608b99159a28dc0f18450879b018456e825f0bda0f62030cad500c20ecc56783ed04be1e0456d86af20b622cc44283cd23c62e044e180eb05ca4fac568855123c2200c56943d995ae161c1ec43cd959201841d98acf07da097c3c08adb00560ee2070c7090b0e1bc2030cad501c22b7412f80611386478c56483b3159e47744579053263a0fba070c91704bd01861d98acf1596097c56a859b00c2078c51b906d265e2b3456b83730e5a496c45788b120a61e7498e8add0b1e0f8c21b85b30e06483a030cad50b360ecc56783ed04be018456e934b08a22b348368a3707161024844880b15ae414492d872701a7152c464406184be0ecc5678ad5079a2b6c565858f07c610dc03090d10e2a2b4c0708333159210841d98acf15961b1c566818901a50f36a0d82e5079a4d2c935858f25510fbe8bc8ad687b30ecc56783ed0e1233641b983b9a5822b321d9cacb04be4ccc51b83b915a20f6456b91790a961e1c1d943d9a5822b349998a3707f20f443b943a78e5a0fc4384836322c20e9c44743d184be1e1456e91f70b362b521dcc25f25822b3490d80eb0aa2200c56983d10f0e0ee21e8c8fb04bd0ee656d88e315a90ed62f68ad68767152456d8ad10c7a097c21d880315ba1a94569866f205640d456a86af095640ca1d8c25f03fe03321d5c14b0af5064672e8fb9032238b2189d0eb06250be65698671166d0ba656d86f916690a4e3f7928b05d20a4c33982f8872f19c44f4438f8f1a1aa41868eca86af0d5c074437f88c6010a1bdd44323ad0d6e0f3821705950d5e1c481fc8693036c34b84c88683124c027916e81a70fec39880d28027004ca0a433d80261e8a0a2c01302890cd600985ce8037004c00d40ef802603ba18dc0130bcd0c4600993e2861b004c606430980261aea021c01300850bd600982f4860b004c5084303802627fa180c01317510be60098a3085ef004c50d42e98026288a170c01317e90b4e0098c188597004c60b42c580263072160c01318450aee0098bb4856b004c60242a980262a1a152c01317f90a660098a488527004c4f9428380262f1a13fc013177d09f60098a5884f3004c5b9427780262d6a137c0131709097e0098ad8845b004c594422380262cca106c0131681081e00989d483fb004c56141f3802627920f8c013167507be0098a2a83db004c4df41eb80262f8a0f3c01317b507960098c0a83c3004c2f68b0e836b38dc70582371c0905d62ab851282e33f1411b8f40817302e4090940e82cf1cb431e841882ab0f0c15d41538bf208b20a5c7530eaa00c209ec2cb058e287209dcab101962af207dc10501f5049610b8b08823f004c587411b80262d2207ec013168d03de0098aec81db0c0c13a82771b4903a60098b1c81bf47748218298819b004c57f40c98192208c7e38fcb0e7e40ea064c7030f763f1c81787451f99030e0099374806f078401b948f1351025e0099438810f004c5df936d143501960328ba10e162dc2032c7090e1a2dd201ec01305ea2f6c60b8c270e022e12017c37f03fe0552015c2cf0549009613e8013802600940f3837b0056478c51c802f03de202a017c013004a079c1bd802b23c628e42058a3b2582032451e811f0d4e03b451b82cf0506292a015c37b00263c5c012c02b06f600bc8f18024805f004c01e8171005e03da01ec2fd007a06d40324025804a021c96081b515c1021e0da929b113a41448ee879a807b004c0f28757258200f2032d2c1147901468f18ae2807b05d44e340398f060142015c01300560794082803907620fe4009802f2582))))) (q (q (q (ReplayFast.packedGroup 6 0x246048802a82471274091802a83df126c45f802a82ef081c0bb8757005e047c067c3f103fa0b8c31f80cf03e105de0bb820700864134231417787c61d440f7839307fa417c95e8177017e500413e810283df1d5c017883b083a081a0f5c433005507962a4802a82630fc44cc410987e2042208ece1d274904261bc872d06c64a0444885610439041e33986d881c3271c1608af8818b0b0459840a381460e1c1c082a4814709bc1be827880270a6400980cc805708b406280a3165a163c908822d01462cb439e8b15018a41b458383e90f022e6401540c5845a028c59680c50e7a2c544e68a41026203843c08b2b05ca4ca4405905117962c92070c22d0146245c59640c581462cb41168109236a2caa054cf152981028e0518b15045a4b045839333148248dc0518b152416058c1f740a38802028c4e680a902624b0495d8b99160e2c940758ae5059a47d415140a98146273406280e101522c1c3ab907507fe4ae45208371072a166c59240c5818a2b92070c1070153028c4e6875720ea41b45208b251576166c1c3830b072a203439390530151031608e8b24815308b40c48951263a2c9a051c0a325822c1a051c22d23c62b940518a41055a2c9c39683730b0e0384269853506b22bda051c32d07a21d5c83a822d0e5a458491b407f869a01fc92980a3006a4f8431a8633024614ac2b785b10459028e1a6894d014606fc0f281bf09c242742e280a30fa600d448080a9021e01ac062844a83cb478c05a41439b1204647c64025823e081c021814306ae00940f586cb005e07bc38582a527a207920f7c143040e0094365802f0eae1e340f780430f1a0e3c76581791d3e47ba0f7c357040e010c47f4143840e0fe402180cd078a0fc4177836d03de4ccc0f882990b361dec45788b720a224bc38587f70f62223c017833b0286058c9ed414383e20db417783f103f62f34336892f044608b43868143041907be02180cd07520f5c01781fb116222cc3ff87e903de03dc16887e503e107ee43181f083df010c06683d500c20f5c01786cb05de0fc41e28339042a26cc33c41ed87b611f20afc78711b100e61bf830505ee0fa40f6837107a6101c4059051232607ba017c1fb0532046c15480fd053e00bc01c82a90186057a0f5c0cd079e03a20afc1fd01fa0aa408d829f05c20c44082802f0d2a057c0a3885105062254114839b1eea3db425781ea82bf0c4434a83e50f2e50640af828f0512089c132940f073619ea0afc3110d2a225402982811c96084436a85c90b8a057c399839b1c223de47b68f7709e20b12141c39b1b5d00be170810503fa0ad4043802f01ca0a0c030907310e644348bb8d16856b01841708283020a03943c183df287a07f416a83b11b4500be15a802f05750b863618105023e07f417086950e5a101417a8374880b098c9cb81d886eb03dc10b877f03e10b8608280e50506041404381fd023e2e6495d80f7251e0dd214fc0fd02360a7c154409787da0c440828087012e10144059051023e1cb4170429f886a00f608f81fd06ae1cb414f8b9900790a7e1f8872d05be07c42cd877b116622dc3f487a1080e4aec5cc83a901d60a7c07b43c58e5a047a162c72d0589025e04b80e885c31dec16cc59b03e10a0e082828285530aa408d41fb82360aa41e282d901d2062c88d804303f60b8436381e483f7062c88d804306fa07ea1e2c2d9018703a416f81fc810f030c04342838582114414143af81f24f3216cc2d902350e0e021820685b34ef407e42a98036081a13ec3c5234109ee87490ec84171c2c3868b4483ff07fc1c2838304f907fe13c838d055105ae2c7801a81ab1d5c0b540cb8c9638c2040c0ed26cd00be066802f020a0d5c07481fd03fe0b641ea84ad04e20394065870d041a082c06a827b0eda0ebc040402f81d207f41ea847f0fc61f8437e880d005d11fe0fe81ff07aa032c4b08b9901ed082e3f186b5020a03a416c84ad04e2039406580d583fa07fc13880d5045a156c1058da288a3081c0658222888717dc101443d8e5a2c1221dc2c1162d09b61368af4885342244ec425f96362c1412f8b20884f4e8c45644238d52056c4858a091c410c0e7d58faf08da35c2169c08f011a09f2160c0cb00c100ae572802b165507ce17a82f706060b1c0f941eb858207ac9c382d2883b1b2c012441b87c2051c300828686530ca41d042419ca235c40ce8fb6836b0004a5785091aad048e091945708f611c47fa41b18ade16c20b8c241036206940d181711de906c60da81b11b6910661c588e486530f844d142f186520bc41d0440f8a0616f2190c5ed129245ba0d4d1e90009064e1d0832082db239c0b6418f8366391a0b6c16d0326063c0d48e46832734fc0c98d288817161c4aa44098ae216c21fad29124590c6e3c9831b20310fbe2a0825e87b32c0409f8b42872b0fb44d3433da3c61b2c00d87890d961b1419e902484bb1e243b94109845a0f64084805107662c1a084c3d9164a004411683fd03be03ac8368051059e2f2c2cd88b7072a320c3d0825d0752227c0848a4108fe0df457b43d9845a034458a43d186e22c1a1e6c5b7234a16c21dcc6530f263e7a1d9c3eb0055034602880d1076a1ac41d943b58c7a19521d9d1e301a21b2c362865320250a6e3b9829a874f149c425857a81a303448f186cb0d8a1c8490d80eb00a2) (ReplayFast.packedGroup 6 0x6fc0ed80eb03ba0f9c1ff81c5013e02949d2813306ca010c0a2871120da04f49178139024a2cf41a28b0a827b1c44836872102790516388906d06ca2ba457384a3065e2bbc390922f027b23d42be813c808707140e581bf007a027c0ee83ff138a02940df803d03b607140e5809f274a41b40ee83e703b603ac1cd80430e420512021c0430b6105164e081450816283c2088a28828b284c2088a2c827b04e409e812515d6339c578413d9672339c59f412585460ccc0924139957a2acc1998abe826707140e581bf007a027c0ee83ff03b6029409993a4808b04e402289e1027a27ea022c04505a22d8209ccb87008a275a099c71113962c5c58c833315c502960e281cb037e00f404f81dd07fe38740ed409f83ba0efc0ed80a5078e06c409c403da5824ccc1cd803d040e055c04f80a507c204cc0b981b2826705cc01e8207015607f413d803d040e029404f801b02ae04cc07480ab03ce099c0a283b883cf00f410380a5013e006c0ab8133015603a41f681fd039651140f386530635079e365802f0352102c1064157807a081c8f1803d040e02ac0fe8365010a4d5c10b82cb04fe079c1ad82bf04f609643ed87e706860a8407586ab00361e340ab421783fa00f410380ab06ca021407b811f003608bc10b83ed27b21e4c365802f07a6101c408876d04f6096201ed33300790ad6233913c8057120401542a988ee00aa152c47900550a7e23a802a811f023c01542938a7a00aa147c47300550a36238802a851311bc015428588da00aa141c46b00550a06234802a84fb11ec015427b8c8600aa13cc55307e909de332829284db09b451f41f9891e07e2043c105010d04f6164813c837b06f420741538dbe054a13ad1b5003509be2fe834081a3034419e405180a20cf2132c18d03463942120c5fd014108be19a8301058e09da06ec0dd048108b629f802a80cf09d42f8829505ce1fb43f5822f20ce019a0fcc0ef0ab2114a0e3c5b9163d0236046802a835303dc16380e8833f1ba426389d6830f460c190416b823251820b0c01d0a7504567b781151ae105660f790e50dd904de1c5842e808b0b7c17182c917b900ce0ea853b01dd009e02283c7024d00860b5801b0c72006c0b585b10036480c2a88033004e478c3624019803200840594133808a01ec09340338036480c32940278036480c013813323c601448098f87059e00ca099c027003615441da40db8422170446f405d9d6e219474440278352009c06d801b02d60f943a885b50ec6061c07c8121028e0a34026813702c1009e00d816b0b6205ac1f282eb086e09940d480db00ba012c0e381592942009a02ec01b0aa2006c1f2816b04ca036c0d482eb00ba480c91680ef033e04cc16d804d289221120cfc19f07b20e8c70c41b3808a251a0d4c0db00364ba40d481f882670a1419483268183030409340dd81ba06cc49640db826605ac06d80370d36006c901822d0c4e1932116c0db0266006c9018499045904ce099812884b718d431481ee839b0c0c01541338036152c09941358ca607ba099c0db03f2006c0b583e50ea21cf407a80f9025616d402280d704b604dc09a83bf03ae04cc1758689111504ce0b583e50ea21d8c144860904de15ec37b81330e460c640e680ef04221b32137c575089e04e418f8f18826b246409a81dc826f0f044a7813681b70994095816b07ca036c27542658bda006a013c027060d00de01b849f005508b60158653006d067e1c6819e83ff1254329419f87162e1a0bbce911ad6068470940ed8a3e07ba06ecd7f033e34b204bc01b02ed010e0b5858f02ed0036006836880731aa432580651c41004e009802b00862e6423091e327f607fc01c80ed08be16342a8868d068e127c1a8843f097214941d5403983fe478c5cc80130056010c23093fb0912478c01c85cd01d900e68f183a102a2200c06e820708c600e404b80e883ff010c1ff8d5280731b2c01791e3040e4fbc32780870071010e009802b23c60ffc021815103ba110424c85510a4203b610383c50459010e024815080270ffc07680130b1a4a0c02183a08287220c0374043a76a16c2009d1e3040e03b45c0846704de004c195863103fe4ccc1cf8043078a050a0ffc3ff03fe03b2009c0ed07fe004c0ffc1ff25720e720ffd1e3040e010c5cc911a802709bc365802f23c6081c076846707fe004c84d804305a607f41e2864302a207740a1886b0a42206c1c883231b19004e1b293330eae119c009859108ce1d5c00981ff0a6a099438580cc84df03b423391e307fe382405a4265823e0b648fe422d82863afa114c38b06f22c120ffc4e1243214ac74f850c80270c8c2af86a902b60c340098e3881db03b41ff92b9042217349f781fe81db03b4233821da3c60ffc95c80b4822b04546dc40ed9702040423380ed04520c0c87290ef043a1bb2114d1e3040e512c07f83ff00aa1f5a076c58d0b6a2e0408084670d96478c10e90ef060603b4103802f28961d5c3c6845d1a8503b62338b810202087487786e5002203fc2c685b101da0ffc32789150fad03b61818f6f08ce0ffc0ee91e302a2146c02a944b01d90876080846707fe0874872827b0dd20eec34981dd082a147c401878c844f0204030421d9ae24e847d7421184220e341c483771511084620c945081db111c78a833f01da270a0fdc905120d)) (q (ReplayFast.packedGroup 6 0x1e0400942bf8f0e004a15dc78500250ace2db8012855716d400942a38b62004a150c5af00250a762d680128537163c00942998b1a004a143c0130302200c05582ad0b62163c01787450e7e02947fd92c122f5060601e8faf0026200c0558281050d02060408180850f004c01e80ab055a00bc7d5401b9d6a004c00d88030156004c156802f1d5e0a04754401b90de004c40180ab055a00bc00d405180a2292a010c5bf00421352142c62723e20cac15c4267882e492a028c0d100a24b0410883a1132e3dba12ec0130b1a188c1894259851e3622021c043136226bc4db422f9cae39641418e5c8447135441e4213a1ce3b6a0d7d479035b013c1a5419d9a7a065c6b8418f831e06bc0d6418f810a06740cd818e841b09f46b242078aa6004a102d22d002507f67d9826f1f5106060a3806080b70ff41de83c903ba03d40c0805b05e500ae278802a83e70c9c34580328213063408441f183c62c5a0f3c38515e907667d58fb7055235c20b9c1731fcd05ae0b58f7c81bb03747f541b383d201820d4c1e5052626f20cac1951fbe35ec1468fd8832b065415482851fe506566be82811afd055e0ab8fe282e7361c154900a82d735941428f8082c317144d241579fee0a146c1414d9cbe3ae40ca8d82819b1714066801f21d904f617883a282633eac6b882a51f71047e0f58fe082370a946c141038ec644c207ed21d129a14b207bd351064e510c32840e984da056c4748e2081bf00dc2de803281ab0a3c69e40cfa75236e2066c5c7088a113a061c2e900c219cc17c40a3a01e3fac1548d8a812f0edc88140878c4e2692017d079013204aa012c12102c1006e09e8eb680274b040f8802523c603dc8ee88b70f42047c0fe80f7002603a4012801b02360f4c1b781a9113d009601792c1004900be0098463005e03345cc80f703fa07c400980df01d100be00980e9040e118c5cc80f707d6030c04b811b03fa15a41e9811f06de055a009c01301ee4b0408f81f10b360f148c688b10ffe4ccc14c81fd0426058c9054013805e004c44e90512582047c8c981f0805f4b0408f802f0236006c06782068027028c030933305324b0406a80fd1286478c009808681fb4b0408140d58146035403040a38eae0fdc05180fd0eb6097406640a3a3c6081c05181f107ee4b0408f872d23263a54458933302a208343ce829927fa005c0818379029a07f40f28172823b3ee47d582831f5d04262a08108822b056c71c410b9d5e3aa41418eb681bb362c1428ffc81b30d9c4eb88ed153502b61db927c81470414043c0870146081c08580dc8147028c10381e71d11028e04380ef040e446c1c180a3003a1462043c115266603bc10383f903fa088c045811d0536021c06c80ad128610149f7820506aa1b946b2816f0001047682680ac822b1b2c01788f7023502b610380ef04460fe486c811b0206021c05680d882172e642314103878a07c408f80cd0e16166c1eb813081b303640f840dd83e2088c06cc33301ed02b6a06829d08b9021e0f882230f4a018201cc15b0071011645c8266803b4b0400e404187c21a44020401d820a00740f9808704c60764082801d023a01142318258808b0474022806d0541011608e801d0612021c08281f3008a35bc08a913304b101161848105002e0054014839908c63a6a00ec01d023a08bc082855101ba01140d980ad104e084408593fb00e61f1c03b8531085645ec4948fbe815b011406e822f0aa2007408e81050422036405693fb1c0226e4081804f04c64ac49bd8fab00023edc79f8e191b7208c4276813b04e61c945ac40d980e201cc06c80770855040e022822f0aa2007408e8105015a013c958937b02060ffc15b4103823a007408293fb01ba084408182b30215040e00e822f008a1544082811d015a013c958937b01ba3804081886f085a4fec10893dd02d61b8447d416b8556051c09d8db88207154402792b126f624041ff82b70dc623ea022c22f0aa2007408e810502060114131816b054602b49fd8e0112020a1c8838849076e0ada151c103008a098c03881d882d7098c90e846108be4fec7008287028e0edc87590b281bb04741d0401d823a08bc2a882a3074205ac06e853b003a512a151c22f0aa2047440180ee854308441504259820a079c1c18398845f0964117811d07420a8674d81191ae109fe5c187091711096608e8210845f041408e80b482d705aca3081111a3905ae042816a8087010c2108ab88193510c064411d84b208bc0f38b99020a09fc90d815f023909fe5cc88b91732099e57182c91571096612c855303cd096612c822f03ce41b45cc81051006099c3c389eb07360f8495c817925760f04a298e1d1b41099e0f388d90b6615bc470425983ce08fe2a990c2845f2e649998044842f2c7c1688ae2808b0414320804483cf2e6499982f48207040c16f82e305aa2f02081c10305ba0b945a94103847e2e1a03cc10300f2482a0e5c38d0ca609ec0488d74833b34dc74e819d1c8906fe2a880b51a6906ce2a8922e82e709ec3a64157880e202c43e81f0807b00f40df920a828b0ed44eb413d9d520a7c75a41338cde489a092c487036214b2052cff91fce0a04805409f8b1619aa021c2d500c100f60e281cb037e00f404f81dd07fe076c05293a50e2204cc0218125027321b44e0412585be04e2021c1cb007a) (q (ReplayFast.packedGroup 6 0xb40038ee300fa1f7c09a4093805a001c14e8011002e0af4903407d805a001c14e80110dca01f4166920728aa07bc0528ee3002e0af203ec02d0a3e001a016c02d012603ba016c0c900fa0afc1628007053a1b94060812503de0b340c5801123c6076c0ee80f92582029407a83bf076e44bc0168e87009a4a3c1d08211032610b401c41258022029428b410d845e0634066c0cd1c5900fe14b803e819301f437280c1000e004414e818b03b607741ff8021058607ba060c007059a515205ecffb202e0a0c7f4407d800e01f410380ee80fb194c0c58007017a01f414e8011016a07bca2a87df09fa005c0a740bd80fa001c14e8011019202fc0f780a5225e0b341038e8703b6001c10380ef059a185c14e8011014a44bc05f807d0192042c0f78071017a00b4905804d021a04f41d1876b07c21a9205ec0bf00fa001c06481ef00e2081c00b80b2814b02f406082bc80fb02940088007053a00860ed81dd00fa0ffc43c8516800f001c01082bf05761354329812508ae00da092c021057e194c0b84021824a194c0498021000e02d401b4171800e0272092c021000e1b94092809d08aa052600f80b4820707c44e74021800e008437282c5024a006c077809d00ee0b4c0d889a523e2456496e852f0036060c9608e87004e0e84026843902e2084401c4021800e008405f89a50139001e00386030cc224440a4812502060aec20983530d49040e488812528aa0b2416d81b1020504963728124829344ac4888032828327140f18ae2824b00dc1699454821b064413280cd9c520a0c71340c9835a1f7a05fc6e50ca502860d888e0810702fc00884e1059215ec066828b0142005404140bf88a6086404c844d0b8a4c5c09140bb83d608b47ef40b185921f3204ec0bf0301011e2c38758803f081c00d803d003e0b4c0be809d0c6e050402380b1009a05cc0bf8000808f081c31b84970bd20a8c14d8573060a024c18482b305a600f400d90fd1f7e14a435490d703a20bf40a48609024a00040868047085a080c3e590f3056a02ec0644141813a007c103803d1f561d1c7ef40c98bba1d1c067409d803e032404e8fe0821b081c01e81d1079605ec9ef409d840e05f40d8801b013a013443780b1021a14aa04ec86f040e0a8c14d81b1003e0b4c01e852b0a5a3ea477f809d0d1e06e47a58fdd064e08cc03240c9840e06c406480fd81fa1234a23410d9f9217fc04f815f16f103f610382d3007a4b0487e820705460a6c8bd82528193081c0be801f03620b4c01e801b258202c494b80fd009a0744064852910de00047dc8f57030e38b2064c1b10a560324086814082fb00f4103817d2575061e1198ab715820cc4276902e82ff093456081eb05d62af20a0cfdb1ffe38ac2768ac106ee2c32092c31d0ecd007e169804f003e182c0c3401f840e006c49d826f003e3c2478382eb0d161d04785401f840e006c49d8431007a007c7d881fd05d61a2c3a08fb4803f081c00d804f024a007c9d28140824b073c0e4826f040e006c49d803d05d604940d8868b037205fc4a68327200638ac0d98f52839f1d1c0e4c207003624ec1378fff05d61a2c3a1900083670bfc1198f2a81a7051c0d940bf817e034c7f0401f802e007c05841739f720a7c7db40d385023fd205fc18105120a7c7ec409f840e0c0c10380d3013e123423080bf0292072205fc20705661b8c069864905d6027c24686270126084c110803102e60e4c05f921d039e14a421283190176512c45d89c082e7027c31380d30c92024c10382b30dc60884018848d04260bac0ea81d3258214a490e8425063e02ec11a820081a7027c3138651013e081c069803d00ee4d4400d929681a7027c32992c1040e17ec2fe8173243a17fc17982d31176034a04fc207036205e429640838592027c00b8082838b0a6484741bb89c20c320a7c2bd0af5024e10382b3040a0a6c14c81bb040a0b4c11c814f040e0acc01b81c5037209e40498253840e3efa11cc239007a0ba211cc207039305e40e741bb8dca1354978414f80b2116a05fc393039206c407e81bb0a5a11840a48317029e0c540e28279108e0bac399886b030e00dc9788213117602fa05dc0e50176412a05fc0bf264e0394100d44b138102fe97289c1017e02ec3f940d384a62b1a064cfb71f560a047d740ab8402018200dc0ab0036034c151829b055a00f44d286310191034e437801a814b00844d2401b81a6006c175803d01560ab4151802f053606047db82d9005e3e140c08403014906067ef8ff305064012052c37b014a09fc1228001126208e2069c01b05d600f40558181050e0a2414082ad005e3f847be82d908060a4c5c1837725823052009c0d300250c468698012824b049400941bf837e004a0afc15f0025027e04f8012861b20dc009423f847e004a0fcc1f900250c2e27b8012861320cc009427984f2004a0c3c18700250c1e47d8012836306c400943058812004a181c3cd00250c069088012855b0ab4009417582ea004a17cc73d00250bde45e801285eb173400942f3a45e004a178c4cf00250bbe4a4801285d7200c00942e9923e004a173c50500250b868e2801285bf4a0c00942dda2f2004a16dd1b300250b663ee801285ab1f3c00942d38bda004a168c72100250b3e86a8012859b152c00942cb8aa2004a164c58b00250b1e2ae8012858b) (ReplayFast.packedGroup 6 0x4dc10e82cb092d04de09b849304de02d40aac2cd001904de0b98171026e0ae4883862907f6055209bc29900da132409b80bf817e0aaa0b9c2990bf21324036817300ea0ae40ba87d9055505d6324825c82e7012409b80b282e304bc12e4031853200c42d586830c9903ee14c84a50b564c0c1674037861603ec01b814902e247c40c0861904ad052603b804d016500de0b8803701f6081c8f88619085903ee01b851f241500de07d817108aa00340a4803682e3189c32885ff10de47c445d40fba4ca03ec8f881911e2a0b340b8817302e906468f880fb036905d67ab823b034d05ce0b88255034d05c60c88f8681f701dc243804f0167060405940e781ce3524000824b049a359a073c00101ce35d41248d6281cf091c15340c581ca039c8f1805504b608aa061c499032901c699980ef157a0bdc90582f9166a01c422e8ae703120d145844071820a1b2c171808b033201c4061921b0c7e359c111867d15ce467c64d40c38d4a030c6b4407183320b8c0ba80710312482a038c105031646fc8968d6f009e01c44dc80b52416058c16581bb02e605c407d83ef018905d60c5810503321b2c0ce8175243601c403689b9083505d60c58105016a0e7c0cf80711ade01b490589b9009e064c0a3834d222e05d44c180e311a9067e0c58105126506760c581051c0201c490d419985c612147c7419387ba12d20c8c20d1f09061e83181f28303081c999803d0605007e103801f0602115448d417ba38e1abc3588ae8822700f4522818703022744165808d030e05ec01e8112830f05ec1738187167206440c3818102f62cbc59f91e30e120b2c4f181eb044a3fc20c8c17b05360aaa0c3c17b05b906060bd82b282ff2c640f189d082fb00f4522417b807a29140bd82bf16320f4c1c582d325822ce483e8b0a82f70b1459f41799d36066472841739b6636640d28d9482e327641608b3682770264058c2cd0161020e01b8083024504de24a82ea81d31aa4074813703c604ea074c6a901d2078c211416f807a0c2c077416989a2378a065c065019505961c5843a82bf2bc45708ae30a0e2baa09dc1e701d102862c48585145d00f601e8207014103f621489d2813f04ec4e0403d858e06c401e80fd047d00f618582d3058e00f40bc827920da027c4358037121a112a04fc15f013e0e6a092c2bb0565018e031818d0249053e0b78d65049e3e1a092c1251a59035675780d51d6d04c6098819b033904960928e58829b2c0c09f8b44828b004428b411d9572078c51a40e384162bf43848b02813b0b2c00d4093857e1baa02cc18900b1018e71680931c51016603188d70a3e01f428d801100c60b3402c844d038a043a02cc29d040e004408e80ed00c6235c1668f15240e053c02f805903860be490d82df2896051c0cf89d700c20ac4071839680b301640a6809d05f20b54a258144829f12dca2a41458d5228240a29014813b084404e8e9b2302242a0a6c0591e2a122c1938777089212dc10d814d0422089a0a6c2f907f20f6ca37411d80c60b3403340ed80c6235c166812b00cf146c83c8011097d018e076814d059a07041b0916b009201340a780ef23c6049c28f81d7019a042c0d1811d25f6059406885f50c9641343b982bf0a42018c0334165838218620a7c1c10a3e053c17a8157a58204420a7c1c106c2147c0a6810b23c645ac066804d00a2068c08e92fb0c32034429092c100ce17d4031414da23203b209acd2d1cba0a9472b412d871a44d2092c28f1cb9046e1d082111f85044e05a8d8a82230e84108811c81f304a4093807708c903061768629083d02f60d6916e814b0b2c32940038f5e000a02fc0a51b06017c7fb828d200d0296052805f02ae0304229829928f20154265857900b2360c05e8dc51c5e3ae40d081130193081c4d640c18182360c14682cd200d030602f8ff6817b06bc09581ad09fa12fc41440a580be360c808828f1fed00ce120803280bf029402f811b202102963138f0f0656076a02fc05f20223f8c877801505a651e202fcd831fc6029402f851f0299029613e900680bf09f48038207059a147428f8f15203a397c00094c723e2017c2f5824f1eb20cdc01187d10faa43c48e4820324be05a417e8e2f025a059204ec3a30d723862033c0bd03ca403404e804f014a492c80e818b013212b478a901700023afc0608fc100ce0b5c6f440c18346065c71981bd1cc1019e4a08f5d046e3e3408886d300cd029675f85031c6602740c681a3009e3f045d88e60813b405c12c8ffa81270a3c692407d9ffa362c1479018805b0e8c46883a080370afc159400d8036003416982eb0131006e006812b05460b2414c9078801b01f4016800d003600da016c09d006e00b40068f851bca401409090e505660bac80480070da2177459a402d80fa024c016800d0906027422b821501d63e14802823d052a18b415c90090da22d9a016c0eb0252003400dc01b0059024e0758093014a03047a6829f05023d5c4378f5081833d341548d56814b04a400d8831103d024e484809d00fb194c006c00d060a0acc3728309012603bc0f2807d010e0652049c1b1003613ec094400d85460acc01b809d00ee0a64003800c80fb06c40c5886f00fa034c8af812680fb062c02483610a5900b60f28050800f0044003829d005a01f4052920680fb00b4003851f0126)))) (q (q (ReplayFast.packedGroup 6 0x7e01592c1000200f405a801e80570004013803d016a06241d0821103b200f417582e10066037a013c001058a00f405a82cd0a3e01649608183074208440e6842322ca3c5407b4025807a002c0c4811a8047000401e89ac8037109c057401980aa0daa00ac0010169003e0758b80801b0e2c2068811101e1dbc3de879d0a8202341da81b700561d3a004d4a727060ada001c1131679000600c91e300060004362809d0019000600183f9006a0a6c0c080ef001a0b44004800f000204ac0fa8015057e024ca05877323f601943258e3e802b000c0048014800303440118000801f002400180d123c6003c00d8b9c8013000c90d80f501e60024013812b004a00dc06b80c5117500de17d8002804f000c8f18001057e05ea004c003243603d4905800d02ce03cc905818101de478c09581f502ee009400492fb25b2039a012c12b243603d49058053021d0026004823b048e3b62004cd4d04623572001c00f030203bc96080030012007e01b818f042205e46b94009a582060407782110742007a001d2c1060600d414d856f030203bc8f1800d05a2060c1d78009006e08440128085014e3a1c1e38027024e077c8d380c7077e30c468c8039085a21bc001402582520094095403783020e8201ac00f054500be884802e803f007c74d402f910e030a00fc00d014e06047db919d02f20b4c89440198616003200ac0d11589003e165800c8007000415f86e303020e8c35c8002801b0034329800f00020afc372818125820ebc30c8211016601340248080801f003c00a80dd002a003432982bf001e060496086190422073200ac087001b003c0c080150002006402882bf001a26940ab400d80320604028800d01de05f42cd801500020afc13a82cd0ba200c452b8a5b14a64c7444e9051231a4b045284019802a000400781810032042c07c814921ca47c402e9139003e008e15f8ac4803f0604960861904223a6a00cc00d002a01640c080192416007c96082111ca100660068059032e063400c8077012a3864905801f8302186200cc18d001a060400c82cd001e3a1c0664015802a003402c920b001e003402c81350302014430c8130802b003c0f7812921ca04ac00681590dd20a7400384bb0289003e006800f059a00ba007c181002a13940188a35001a005400881ad04ce1394018800f003e1ba42638ac4803f00540d68181001a13f4a50801f22ba182c2e385c509ca00c48f482e721561b2413a82bf015a0c9c0654015802200540d681c502aa02f4960810f0f59007e008812b097e003c09586610302007c02886e9025206b400684fd09ce02f403d9412803f04ac0088015001e03540d6800d0302045c25f80672942018a00ac00d059a058405e400f82aa06ba001c1131f5e05a47de400185660b2c00080151fd50006005851f1ffa3e3c0828003050612b480c8e6b00020b740078dc9095e407c155829b02a6409400f8fc303fe00d41bd86cb1ebe409c118803e803f002c28f80031d82060425682dd0a4203bc03581a3225238d2007c1810016147c00184ad05ba03bc03980491d82090c8948fc3034638d2001cffd1f1e002c0398105050640647358001001e3f0c121803500923d7c6e4823104e6000c885400f80163ff414190191cd600042fb8f8f03020414122800f1b9204840248ec11bd6207c2018069127a3d7c3109069173e0b9c0788271203e1b2c8ec400f9f1e0414139800321e9002e00781810016398c1738ec101de06340cb8e3500960b7400681811c6a3f0c7f28242802b0b741738098801f002c05a801f001701bc005863700fa003c6c582a51fd614748148735128a409a007c00b0c6e01f403780110c62362c1528feb205224ac2e285d10a024afc38e821905360c4425b85168017362c03780111cc64064005800f1c6a1fe40fc80151ffa008c81480370ba218a402d809b1ebd00de00a87b505ba050c01b8532804717f440d400b80de081c73180dd0c4e47c428e8f5f20520cdc01d80ef00ea008c00587d480eb00c42e48650807701bc06e851d20520b748f88f5f21de3fac01d82071cc602440cd87f900463f0c0ae87d11e260bf48788443000101be051806f201e406413e8d8a80df0b74150829908a50056877801505ba51e2010c51f004101ae1b2804d0096081c05b80ed04221ae4060809710bd000e00187c8809f166c0894037a91a0c3a018c2eb009e00dc01881ef0596016e01882cd009e3c540a780008063029417a80a5006201bc931862900b601aa037c0a50062016c0278181006e05ac45d825b00de23cc03a83a1069e00d429940758bb20732035c04f1175016e052805b009e0a64018805f0dca0aaa02dc665006e02942ff82cd00623c5440d84c9061223cc02984a7021e14ca018c48f0061013e14c8181009e0bbc05a404f830200dc14c82a300b60b2c02882cd0032194c743805906ba013c03a405b83020a64035803705ea016c00c92c1075e02cc0c2804f099202fc088405b85ea0a64151805b092a12449ab83a1069210b407d90f928c617148d440318c8e19240184075821a042a035c17300d605c40278181026e0c2c0598325015a01d4322842c815b013c00c800d016624fc03d82cd243e02b47438f15027905ce0c0830b016901ae8f18171009e060409b80b500d635bc21f8bc5041e17d20b8c0370302) (ReplayFast.packedGroup 6 0x78447189d0800f001c16880090002007c00582bb000e001499980ef139e275c050802d0cde274c384875911461e741b189c9209a1aa448582cb005500b6000801f00160aec4ec402b8002007c00582bb2666282408a400b85660b2c003c01f05f20024000802b059a00144eb83b50016001c32980090002001400f89cf13ae40443378277145e00bc08f400b80560b340058521001200044eb83b50ca6000400f903d005a1cb4254402b8002002400f8005266603bc4eb802b03ca194c1da90308057000400f80052666001c015803100be02c44e940318002002400289cf13ae19bc1698a2e805700040048005000e007c99980ef139e275c274802b04ee0ed405d802f803e00142298607005900ae0008005139e07ac00f933301de08b402f813b1fd9007e00089cb25820024000800513ae273c00f83ed17021a1c4e8401f801200044eb89c907662712002c2eb0056001416680090002100410389d705964b040fd802f02fe007c4e4402f8012000420081fb13ae26ec4da801f9796465c017400580620024000802b0596007c29a89d7076a0e2c4e888011796018445886750009007e1668001040e26b4015838b003d00c600080c880574b04015402d80024ccc485800126662824354815b1c7500ae016800113920a64177921b05f2482c000800900220fc40b180eb26660a644eb82d300561454250857b240e06c2015c001145a00ac4dd402f801200044eb83b50e5a06a43a6402d830200240008a0d061626dc1698a19045a275c50b886311621e740048001141a275c0fd83b5097900ae1f78a28805300243c5402780120bc2012c009158900860048652803f00041f680fc8037000400d400f8b361abc19984d7001e2b8a009cb1910821e7c82988b30d5e416c00983a525122c82009c751107e21fc08380610f3e22cc42087f7095a427c82d83330e4e10f41d283ad15c641b400980ef1636170457a826d04c1007600e84ad07a63d8483d88a90c7e1e8435680ef20da09a44668ab680330bf4999815b0d52007c0a68018803f007c1eb82fd1662038c5a1866f0ec2229444292271581007e387813f05fa1aa4999815b1c610026004803d005500660718e308013009c183803d0c32000401282c5003e1ecc5c0802705a200b401e816f004200a407289cf10a6108c00480cf0b7a0b2c0c3400980120eec00f87b310a60ffc370801880130004162802705a200f40b7802d0042108c012801f0f662e0401480e5139e214c00485c90b8a00bc06786e123f61162017c8870b7a5134193400980020b1401382d1007a05bc01680210846009400f87b3170200a44298009003e00bc13582af255500be00f83ff25ca04bc00cc019056d00a6000801f01fe0ffc01e8263005e108c34883e100524b9438e92de805f007c01e8030805b007c5c080ff007a00b40178031874201041d1402f8002007c0168263003a009401382d102de2e04162803d005e3fbc9cb80db01d23a0a017c01f005a214c3d983ff0dc242cc00cc0270596062490e8018805b0004012802705a2007c42987b3001200f401682cb031200641d0921d126e037a016c00101ca00f404f811d1b3900961858026803300040048027007a199c0914009804a007c1ff86e300124b0490e90b3007a009c10883a1091a1224185815102de14ec02b80328013009c01286e5007a00241d1801f0c92191c0a583a10b8200c4017802d0156000401e806d1a86030a004c0270596000401286e5003e00b4080803d05d603bc00c80091c0226e40698147006606ac0108165003a3652004c02d003e04041758019007a03bc00480250dca030c44d81470066512c0104019800200f403694190032030a004c0250dc6007c1ff80270c92191c85982b7005e0f0c00482eb0067000437280e5044d002600f803d0d720844309800880630b2c013402d9702007a013c001004e00f405a802d05d6020a016c001004e0acc0d8803d016a007c37182850186498c312852a804f000401682cd007a02d400f83ff03ba4b0402c83a104223a6c0e68453291a0a648c08027055500b600f851f10a5007e01e801f00570afc148401f807a007c019802385d603ba00fc02b07fa00d4011801f008a0e2c206880b20a200cc01e8189006e1c9c29880311de600b201bc04f24b500c61af8ef30a6100ae01a8023003e01141c5840d1016414401982f3006200ac0af403180660b82011c033003e00f455c8ae3011600dc58d803107424f4c582802327d100c601b8b1b15c62ae400f80130e5e044c0188333162d00de57183f315720e3400f803305e62c84022803d0a821c2401b83fd03123dc41d1868511a21c9c0279280806f2b8c55c803d07424f4c99c8b04806b0004019801f007a0bac077810302820ccc0894033807a14d41668033163628fc01a8025058a2c8438492c104be04245824025860e009201ac001006600f451f8ab9003e022c02281be80670004166801f008a00f416580b5006628e451a8a4707d6023c2058a4d058a362a019c001003e0114165803d03c602340df402380020b24270850e803f007c00089ca803f0004011803d0042007c17989c50272276439d8112805747740894021800204b200fc2cb0002008c01e80b500220094162802b003e0b3414e81dd258200841df83b7074208440e680a90845)) (q (ReplayFast.packedGroup 4 0x16c16880050532000c01482aa800b001c0158004800f000c009838b001e002c0038b450a82003416580291d85003e0078b3100623d848388066801f4c7445487a10092003a009c003003e2c6c58b8b210cde1c2402388a5110a018c55c400f9572009455e8019158d000e02f8003000b2c5c00f8b1900260012001c38b0056000c01883ed00ce022440540038056017c02b875105364b04019872d1d7e000c007815110a6005c1d340038d8e000a02bc5410056001c02b800c80bf0c2c02dc0530316005496083a10452017c0358d3680af0b2c745401d876a3ada007c05b000e015a002c00f0009004e009800480330074002400980120064002400d801a0012036c071000901ae08e800480d30024a16406784120012032c0091495018e099800480bf00240e540018002002406c405d800201e202dc009042e0012021c0010085015e00481c70009014e046800480a30004070404f80120c0a026c0011add012e000867c8093130c00240458002087a020c00904a100fea258004807b0004700403b80024e5201cd227000900de00080e4806b0024352403380122c42018c009168500be0048b00805b0464002402b83c6001200fc009163d002e0048b4a800f0b94002c0090002007c00289d7266603bc0038541139e486c96080eb13a6) (q (ReplayFast.packedGroup 3 0xc9998022800700241658021000e000c90580090a3e004402980051b1e0a740f7803f00aa07da004c2eb00060fe490d8125000a00240b6853b007e01fc01b803b216601a40254009800607d4002803e800f0ed413d8024800b062c00a8003000a0be418582d1001100160c5800506160052002c2d30006486c05c82f9031601340028035000e1aa4020805101c63732003c003243602e40c580152416011402683f927fa00f400282cb000607b417c8035243603ac03080070a8207a2003c03116622c344718b38800b005c001921b000a250c02e400580060be4581802f00da19bc57e80e3156a00e482a80468007) (ReplayFast.packedGroup 1 0x28027000a013c00280030042081c03283b501de007480c80291f0e0004021802d0f661a7400d8d80800b00141658021000a0b2c02c920a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32852 : (runProg 6 (evenMask 217) (s32852,get4 s32852 0) p32852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7779,(R u1 Z3 1)⟩,⟨Z906,Z4822,Z906,Z906⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z7204,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z4979,Z1127,Z1127⟩,⟨(R Z1844 u40 40),(R Z6300 u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2762,(R Z7420 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4140 u14 14) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1322,(R (R Z5123 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2176,(R (R Z6620 u40 40) u104 104),Z2176,Z2176⟩,⟨Z2942,(R (R Z7523 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z550 79),Z4474,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,(R Z5364 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2331 45),(R (R Z6857 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3304,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z7812 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z979,(R Z4868 u103 103),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5710,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z7245,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z174,Z3875,Z174,Z174⟩,⟨Z1170,Z5016,Z1170,Z1170⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨Z2782,(R Z7439 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z380,(R (R Z4163 u14 14) u78 78),Z380,Z380⟩,⟨Z1354,(R (R Z5146 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u107 Z2225 107),(R Z6749 u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z2995 u124 124),Z7552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z576,(R Z4636 u103 103),Z576,Z576⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5401 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6945 u64 64) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3339,(R Z7678 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R (R Z4911 u14 14) u78 78),Z998,Z998⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨Z2647,(R Z7291 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3980 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1203,Z1203⟩,⟨Z1969,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1969,Z1969⟩,⟨(R Z2835 u127 127),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4266 u84 84),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1388,(R (R Z5173 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u60 Z2258 60),(R Z6787 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3066 60),Z7581,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z600,(R (R (R Z4752 u14 14) u78 78) u84 84),Z600,Z600⟩,⟨(R u93 Z1490 93),Z5460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3469,(R (R Z7710 u40 40) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z4954,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u107 Z1800 107),(R (R Z6072 u40 40) u104 104),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2726 113),(R (R Z7375 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4078,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1219,(R (R Z5103 u14 14) u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6536,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2868,(R Z7501 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z511 u78 78),(R Z4340 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1411,(R Z5329 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z6817 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3183 u61 61),Z7612,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4788 u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1531 93),Z5552,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R (R Z7742 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R (R Z7799 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z927,Z4831,Z927,Z927⟩,⟨(R Z1629 u64 64),Z5623,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2557 113),Z7216,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z152,Z3831,Z152,Z152⟩,⟨(R Z1143 u88 88),Z4991,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,(R (R (R Z6320 u40 40) u80 80) u104 104),Z1852,Z1852⟩,⟨Z2769,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z355,(R (R Z4146 u14 14) u78 78),Z355,Z355⟩,⟨Z1330,(R (R Z5129 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2181,Z6644,Z2181,Z2181⟩,⟨(R u60 Z2958 60),Z7533,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4518,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u60 Z1431 60),(R Z5371 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2337 45),(R (R Z6861 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R (R Z7662 u40 40) u88 88) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R (R Z7817 u40 40) u64 64) u104 104),(R u65 Z29 65)⟩,⟨(R Z984 u84 84),(R Z4876 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5728 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7257 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3879,Z182,Z182⟩,⟨Z1174,(R Z5034 u103 103),Z1174,Z1174⟩,⟨(R u109 Z1917 109),(R Z6400 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2786,(R (R (R Z7445 u40 40) u80 80) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4172 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R (R Z5152 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u107 Z2235 107),(R Z6764 u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7558,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z580,Z4668,Z580,Z580⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2460 u40 40) u64 64),Z6952,(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3357,Z7688,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R (R Z4916 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1757,Z5992,Z1757,Z1757⟩,⟨Z2666,(R Z7308 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z250,Z4024,Z250,Z250⟩,⟨Z1207,(R (R Z5088 u14 14) u78 78),Z1207,Z1207⟩,⟨(R Z1973 u104 104),(R Z6480 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4284 u84 84) u103 103),Z488,Z488⟩,⟨Z1392,(R (R Z5185 u14 14) u78 78),Z1392,Z1392⟩,⟨(R u60 Z2262 60),Z6800,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7587 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z607,(R (R Z4756 u14 14) u78 78),Z607,Z607⟩,⟨(R u93 Z1497 93),(R Z5483 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z7716,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R Z4958 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R Z6176 u80 80),Z1820,Z1820⟩,⟨Z2738,(R Z7400 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R Z299 u78 78),Z4116,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1225,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1225,Z1225⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7507 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z536 u43 43),Z4364,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1415,(R Z5338 u84 84),Z1415,Z1415⟩,⟨(R u45 Z2302 45),(R Z6824 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3198,(R Z7622 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z797,(R Z4797 u84 84),Z797,Z797⟩,⟨(R u29 Z1554 29),Z5567,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R (R Z7150 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,(R (R Z7746 u40 40) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R (R Z7803 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R Z933 u84 84),Z4844,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1639,Z5648,Z1639,Z1639⟩,⟨(R u49 Z2577 49),(R Z7227 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R Z1147 u88 88),Z5000,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,Z6352,Z1859,Z1859⟩,⟨Z2773,(R (R Z7430 u80 80) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z361,(R (R Z4152 u14 14) u78 78),Z361,Z361⟩,⟨Z1342,(R (R Z5134 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2185,Z6676,Z2185,Z2185⟩,⟨Z2971,(R (R Z7541 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z568,Z4538,Z568,Z568⟩,⟨Z1440,(R Z5377 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2360 109),(R Z6886 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7667 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R Z7822 u64 64),(R u65 Z34 65)⟩,⟨Z990,Z4894,Z990,Z990⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z7269 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3883,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1193,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1193,Z1193⟩,⟨(R Z1945 u40 40),(R (R Z6420 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2796 63),(R Z7455 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4182 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5158 u14 14) u78 78),Z1369,Z1369⟩,⟨(R (R u107 Z2240 107) u111 111),(R Z6779 u80 80),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨(R u107 Z3045 107),(R Z7571 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z584,Z4736,Z584,Z584⟩,⟨(R u29 Z1475 29),(R Z5435 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z6974 u40 40) u88 88) u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R Z4940 u84 84),Z1006,Z1006⟩,⟨Z1762,Z6008,Z1762,Z1762⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7345 u40 40) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z276,(R (R Z4051 u14 14) u78 78),Z276,Z276⟩,⟨Z1211,(R (R Z5092 u14 14) u78 78),Z1211,Z1211⟩,⟨Z1996,Z6500,Z1996,Z1996⟩,⟨Z2847,(R (R Z7493 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z500,(R Z4308 u84 84),Z500,Z500⟩,⟨Z1396,(R Z5315 u84 84),Z1396,Z1396⟩,⟨(R u107 Z2273 107),(R Z6805 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7597 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4760 u14 14) u78 78) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),Z5514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z7068 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R Z7726 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z4967,Z1095,Z1095⟩,⟨Z1827,Z6224,Z1827,Z1827⟩,⟨Z2749,(R Z7408 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4130 u14 14) u78 78),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1281 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6580,Z2156,Z2156⟩,⟨Z2893,(R (R Z7511 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z541,Z4378,Z541,Z541⟩,⟨Z1419,(R Z5345 u84 84),Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,(R Z7636 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4805 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5590 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2529 49),Z7177,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,(R Z7767 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u65 Z21 65)⟩,⟨Z957,Z4852,Z957,Z957⟩,⟨(R Z1655 u80 80),Z5675,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R (R Z7240 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1158,Z5007,Z1158,Z1158⟩,⟨(R Z1866 u104 104),Z6368,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2777,(R Z7434 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z370,(R (R (R Z4158 u14 14) u78 78) u103 103),Z370,Z370⟩,⟨Z1348,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨(R u107 Z2218 107),Z6720,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨Z2990,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z572,(R Z4592 u103 103),Z572,Z572⟩,⟨(R Z1460 u84 84),(R Z5388 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6934 u80 80) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3328,(R Z7673 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R Z7831 u64 64),(R u1 Z38 1)⟩,⟨Z994,(R (R Z4907 u14 14) u78 78),Z994,Z994⟩,⟨Z1736,Z5845,Z1736,Z1736⟩,⟨(R u60 Z2633 60),Z7275,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3946,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z6444,Z1957,Z1957⟩,⟨Z2810,(R (R (R Z7463 u40 40) u80 80) u104 104),Z2810,Z2810⟩⟩,⟨⟨(R Z455 u77 77),(R Z4256 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1382,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1382,Z1382⟩,⟨(R u60 Z2254 60),(R Z6783 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),(R Z7575 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z593,Z4742,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,(R (R Z7706 u40 40) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1014,(R Z4947 u84 84),Z1014,Z1014⟩,⟨Z1788,Z6024,Z1788,Z1788⟩,⟨(R u49 Z2682 49),(R (R Z7362 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z4064,Z286,Z286⟩,⟨Z1215,(R (R Z5097 u14 14) u78 78),Z1215,Z1215⟩,⟨(R Z2002 u40 40),Z6516,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7497,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4326,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1407,(R Z5320 u84 84),Z1407,Z1407⟩,⟨Z2281,Z6812,Z2281,Z2281⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7607 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4766 u14 14) u78 78),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5534 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R (R Z7733 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R Z4971 u103 103),Z1114,Z1114⟩,⟨Z1834,(R (R Z6264 u40 40) u104 104),Z1834,Z1834⟩,⟨Z2756,(R (R (R Z7415 u40 40) u80 80) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4135 u14 14) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1293 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,(R (R Z6604 u40 40) u104 104),Z2161,Z2161⟩,⟨(R u113 Z2928 113),Z7517,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4415,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u60 Z1423 60),(R Z5353 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),(R Z6838 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7641 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4813,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5600 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7194 u40 40) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R (R Z7773 u40 40) u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,Z7784,(R u1 Z4 1)⟩,⟨Z907,Z4824,Z907,Z907⟩,⟨Z1623,Z5615,Z1623,Z1623⟩,⟨(R u113 Z2554 113),(R (R Z7207 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨Z1846,(R (R Z6304 u80 80) u88 88),Z1846,Z1846⟩,⟨Z2763,(R (R Z7423 u80 80) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4142 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1323,(R (R Z5125 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2177,(R (R Z6624 u40 40) u104 104),Z2177,Z2177⟩,⟨Z2946,(R Z7530 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4486,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u60 Z1428 60),(R Z5366 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2332 45),(R (R Z6858 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3305,(R (R Z7659 u64 64) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z7813 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z980,Z4871,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5720,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z7246,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z176,Z3876,Z176,Z176⟩,⟨Z1171,(R Z5021 u103 103),Z1171,Z1171⟩,⟨(R u45 Z1873 45),Z6388,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2783,(R Z7441 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4164 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,(R (R Z5148 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u107 Z2229 107),Z6753,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2996 u124 124),Z7553,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z577,(R Z4643 u103 103),Z577,Z577⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5408 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2457 u40 40),(R Z6947 u88 88),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3341,(R (R Z7681 u64 64) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R (R Z4912 u14 14) u78 78),Z999,Z999⟩,⟨Z1753,Z5980,Z1753,Z1753⟩,⟨(R u60 Z2648 60),(R Z7292 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3990,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1204,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1204,Z1204⟩,⟨Z1970,(R Z6468 u88 88),Z1970,Z1970⟩,⟨(R Z2836 u103 103),(R (R Z7473 u64 64) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4273 u84 84),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1389,(R (R Z5174 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u60 Z2259 60),(R Z6794 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),Z7582,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z601,(R (R Z4753 u14 14) u78 78),Z601,Z601⟩,⟨(R u93 Z1492 93),Z5466,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R (R Z7010 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3470,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4955,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u107 Z1811 107),Z6084,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2731,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z296,Z4088,Z296,Z296⟩,⟨Z1220,(R (R Z5104 u14 14) u78 78),Z1220,Z1220⟩,⟨(R u109 Z2116 109),(R (R Z6540 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨Z1412,(R Z5330 u84 84),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6818 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,Z7614,Z3195,Z3195⟩⟩,⟨⟨Z794,(R Z4789 u84 84),Z794,Z794⟩,⟨(R u93 Z1533 93),Z5554,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z7120 u40 40) u104 104),Z2522,Z2522⟩,⟨Z3530,(R (R Z7743 u40 40) u104 104),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7800 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R Z930 u84 84),Z4836,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1630 u64 64),(R Z5627 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2558 113),Z7220,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z158,Z3847,Z158,Z158⟩,⟨(R Z1144 u88 88),Z4993,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,(R Z6324 u80 80),Z1853,Z1853⟩,⟨Z2770,(R (R Z7427 u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z356,(R (R Z4147 u14 14) u78 78),Z356,Z356⟩,⟨Z1335,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1335,Z1335⟩,⟨Z2182,Z6648,Z2182,Z2182⟩,⟨(R u60 Z2959 60),Z7536,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨(R u60 Z1432 60),(R Z5373 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2356 109),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R (R Z7663 u40 40) u88 88) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7818,(R u65 Z30 65)⟩,⟨(R Z985 u84 84),(R Z4878 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z7259,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z1186,Z5037,Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R Z6404 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z7447 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4174 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1359,(R (R Z5153 u14 14) u78 78),Z1359,Z1359⟩,⟨(R (R u107 Z2236 107) u111 111),Z6768,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R u60 Z3003 60),(R Z7565 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z581,Z4716,Z581,Z581⟩,⟨(R u29 Z1471 29),Z5427,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2461 u40 40) u64 64),(R Z6959 u88 88),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3359,(R (R Z7689 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R (R Z4917 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1759,Z5996,Z1759,Z1759⟩,⟨(R Z2675 u124 124),(R (R Z7312 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z263,Z4034,Z263,Z263⟩,⟨Z1208,(R (R Z5089 u14 14) u78 78),Z1208,Z1208⟩,⟨(R Z1974 u104 104),(R Z6484 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2840,(R (R Z7487 u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z489,(R Z4288 u84 84),Z489,Z489⟩,⟨Z1393,(R (R Z5188 u14 14) u78 78),Z1393,Z1393⟩,⟨(R u107 Z2269 107),Z6801,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7588,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4757 u14 14) u78 78),Z611,Z611⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5489,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2509 113),Z7017,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,Z7720,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4961,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z6180,Z1821,Z1821⟩,⟨Z2742,(R (R (R Z7403 u40 40) u80 80) u104 104),Z2742,Z2742⟩⟩,⟨⟨Z300,(R (R (R Z4125 u14 14) u78 78) u84 84),Z300,Z300⟩,⟨Z1226,(R (R Z5108 u14 14) u78 78),Z1226,Z1226⟩,⟨Z2150,Z6564,Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7508 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z537 u15 15) u43 43),Z4370,(R (R Z537 u15 15) u43 43),(R (R Z537 u15 15) u43 43)⟩,⟨Z1416,(R Z5340 u84 84),Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R Z6825 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3199,(R Z7629 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R Z798 u14 14) u15 15),Z4799,(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u29 Z1555 29),Z5577,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7804 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z934,Z4847,Z934,Z934⟩,⟨Z1645,(R Z5655 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2578 49),(R Z7234 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z162,Z3860,Z162,Z162⟩,⟨Z1148,Z5003,Z1148,Z1148⟩,⟨Z1860,(R Z6356 u88 88),Z1860,Z1860⟩,⟨Z2774,(R (R Z7431 u80 80) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z364,(R (R Z4154 u14 14) u78 78),Z364,Z364⟩,⟨Z1344,(R (R Z5136 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2186,Z6680,Z2186,Z2186⟩,⟨Z2978,(R (R Z7542 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z569,Z4546,Z569,Z569⟩,⟨Z1442,(R Z5380 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2361 109),(R (R Z6893 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3316 u124 124),(R Z7668 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z7823,Z35⟩,⟨Z991,Z4899,Z991,Z991⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z7270 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3884,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1194,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1194,Z1194⟩,⟨(R Z1946 u40 40),Z6428,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2797,(R (R Z7460 u64 64) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4183 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5160 u14 14) u78 78),Z1370,Z1370⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6780 u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7572 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z585,Z4737,Z585,Z585⟩,⟨(R u29 Z1477 29),Z5436,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6975 u88 88),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3395,Z7699,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1007,(R Z4941 u84 84),Z1007,Z1007⟩,⟨Z1763,Z6012,Z1763,Z1763⟩,⟨(R (R Z2679 u84 84) u124 124),Z7346,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z277,(R (R Z4052 u14 14) u78 78),Z277,Z277⟩,⟨Z1212,(R (R Z5093 u14 14) u78 78),Z1212,Z1212⟩,⟨(R Z1998 u40 40),(R (R Z6504 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2853,Z7494,Z2853,Z2853⟩⟩,⟨⟨Z501,Z4314,Z501,Z501⟩,⟨Z1401,(R Z5316 u84 84),Z1401,Z1401⟩,⟨(R u107 Z2275 107),(R Z6806 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7599,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4761 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1504 29),Z5521,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,Z7727,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z4968,Z1107,Z1107⟩,⟨Z1828,(R Z6232 u64 64),Z1828,Z1828⟩,⟨Z2750,(R (R Z7410 u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z323,(R (R Z4131 u14 14) u78 78),Z323,Z323⟩,⟨(R u93 Z1286 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z6584,Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R (R Z7514 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4392 u103 103),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1420 60),(R Z5347 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2316 109),Z6832,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R Z7637 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4808,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5591,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),Z7181,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3551,(R (R Z7769 u40 40) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7808 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z959,Z4854,Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5682 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7241,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z166,Z3868,Z166,Z166⟩,⟨Z1161,Z5008,Z1161,Z1161⟩,⟨(R Z1867 u104 104),(R (R Z6372 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2778,(R (R (R Z7436 u40 40) u80 80) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1349,(R (R Z5141 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u107 Z2219 107),(R (R Z6723 u40 40) u104 104),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2991,Z7546,Z2991,Z2991⟩⟩,⟨⟨Z573,Z4608,Z573,Z573⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5392 u84 84) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6935 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3331,(R Z7674 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7840,(R u1 Z39 1)⟩,⟨Z995,(R (R Z4908 u14 14) u78 78),Z995,Z995⟩,⟨Z1737,Z5960,Z1737,Z1737⟩,⟨(R u60 Z2642 60),Z7280,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3976,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,(R Z6448 u64 64),Z1960,Z1960⟩,⟨Z2817,(R (R (R Z7464 u40 40) u80 80) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z459,(R Z4258 u84 84),Z459,Z459⟩,⟨Z1383,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1383,Z1383⟩,⟨Z2255,(R Z6784 u80 80),Z2255,Z2255⟩,⟨(R u60 Z3060 60),(R Z7576 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z594,(R Z4743 u103 103),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2491 49),Z6987,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3427,(R (R Z7707 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1015,(R Z4950 u84 84),Z1015,Z1015⟩,⟨(R Z1789 u43 43),(R Z6028 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2708 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,Z4068,Z289,Z289⟩,⟨Z1216,(R (R Z5098 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2003,Z6520,Z2003,Z2003⟩,⟨(R (R Z2865 u40 40) u64 64),Z7498,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4332,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1408,(R Z5322 u84 84),Z1408,Z1408⟩,⟨Z2283,Z6813,Z2283,Z2283⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7608 u40 40) u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4784 u84 84),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R (R Z7099 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3508,Z7735,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1116,Z4974,Z1116,Z1116⟩,⟨Z1838,Z6276,Z1838,Z1838⟩,⟨Z2757,(R Z7417 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z332,(R (R Z4136 u14 14) u78 78),Z332,Z332⟩,⟨Z1304,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1304,Z1304⟩,⟨Z2162,(R (R Z6608 u40 40) u104 104),Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z7519,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,Z4426,Z546,Z546⟩,⟨Z1424,(R Z5358 u84 84),Z1424,Z1424⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z6840 u40 40) u104 104),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7642 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4815,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5601,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z7195 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R (R Z7774 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R Z7797 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z908,Z4827,Z908,Z908⟩,⟨Z1627,Z5620,Z1627,Z1627⟩,⟨(R u113 Z2555 113),Z7208,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1140,Z4984,Z1140,Z1140⟩,⟨Z1847,(R Z6308 u80 80),Z1847,Z1847⟩,⟨Z2764,(R (R Z7424 u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z353,(R (R Z4143 u14 14) u78 78),Z353,Z353⟩,⟨Z1327,(R (R Z5127 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2178,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2178,Z2178⟩,⟨(R u60 Z2947 60),(R (R Z7531 u40 40) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4494,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u60 Z1429 60),(R Z5368 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),(R (R Z6859 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3306,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R (R (R Z7814 u40 40) u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z981,Z4872,Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7247 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z3877,Z178,Z178⟩,⟨Z1172,(R Z5029 u103 103),Z1172,Z1172⟩,⟨(R u109 Z1905 109),Z6392,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,(R (R Z7443 u64 64) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4170 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1356,Z1356⟩,⟨(R u107 Z2230 107),(R (R Z6756 u40 40) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2998 u124 124),Z7555,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z578,(R Z4644 u103 103),Z578,Z578⟩,⟨(R u29 Z1468 29),Z5418,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2458 u64 64),Z6948,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3351,(R (R Z7684 u64 64) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1000,Z1000⟩,⟨Z1755,(R Z5984 u88 88),Z1755,Z1755⟩,⟨Z2651,(R Z7296 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z244 u77 77),Z4004,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1205,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1205,Z1205⟩,⟨(R Z1971 u104 104),(R Z6472 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7478 u64 64) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z483,(R Z4274 u84 84),Z483,Z483⟩,⟨Z1390,(R (R Z5176 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2260,Z6795,Z2260,Z2260⟩,⟨(R u60 Z3068 60),Z7583,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z605,(R (R Z4754 u14 14) u78 78),Z605,Z605⟩,⟨(R u93 Z1493 93),Z5469,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7712,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),Z6092,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R Z7398 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),(R Z4091 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1221,(R (R Z5105 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6544,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2877,(R Z7505 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z4356,(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,⟨Z1413,(R Z5335 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3196,Z7618,Z3196,Z3196⟩⟩,⟨⟨Z795,(R Z4794 u84 84),Z795,Z795⟩,⟨(R u93 Z1535 93),(R Z5559 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R (R Z7744 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R Z7801 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),Z4838,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1631 u64 64),Z5633,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2575,Z7223,Z2575,Z2575⟩⟩,⟨⟨Z159,Z3854,Z159,Z159⟩,⟨(R Z1145 u88 88),(R Z4994 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,(R Z6344 u80 80),Z1854,Z1854⟩,⟨Z2771,(R (R Z7428 u80 80) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z358,(R (R Z4148 u14 14) u78 78),Z358,Z358⟩,⟨Z1336,(R (R Z5131 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2183,Z6656,Z2183,Z2183⟩,⟨(R u60 Z2962 60),(R (R Z7539 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z566,Z4534,Z566,Z566⟩,⟨(R u60 Z1433 60),(R (R Z5374 u84 84) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z6863,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7665 u40 40) u88 88) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7820,(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R Z4881 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7266 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3881,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1187,Z5040,Z1187,Z1187⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R u63 Z2792 63),(R (R Z7452 u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z406,(R (R Z4175 u14 14) u78 78),Z406,Z406⟩,⟨Z1360,(R (R Z5155 u14 14) u78 78),Z1360,Z1360⟩,⟨(R (R u107 Z2237 107) u111 111),(R (R Z6771 u40 40) u104 104),(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7567 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z582,(R (R Z4733 u14 14) u78 78),Z582,Z582⟩,⟨(R u29 Z1473 29),Z5432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R (R Z6963 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3373,(R Z7696 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R (R Z4919 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1760,(R (R Z6000 u40 40) u104 104),Z1760,Z1760⟩,⟨(R (R Z2676 u84 84) u124 124),Z7321,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z271 u14 14),Z4044,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1209,(R (R Z5090 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1975,(R (R Z6492 u64 64) u88 88),Z1975,Z1975⟩,⟨Z2841,(R Z7489 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z495,(R Z4300 u84 84),Z495,Z495⟩,⟨Z1394,(R Z5313 u84 84),Z1394,Z1394⟩,⟨(R u107 Z2270 107),Z6802,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7589 u40 40) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4758 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z7028,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z7721,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),Z4962,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨Z2744,(R Z7405 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z310,(R (R (R Z4126 u14 14) u78 78) u84 84),Z310,Z310⟩,⟨Z1227,(R (R Z5110 u14 14) u78 78),Z1227,Z1227⟩,⟨Z2151,(R Z6568 u64 64),Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7509 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z538 u15 15) u43 43),Z4374,(R (R Z538 u15 15) u43 43),(R (R Z538 u15 15) u43 43)⟩,⟨(R u60 Z1417 60),(R Z5341 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6826 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3205,(R Z7633 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R Z799 u14 14) u15 15),Z4802,(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5579,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2527 49),(R Z7169 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,Z7749,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7805 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z936,Z4850,Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),Z5656,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z7235 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1154,(R Z5004 u103 103),Z1154,Z1154⟩,⟨Z1864,Z6360,Z1864,Z1864⟩,⟨Z2775,(R (R Z7432 u80 80) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z365,(R (R Z4155 u14 14) u78 78),Z365,Z365⟩,⟨Z1345,(R (R Z5138 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2187,Z6704,Z2187,Z2187⟩,⟨Z2979,(R (R Z7543 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z570,Z4556,Z570,Z570⟩,⟨Z1445,(R Z5383 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2363 109),(R Z6905 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z7669 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R Z7826 u64 64),(R u1 Z36 1)⟩,⟨Z992,(R (R (R Z4905 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨Z1733,Z5779,Z1733,Z1733⟩,⟨(R u113 Z2617 113),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3885,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1195 u88 88),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1948 u40 40),Z6432,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2803,(R (R (R Z7461 u40 40) u80 80) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4184 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5161 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2242,(R (R Z6781 u80 80) u88 88),Z2242,Z2242⟩,⟨(R u60 Z3054 60),(R Z7573 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z590,Z4739,Z590,Z590⟩,⟨(R (R u29 Z1483 29) u61 61),Z5438,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6976 u88 88),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3399,Z7702,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R Z4942 u84 84),Z1008,Z1008⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7352 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z283,(R Z4058 u84 84),Z283,Z283⟩,⟨Z1213,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1213,Z1213⟩,⟨(R Z1999 u40 40),Z6508,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7495,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z505,Z4318,Z505,Z505⟩,⟨Z1404,(R Z5317 u84 84),Z1404,Z1404⟩,⟨(R u107 Z2277 107),Z6807,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7605 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4763 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),Z5525,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R Z7077 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,Z7730,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨Z1832,(R Z6233 u80 80),Z1832,Z1832⟩,⟨Z2754,(R (R Z7411 u80 80) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4132 u14 14) u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u93 Z1287 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6588,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z7515,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4406,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1421,(R Z5350 u84 84),Z1421,Z1421⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,(R Z7638 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4809,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5593,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R (R Z7190 u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3563,(R (R Z7770 u40 40) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z7810 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z960,Z4855,Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),Z5688,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7242,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z167,Z3873,Z167,Z167⟩,⟨Z1167,Z5010,Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z6376,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2780,(R Z7437 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z378 u40 40),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1352,(R (R Z5143 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u107 Z2223 107),(R (R Z6740 u40 40) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z2993 u124 124),Z7547,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z574,Z4616,Z574,Z574⟩,⟨(R Z1462 u124 124),(R (R Z5393 u84 84) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2435,(R (R (R Z6938 u40 40) u80 80) u104 104),Z2435,Z2435⟩,⟨Z3333,(R Z7676 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7842 u64 64),(R u1 Z40 1)⟩,⟨Z996,(R (R Z4909 u14 14) u78 78),Z996,Z996⟩,⟨Z1749,Z5968,Z1749,Z1749⟩,⟨(R u60 Z2645 60),Z7284,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3978 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,(R Z6452 u88 88),Z1967,Z1967⟩,⟨Z2820,(R (R (R Z7465 u40 40) u80 80) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z469,(R Z4262 u84 84),Z469,Z469⟩,⟨Z1384,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1384,Z1384⟩,⟨(R u60 Z2256 60),(R (R (R Z6785 u40 40) u80 80) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3061 60),(R (R Z7577 u64 64) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z595,Z4744,Z595,Z595⟩,⟨(R u93 Z1488 93),(R Z5456 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R (R Z6993 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,(R (R Z7708 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1042,Z4952,Z1042,Z1042⟩,⟨(R Z1791 u43 43),Z6048,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2713 113),(R (R Z7371 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z4070,Z292,Z292⟩,⟨Z1217,(R (R Z5100 u14 14) u78 78),Z1217,Z1217⟩,⟨(R u45 Z2089 45),Z6524,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7499,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z509,Z4336,Z509,Z509⟩,⟨Z1409,(R Z5323 u84 84),Z1409,Z1409⟩,⟨Z2286,Z6814,Z2286,Z2286⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7610 u40 40) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4785 u84 84),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1528 93),Z5538,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),(R Z7106 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3510,Z7738,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1117,Z4975,Z1117,Z1117⟩,⟨(R Z1839 u40 40),Z6280,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2758,(R Z7418 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4138 u14 14) u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1307,(R (R Z5120 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2164,(R (R Z6612 u40 40) u104 104),Z2164,Z2164⟩,⟨(R u113 Z2934 113),(R Z7521 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4444,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1425,(R Z5359 u84 84),Z1425,Z1425⟩,⟨Z2329,(R (R Z6848 u40 40) u104 104),Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,Z4817,Z883,Z883⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5603,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2551 113),(R Z7199 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R Z7798 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z926,Z4829,Z926,Z926⟩,⟨(R Z1628 u64 64),Z5621,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2556 113),Z7210,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z146,Z3830,Z146,Z146⟩,⟨(R Z1142 u88 88),Z4986,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1848,(R Z6316 u80 80),Z1848,Z1848⟩,⟨Z2768,(R (R Z7425 u80 80) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z354,(R (R Z4144 u14 14) u78 78),Z354,Z354⟩,⟨Z1329,(R (R Z5128 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2180,Z6636,Z2180,Z2180⟩,⟨Z2952,Z7532,Z2952,Z2952⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4507,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1430,(R Z5369 u84 84),Z1430,Z1430⟩,⟨(R u45 Z2335 45),(R (R Z6860 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3310,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R (R (R Z7816 u40 40) u64 64) u104 104),(R u65 Z28 65)⟩,⟨(R Z983 u84 84),Z4874,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7249 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3878,Z180,Z180⟩,⟨Z1173,(R Z5031 u103 103),Z1173,Z1173⟩,⟨(R u109 Z1906 109),Z6396,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R Z7444 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4171 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R (R Z5150 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u107 Z2231 107),Z6757,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z2999,(R Z7556 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4660,Z579,Z579⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z6951 u40 40) u104 104),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3352,(R (R Z7687 u64 64) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R (R Z4914 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1756,Z5988,Z1756,Z1756⟩,⟨Z2660,(R Z7300 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,⟨Z1206,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1206,Z1206⟩,⟨(R Z1972 u104 104),(R Z6476 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7480 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4280 u84 84),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1391,(R (R Z5183 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u60 Z2261 60),(R (R Z6798 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3072 60),Z7585,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z606,(R (R Z4755 u14 14) u78 78),Z606,Z606⟩,⟨(R u93 Z1495 93),Z5476,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7715,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R Z6140 u40 40) u104 104),Z1818,Z1818⟩,⟨Z2737,(R (R Z7399 u80 80) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z298 u78 78),(R Z4092 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1224,(R (R Z5106 u14 14) u78 78),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6548,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R Z2887 u104 104),(R Z7506 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z535 u15 15) u43 43),Z4362,(R (R Z535 u15 15) u43 43),(R (R Z535 u15 15) u43 43)⟩,⟨Z1414,(R Z5336 u84 84),Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R Z6823 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3197,Z7621,Z3197,Z3197⟩⟩,⟨⟨Z796,(R Z4795 u84 84),Z796,Z796⟩,⟨Z1553,(R Z5561 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R (R Z7146 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R (R Z7745 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u1 Z15 1)⟩,⟨(R Z932 u84 84),Z4842,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1632 u64 64),Z5645,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2576 49),Z7224,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z160,Z3858,Z160,Z160⟩,⟨Z1146,Z4997,Z1146,Z1146⟩,⟨Z1858,(R (R Z6348 u64 64) u80 80),Z1858,Z1858⟩,⟨Z2772,(R (R Z7429 u80 80) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z359,(R (R Z4151 u14 14) u78 78),Z359,Z359⟩,⟨Z1337,(R (R Z5133 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2184,Z6664,Z2184,Z2184⟩,⟨Z2965,(R (R Z7540 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z567,Z4536,Z567,Z567⟩,⟨Z1434,(R Z5375 u84 84),Z1434,Z1434⟩,⟨(R u109 Z2358 109),(R Z6873 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3314 u127 127),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,Z7821,(R u65 Z32 65)⟩,⟨Z988,Z4887,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,⟨Z1190,Z5047,Z1190,Z1190⟩,⟨Z1943,Z6416,Z1943,Z1943⟩,⟨(R u63 Z2795 63),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4176 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1368,Z1368⟩,⟨(R (R u107 Z2238 107) u111 111),Z6772,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R u107 Z3041 107),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z583,(R Z4735 u84 84),Z583,Z583⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6971 u88 88),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3375,(R (R Z7697 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R Z4939 u84 84),Z1005,Z1005⟩,⟨Z1761,Z6004,Z1761,Z1761⟩,⟨(R Z2677 u84 84),(R Z7337 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4050 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1210,(R (R Z5091 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z1976 u104 104),Z6496,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2844,Z7490,Z2844,Z2844⟩⟩,⟨⟨Z499,(R Z4306 u84 84),Z499,Z499⟩,⟨Z1395,(R Z5314 u84 84),Z1395,Z1395⟩,⟨(R u107 Z2272 107),Z6803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7596 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4759 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z5509,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z7033 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z7724,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,Z4964,Z1091,Z1091⟩,⟨Z1826,(R (R Z6204 u40 40) u104 104),Z1826,Z1826⟩,⟨Z2748,(R Z7406 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z319,(R (R (R Z4128 u14 14) u78 78) u84 84),Z319,Z319⟩,⟨(R u29 Z1255 29),(R (R Z5111 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,(R (R Z6572 u40 40) u104 104),Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7510 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z539 79),Z4375,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1418,(R Z5342 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,(R (R (R Z7635 u40 40) u88 88) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z802 u15 15),Z4804,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z7173 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R Z7762 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7806 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z941,(R Z4851 u103 103),Z941,Z941⟩,⟨(R Z1654 u88 88),Z5658,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z164,Z3864,Z164,Z164⟩,⟨Z1155,Z5005,Z1155,Z1155⟩,⟨(R Z1865 u104 104),Z6364,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2776,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z367,(R (R Z4156 u14 14) u78 78),Z367,Z367⟩,⟨Z1347,(R (R Z5139 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u107 Z2217 107),(R Z6719 u88 88),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2989,(R (R Z7544 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z571,Z4576,Z571,Z571⟩,⟨Z1451,(R Z5385 u84 84),Z1451,Z1451⟩,⟨(R u45 Z2384 45),(R Z6933 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3327,(R (R Z7672 u64 64) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7830,(R u1 Z37 1)⟩,⟨Z993,(R (R Z4906 u14 14) u78 78),Z993,Z993⟩,⟨Z1735,(R Z5828 u103 103),Z1735,Z1735⟩,⟨Z2628,Z7272,Z2628,Z2628⟩⟩,⟨⟨(R Z193 u84 84),Z3886,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1196 u88 88),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨(R u63 Z2807 63),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,(R (R Z5163 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2253,(R Z6782 u80 80),Z2253,Z2253⟩,⟨(R u60 Z3055 60),(R Z7574 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z591,Z4740,Z591,Z591⟩,⟨(R u93 Z1484 93),Z5439,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z6978 u88 88),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3413,(R (R Z7705 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R Z4945 u84 84),Z1009,Z1009⟩,⟨Z1772,Z6020,Z1772,Z1772⟩,⟨Z2681,(R (R Z7354 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z285,(R Z4060 u84 84),Z285,Z285⟩,⟨Z1214,(R (R Z5095 u14 14) u78 78),Z1214,Z1214⟩,⟨(R Z2001 u40 40),Z6512,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2862 u64 64),Z7496,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4322,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1406,(R Z5318 u84 84),Z1406,Z1406⟩,⟨Z2279,(R (R Z6810 u40 40) u104 104),Z2279,Z2279⟩,⟨Z3158,(R (R Z7606 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4764 u14 14) u78 78),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z7078 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z7732 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z4970,Z1111,Z1111⟩,⟨Z1833,Z6240,Z1833,Z1833⟩,⟨Z2755,(R Z7412 u80 80),Z2755,Z2755⟩⟩,⟨⟨Z329,(R (R Z4134 u14 14) u78 78),Z329,Z329⟩,⟨(R u93 Z1292 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,(R Z6600 u64 64),Z2160,Z2160⟩,⟨(R u113 Z2927 113),Z7516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4414,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u60 Z1422 60),(R Z5352 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),Z6834,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7640 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5599,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R Z7191 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,(R (R Z7771 u40 40) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R (R (R Z7811 u40 40) u64 64) u104 104),(R u65 Z24 65)⟩,⟨Z962,Z4861,Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),Z5698,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z7243,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z172,Z3874,Z172,Z172⟩,⟨Z1169,Z5014,Z1169,Z1169⟩,⟨(R Z1870 u104 104),Z6380,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2781,(R Z7438 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4162 u14 14) u78 78),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1353,(R (R Z5144 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u107 Z2224 107),Z6748,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z2994 u124 124),(R Z7551 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z575,(R Z4623 u103 103),Z575,Z575⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5399 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2448,(R Z6941 u80 80),Z2448,Z2448⟩,⟨Z3335,(R (R Z7677 u64 64) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R Z7851 u64 64),(R u1 Z41 1)⟩,⟨Z997,(R (R Z4910 u14 14) u78 78),Z997,Z997⟩,⟨Z1750,(R Z5972 u80 80),Z1750,Z1750⟩,⟨(R u60 Z2646 60),Z7287,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3979 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1202,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z1202,Z1202⟩,⟨Z1968,(R Z6460 u88 88),Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7466 u40 40) u80 80) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z475,(R Z4264 u84 84),Z475,Z475⟩,⟨Z1385,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1385,Z1385⟩,⟨Z2257,(R Z6786 u80 80),Z2257,Z2257⟩,⟨(R u60 Z3062 60),(R (R Z7580 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z599,Z4746,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),(R (R Z7001 u40 40) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,(R (R Z7709 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4953,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u107 Z1799 107),(R Z6056 u88 88),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2719 113),(R (R Z7372 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4076,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,(R (R Z5102 u14 14) u78 78),Z1218,Z1218⟩,⟨(R u45 Z2090 45),Z6528,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2867,(R Z7500 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z510 u78 78),(R Z4338 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,(R Z5328 u84 84),Z1410,Z1410⟩,⟨(R Z2294 u124 124),Z6815,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7611 u40 40) u64 64) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4787 u84 84),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1530 93),Z5544,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,(R (R Z7741 u40 40) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,Z4977,Z1119,Z1119⟩,⟨(R Z1840 u40 40),(R Z6296 u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2760,(R Z7419 u80 80),Z2760,Z2760⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4139 u14 14) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1321,(R (R Z5122 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2175,(R (R Z6616 u40 40) u104 104),Z2175,Z2175⟩,⟨(R u113 Z2939 113),Z7522,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4470,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1426 60),(R Z5363 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),(R (R Z6856 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7651 u64 64) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z894,Z4821,Z894,Z894⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5606,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2552 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z7776,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32852 ok32852)
