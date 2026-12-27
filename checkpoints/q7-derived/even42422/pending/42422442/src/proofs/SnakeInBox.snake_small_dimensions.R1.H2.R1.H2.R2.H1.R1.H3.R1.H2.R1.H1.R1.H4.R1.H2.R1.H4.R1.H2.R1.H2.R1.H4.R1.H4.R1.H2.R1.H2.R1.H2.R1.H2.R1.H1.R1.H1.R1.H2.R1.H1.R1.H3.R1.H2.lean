import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s40566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 134156257230956) (lf 57349)) (node (lf 101715094446217) (lf 1008906383028650038) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 783713202218582046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 1098963530357309448) (lf 778323) (lf 778323))) (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 6198817656675055681552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 7527136365566029725736) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234443) (lf 8264843990133075312664) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 8264952088618760306734) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461608) (lf 127552476479496) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516071190675) (lf 918823944785068062) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 92369446043676) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 109963377180726) (lf 1843401) (lf 1843401)) (node (lf 16443662547) (lf 134150351650836) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335435) (lf 3375385) (lf 972878685722312742) (lf 1335435)) (node (lf 1269899) (lf 12885426211) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 7379562407478526738462) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3391821) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875364007) (lf 8855193839290336739344) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922744) (lf 8265105207707556298792) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 1107975678689460260) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 900809545336029200) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 7084333434206809341976) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 8855337970971087274030) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429734148749317144620) (lf 1108004264716713992) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 30238650343447) (lf 1008913530189774888) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 7379508363183486566428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 9076626829067826954262) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 1153052358839484472) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 1335380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288604825) (lf 8855446048566051340318) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338135) (lf 1098963530759962638) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 8855220860888101011472) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 7527082324569524437036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1062957274601717828) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 83568521404440) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 7896071238244798824472) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124496039062568972) (lf 7084369478396991160372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8855504637150434525356) (lf 17181016076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615582834823) (lf 1080958479508570156) (lf 100615582834823) (lf 100615582834823)) (node (lf 1098979476296319124) (lf 109961632350236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415315) (lf 8855446071655795523656) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007731) (lf 135251071254566) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 1108013066178445416) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 6420151563962208682000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 7527055300772736909352) (lf 1564851) (lf 1564851)) (node (lf 15101321433) (lf 891797948437413910) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128105521160359) (lf 864770298930003984) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 8855337969871575646252) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 1108013062084804712) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 12013723795) (lf 12013723795)) (node (lf 7583834159) (lf 6198817663272125448220) (lf 7583834159) (lf 7583834159)) (node (lf 1827015) (lf 8855355988668131672116) (lf 1827015) (lf 1827015)) (node (lf 7584211049) (lf 135249460641806) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 1080959579020197934) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 7527028273677414498334) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 131955757547606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 135253084520516) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 17181818990) (lf 548883)) (node (lf 828746454143238280) (lf 12214362166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 95668115193886) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 698139315498287116) (lf 680011) (lf 680011))) (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 7084261372214724771856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 105564391079976) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 16509788278) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 15771984011) (lf 8855148807692109463576) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 7527091332868290822190) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992018976014504) (lf 972867688592605192) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 99516071190661) (lf 10603749406) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 7527046286976412385308) (lf 12148170899) (lf 12148170899)) (node (lf 1843345) (lf 112162400469046) (lf 1843345) (lf 1843345)) (node (lf 16309182643) (lf 140751985082388) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 1071975469710950438) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 1080973874818842696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543129) (lf 8265006123018195828766) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 7084324422609508073488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 123156577386536) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 891803996086911014) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956871) (lf 9663963152) (lf 9731956871) (lf 9731956871)) (node (lf 1062944631225090188) (lf 8855220865286147522584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167996939) (lf 8265060175009817395246) (lf 5167996939) (lf 5167996939)) (node (lf 15906726093) (lf 81373255860236) (lf 15906726093) (lf 15906726093))) (node (node (lf 30238650327059) (lf 13087604776) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740197) (lf 7084369465202851627036) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 112163071557696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805928259766) (lf 101166076067876) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 1044953873959944260) (lf 10000375941)) (node (lf 999903581552459926) (lf 14362001475) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 833265998702641304) (lf 6641602578033813061672) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843423) (lf 828747553519894548) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 7046766629) (lf 7379508356586416799760) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 98967589650476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 140750642962500) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957193) (lf 10939990040) (lf 1140957193) (lf 1140957193)) (node (lf 1071952929991475342) (lf 109961363914776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758980237) (lf 100067638165556) (lf 13758980237) (lf 13758980237)) (node (lf 13503521126143666995246) (lf 1153056753933271052) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 112160655638556) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1008918473160163404) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248919773) (lf 14497022008) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1108019663248212084) (lf 4765048839)) (node (lf 99517413531813) (lf 7379382255796850196496) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 8855220874082240544808) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 11006861348) (lf 17248821465) (lf 17248821465))) (node (node (lf 112710479093899) (lf 3244399) (lf 112710479093899) (lf 112710479093899)) (node (lf 128104447385737) (lf 8265042144118633463824) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 140753461534830) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 89620667334684) (lf 1220629) (lf 1220629)) (node (lf 7583670313) (lf 7084261378811794538524) (lf 7583670313) (lf 7583670313)) (node (lf 1826959) (lf 8265105214304626065460) (lf 1826959) (lf 1826959)) (node (lf 141303419363565) (lf 1153012773601722382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759285257) (lf 11678277678) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 698139315229851656) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293443) (lf 135253218738246) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3391763) (lf 6789149506826970382372) (lf 1204357)) (node (lf 972878684850667656) (lf 900827140743299136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543159) (lf 8264952079822667284510) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 109962437656616) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 747687708499165220) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 756694357259911184) (lf 25840603750411) (lf 25840603750411)) (node (lf 3020201997) (lf 7084306412609045069848) (lf 3020201997) (lf 3020201997)) (node (lf 15638012101) (lf 100067235512366) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 972878683709046792) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733705035423890) (lf 783718697226534947) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16308920467) (lf 7084333436405832597532) (lf 16308920467) (lf 16308920467)) (node (lf 16174915729) (lf 117659958689846) (lf 16174915729) (lf 16174915729)) (node (lf 7852433461) (lf 107762206408726) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 1153029269094957112) (lf 2483101701)) (node (lf 86321998758028) (lf 112163272949836) (lf 86321998758028) (lf 86321998758028)) (node (lf 101717107974313) (lf 7896125284738862252062) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241755165) (lf 747682759824424974) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782949) (lf 8855211853688846254096) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 7379481350381815316524) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 774708756306296856) (lf 96217938911371) (lf 96217938911371)) (node (lf 7449468967) (lf 7379508360984463310872) (lf 7449468967) (lf 7449468967)) (node (lf 1925323) (lf 1008901980485746734) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 101164465455116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517438318590189256710) (lf 810742494416699427) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322573477) (lf 7379562406379015110684) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509764628) (lf 117660629778496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913385) (lf 134151425392676) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 1153049061109858372) (lf 13221666949)) (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 499763) (lf 774711500521963560) (lf 499763) (lf 499763)) (node (lf 1826975) (lf 1044920335634071572) (lf 1826975) (lf 1826975))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825541129) (lf 98965710602256) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1071965573368102982) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 756694358065217564) (lf 9731956873) (lf 9731956873)) (node (lf 3154485289) (lf 112160387203096) (lf 3154485289) (lf 3154485289)) (node (lf 13758931085) (lf 8265006135112823734324) (lf 13758931085) (lf 13758931085)) (node (lf 132507192058031) (lf 91268994875406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 864786796906020910) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 8855446047466539712540) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 123158993305676) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181802716) (lf 134152767569976) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 1153056760107286632) (lf 13355786375)) (node (lf 125906229469349) (lf 5829873768000938803216) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 12349038648) (lf 827459) (lf 827459))) (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 112159850332176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 11543412780) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 8559928836122088685576) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 10940022812) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362412049) (lf 8264852999531353325596) (lf 4362412049) (lf 4362412049)) (node (lf 16040681615) (lf 7379562420672666271798) (lf 16040681615) (lf 16040681615)) (node (lf 17248952559) (lf 90169885884436) (lf 17248952559) (lf 17248952559))) (node (node (lf 1261038683667218440) (lf 900827139937992756) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 135801968418967) (lf 7527046288075924013086) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687640) (lf 747682759421771784) (lf 123159866687640) (lf 123159866687640)) (node (lf 3547567) (lf 15973679214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 8560118002699601379364) (lf 1204359)) (node (lf 221203) (lf 1008911880586788928) (lf 221203) (lf 221203)) (node (lf 35737953542185) (lf 7527091324072197799966) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454791) (lf 3293511) (lf 92918464454791) (lf 92918464454791)) (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 963862685006069800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 118758262923300) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448974183116652550) (lf 783715955024183312) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421238057828838834188) (lf 92369177608216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458493610) (lf 972886380290555912) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1237015) (lf 900827139132686376) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 8264925057125391384604) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069563076752) (lf 7527172407557188288576) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2023543) (lf 17181098006) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 1098997068683182136) (lf 4630618117)) (node (lf 1302559) (lf 13691543628) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 1080950779504394270) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810637) (lf 118757658837006) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793297612932) (lf 3490135) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825541159) (lf 7379481334988652527632) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 8264925065921484406828) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1071957876786708536) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 819744752580083736) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 117659421818926) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 127552744914956) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879251) (lf 918828887084204067) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 8855301932278463594524) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996332616565440534) (lf 918844280784126024) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105818216) (lf 14496874534) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1098997069622706246) (lf 1543577607)) (node (lf 1466531) (lf 16107044931) (lf 1466531) (lf 1466531)) (node (lf 516139) (lf 94569274638376) (lf 516139) (lf 516139)) (node (lf 193520556818524) (lf 10067337238) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 24740957888517) (lf 3342697) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716168335525) (lf 8264961079325340647440) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736542807803314182) (lf 8265006130714777223212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 130856380489838) (lf 16040927463) (lf 16040927463))) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362461225) (lf 117657945423896) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 8855337974269622157364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796782) (lf 14496677902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551489900690) (lf 95668451049518) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104703966975552176150) (lf 6420223629252828135454) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 15033172052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248821441) (lf 14497120324) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 6641602578041397330052) (lf 7526974222785304559632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094009373) (lf 7084369471799921393704) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 13288562758) (lf 942147) (lf 942147))) (node (node (lf 112710479093893) (lf 3342711) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 123154966773776) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 123156845821996) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 132506789388457) (lf 101164197019656) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46731190509573) (lf 774708756708950046) (lf 46731190509573) (lf 46731190509573)) (node (lf 11215908652483279650832) (lf 7084306414808068325404) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1679561) (lf 8855301946572114755638) (lf 1679561) (lf 1679561)) (node (lf 17248952553) (lf 108861583835156) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280507029) (lf 12080930868) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 94568603549726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 118757658787848) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 130857453863016) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 135255768875116) (lf 90117)) (node (lf 119307280490633) (lf 1080963977066709046) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1107970729612066824) (lf 778315) (lf 778315))) (node (node (lf 13745036271623) (lf 3506497) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 864783493069537320) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 15973179502) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772000427) (lf 85772107743256) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 8855247898978539700270) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 134149546344456) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516339626131) (lf 89620801552414) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 1974473) (lf 918834385179476022) (lf 1974473) (lf 1974473)) (node (lf 16443662515) (lf 135249863294996) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597579) (lf 3408153) (lf 8560118003799113007142) (lf 1597579)) (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 7527136360068471586846) (lf 3825639449) (lf 3825639449)) (node (lf 999920077649821850) (lf 1098963530625744908) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 92918464454789) (lf 3440973) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875298439) (lf 92368640737296) (lf 127005875298439) (lf 127005875298439)) (node (lf 17181450430) (lf 8855401018067335692328) (lf 17181450430) (lf 17181450430)) (node (lf 7047258149) (lf 140748495478820) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 9731956875) (lf 9731956875)) (node (lf 95119165653132) (lf 7379481339386699038744) (lf 95119165653132) (lf 95119165653132)) (node (lf 8560262138234951729288) (lf 109962840309806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 140751984984072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836387863) (lf 1080956280485314600) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771729391762) (lf 918839882737614912) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805995245751) (lf 8560172038198548529174) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 1153055657374416952) (lf 10000343173)) (node (lf 105014031999119) (lf 688195) (lf 105014031999119) (lf 105014031999119)) (node (lf 7084382990303170461848) (lf 123155906297886) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510338079) (lf 698140415546802196) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 57727112241161) (lf 95667175669776) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 810742496564248620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1071964473856475204) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 1008895936929988632) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 8265006119719660945432) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 7379517383576880857140) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856929839) (lf 972868788372684812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118207768879239) (lf 1080971124496269356) (lf 118207768879239) (lf 118207768879239)) (node (lf 1098977826827436180) (lf 918820091528314908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 123158724870216) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007723) (lf 17181229094) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 140753059381352) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 6641512492847125954576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 783718699776720936) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 1044920335768289302) (lf 17248821471) (lf 17248821471))) (node (node (lf 86321394720907) (lf 3309933) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 128104447402121) (lf 128104447402121)) (node (lf 118210990497927) (lf 109962706092076) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1071986464089030764) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 918823944650850332) (lf 14161207443) (lf 14161207443)) (node (lf 7583686673) (lf 6346391615862070296604) (lf 7583686673) (lf 7583686673)) (node (lf 1958087) (lf 112162266251316) (lf 1958087) (lf 1958087)) (node (lf 7584194665) (lf 17181032462) (lf 7584194665) (lf 7584194665))) (node (node (lf 13745439023113) (lf 1080959575597277230) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 756691604454309918) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 17181474884) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 135256305746036) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 13087719478) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655861) (lf 7084360459103108497438) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 698140415009931276) (lf 679963) (lf 679963))) (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553314) (lf 7526983229984559317008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 900812290088566824) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 2097179) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 8633859947400709554314) (lf 86871619387416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 7896026214343152943150) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 1153011673687425032) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 8855211860285916020764) (lf 16308936883) (lf 16308936883)) (node (lf 1974417) (lf 1008906378532257846) (lf 1974417) (lf 1974417)) (node (lf 1108019665060905138) (lf 90170020102166) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1089541) (lf 3375389) (lf 140751985229862) (lf 1089541)) (node (lf 10478164998020038606860) (lf 13422362691) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825541145) (lf 105563719991326) (lf 3825541145) (lf 3825541145)) (node (lf 6510321693) (lf 698140415144149006) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 7379472327789397770256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 131952670539816) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 118758397141030) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938927759) (lf 10939924496) (lf 96217938927759) (lf 96217938927759)) (node (lf 129753983254668) (lf 95667712540696) (lf 129753983254668) (lf 129753983254668)) (node (lf 1679563) (lf 8855355985369596788782) (lf 1679563) (lf 1679563)) (node (lf 15906726061) (lf 82472767504396) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836371475) (lf 783720896249823267) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740181) (lf 819740899725983772) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 1008911876090396736) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805928128694) (lf 14496858148) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 1062968272469459012) (lf 11074117765)) (node (lf 999903581552459918) (lf 14362894422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495894168) (lf 7084324435803647606824) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321375) (lf 882790749048438804) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 7527082309176361648144) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 7527091331768779194412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 118760544624710) (lf 7047274535) (lf 7047274535))) (node (node (lf 1224988445433233416) (lf 10201096216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 918817892505059352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 7379562419573154644020) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 81373390077966) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 1008892084881096732) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 13690896460) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443613405) (lf 127555697705016) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 140753864687732) (lf 9597689991)) (node (lf 95119098552453) (lf 684626313834856464) (lf 95119098552453) (lf 95119098552453)) (node (lf 1400987) (lf 95668786282536) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 11141341222) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 128105521160329) (lf 109960827043856) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496403) (lf 85767544659996) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362444817) (lf 7526983236581629083676) (lf 4362444817) (lf 4362444817)) (node (lf 1958031) (lf 117659824472116) (lf 1958031) (lf 1958031)) (node (lf 16175194349) (lf 1071975468100337678) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261021641035644936) (lf 11677491246) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802102669479) (lf 6641602572536254922782) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622395033) (lf 10402988040) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 17181491270) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 972868789983297572) (lf 1335429)) (node (lf 972878684850651272) (lf 918839888039215168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339772715033) (lf 8855247890182446678046) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869320014209030) (lf 3211591) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 6346436645261274316816) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 918826688598081576) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283))) (node (node (lf 25840603750407) (lf 878294295977984016) (lf 25840603750407) (lf 25840603750407)) (node (lf 7315234853) (lf 7379454317788934766616) (lf 7315234853) (lf 7315234853)) (node (lf 13490495625) (lf 7379562416274619760686) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 1153022668803866632) (lf 15906726091) (lf 15906726091))) (node (node (lf 810731505810817156) (lf 783718705078321192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929043885775664726162) (lf 7527055294175667142684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101141137) (lf 8855446061760190873654) (lf 15101141137) (lf 15101141137)) (node (lf 16443662517) (lf 14496743446) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 972886383511781432) (lf 4630585349)) (node (lf 120956816408724) (lf 963882476215304227) (lf 120956816408724) (lf 120956816408724)) (node (lf 101717107974297) (lf 8265060166213724373022) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 828747553117241358) (lf 15101305037) (lf 15101305037))) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 94567664025616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 7527055302971760164908) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 882806692436803640) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 878296495538143256) (lf 10671480971) (lf 10671480971)) (node (lf 7449600047) (lf 8264952076524132401176) (lf 7449600047) (lf 7449600047)) (node (lf 1663115) (lf 1080959575597416494) (lf 1663115) (lf 1663115)) (node (lf 16175177933) (lf 107761535320076) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 810742501865848876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322573461) (lf 7527136358968959959068) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 135250937036836) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 1044953874094161990) (lf 13221798021)) (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 499739) (lf 7895981175048344272936) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 1062934734143586324) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046897705) (lf 7084369458605781860368) (lf 7046897705) (lf 7046897705)) (node (lf 47833655336967) (lf 7379562415175108132908) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731940489) (lf 878294296783290396) (lf 9731940489) (lf 9731940489)) (node (lf 4362461229) (lf 1008889885857841176) (lf 4362461229) (lf 4362461229)) (node (lf 14832738445) (lf 8855301945472603127860) (lf 14832738445) (lf 14832738445)) (node (lf 16175194287) (lf 101164599672846) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145159) (lf 900827139535339566) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 123155772080156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 131955086458956) (lf 135804116164759) (lf 135804116164759)) (node (lf 16376496348) (lf 135252279214136) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 1153056760912593012) (lf 10134610055)) (node (lf 99517413499013) (lf 6420169578360718196752) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 810740297540993064) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 13154607172) (lf 876647) (lf 876647))) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560118005452542083208) (lf 1008885487811330064) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 8855401020266358947884) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 81372987424776) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46731190542357) (lf 10469531676) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834153) (lf 8855148809891132719132) (lf 7583834153) (lf 7583834153)) (node (lf 14966907023) (lf 7527136373262611120182) (lf 14966907023) (lf 14966907023)) (node (lf 141303419347177) (lf 91269397528596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261038683667202056) (lf 918833290969448500) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 135802505322663) (lf 774706002963824670) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374549144) (lf 828747552714588168) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 16376332404) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 972886382169604132) (lf 1335431)) (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 8264961087021922041886) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 118757658820620) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499207) (lf 3342663) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875314855) (lf 7379454313390888255504) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744825) (lf 1008898681950863400) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879765196810) (lf 878297594512916496) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 95119232770189) (lf 7527046284777389129752) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 8855301942174068244526) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1044953869933412360) (lf 1941613) (lf 1941613))) (node (node (lf 17044108140563) (lf 918826693899681832) (lf 17044108140563) (lf 17044108140563)) (node (lf 64325255864341) (lf 8855220867485170778140) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 900825484228100160) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 6789140491931134230550) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 1108004267937939512) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 13690830915) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288703145) (lf 10603888670) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832738461) (lf 1044920335231418382) (lf 14832738461) (lf 14832738461))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2751782921) (lf 7527055287578597376016) (lf 2751782921) (lf 2751782921)) (node (lf 55531042086981) (lf 8855220876281263800364) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 891820488761327684) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 900827138058944536) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 100065759117336) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468941) (lf 8855446057362144362542) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676909) (lf 129751768203276) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301511) (lf 918828892922937388) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 8855355999663247949896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105818168) (lf 127554489745446) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 1108004268877463622) (lf 2617319431)) (node (lf 1351717) (lf 16107724912) (lf 1351717) (lf 1351717)) (node (lf 516123) (lf 6715398561528040243240) (lf 516123) (lf 516123)) (node (lf 193520556818524) (lf 738675561106538518) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42333143932933) (lf 3359083) (lf 42333143932933) (lf 42333143932933)) (node (lf 92919941079177) (lf 100065222246416) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 8855301941074556616748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1062977065811017832) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 10134659219) (lf 10134659219)) (node (lf 3154452497) (lf 8855446045267516456984) (lf 3154452497) (lf 3154452497)) (node (lf 1663175) (lf 109963242962996) (lf 1663175) (lf 1663175)) (node (lf 1974385) (lf 127552879132686) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 963877534318641198) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 6641584558137745408030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 16107044948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303352131776) (lf 127556503011396) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 702640712344371216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1769627) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154485291) (lf 131951059927056) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 131952938975276) (lf 13490512069) (lf 13490512069)) (node (lf 128108474212521) (lf 107761266884616) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801187861) (lf 783715955963707422) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161132335144) (lf 7527028272577902870556) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1843405) (lf 105565330604086) (lf 1843405) (lf 1843405)) (node (lf 1153054011731837160) (lf 14496727060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094462601) (lf 12080144436) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 6641611579735509680158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 1044920334828765192) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 134155988795496) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 17181802604) (lf 90119)) (node (lf 119309428007061) (lf 12214255651) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 140747891343368) (lf 1007711) (lf 1007711))) (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 6641539514444890226704) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 8265006128515753967656) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 16375832692) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452171) (lf 6420178589958019465240) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 98967723868206) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 135249057988616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657349) (lf 963877533244899358) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691405331) (lf 6641602571436743295004) (lf 3691405331) (lf 3691405331)) (node (lf 1646737) (lf 7896125297933001785398) (lf 1646737) (lf 1646737)) (node (lf 16577880275) (lf 17181081620) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335443) (lf 3424537) (lf 972886382303821862) (lf 1335443)) (node (lf 10478020865789331144716) (lf 12885450816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953443865) (lf 864777995511398430) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 1107970729880502284) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3457357) (lf 92919001325701) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 6420241635954756255760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17181450424) (lf 117659019165736) (lf 17181450424) (lf 17181450424)) (node (lf 7315693637) (lf 828753601303609382) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 107212048072720) (lf 87420906365063) (lf 87420906365063)) (node (lf 129753983303844) (lf 783709903683698712) (lf 129753983303844) (lf 129753983303844)) (node (lf 1663051) (lf 918829987132964910) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1153049057083326472) (lf 16175177963) (lf 16175177963))) (node (node (lf 30238247673863) (lf 11274616867) (lf 30238247673863) (lf 30238247673863)) (node (lf 93091568007182266614972436) (lf 8855247889082935050268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 46734814781461) (lf 7896125303430559924288) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805189939383) (lf 140751985098774) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 1153056756886061112) (lf 11074084997)) (node (lf 855771350710796430) (lf 1597524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992488) (lf 131951999451166) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054815) (lf 738675560972320788) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 3825541157) (lf 6715425569931664982032) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311429) (lf 8264952087519248678956) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944167) (lf 1098986071620747332) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 1080953530968047640) (lf 1140973581) (lf 1140973581)) (node (lf 855780147877691534) (lf 105563317338136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601103884) (lf 819754093865517108) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1648379043718709350) (lf 972885281047347212) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 118209782161559) (lf 11543085091) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098979476296204436) (lf 7896125283639350624284) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881991) (lf 131954818023496) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248985325) (lf 107764488110136) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 2617434119) (lf 3506485) (lf 140753327816812) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 6715299469142098378768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564827) (lf 7895990182247599030312) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 1071941933532561430) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743115) (lf 3342701) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716168319113) (lf 8855301925681393827856) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503909063) (lf 918828887621337132) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1099008061853302892) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 918820090991370268) (lf 14161436819) (lf 14161436819)) (node (lf 4362444841) (lf 6420178592157042720796) (lf 4362444841) (lf 4362444841)) (node (lf 1630351) (lf 1008905279020630068) (lf 1630351) (lf 1630351)) (node (lf 1657386792662171752) (lf 972868788506902542) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759301653) (lf 1080971124630487086) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091735) (lf 7895963155152276619294) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 698134917183275016) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 14497136710) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 17181868148) (lf 1106053)) (node (lf 972878684850667668) (lf 900825489529700416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558569) (lf 7379508364282998194206) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 10403020812) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 711647911599128592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 8265042157312772997160) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 2097307) (lf 1892515) (lf 1892515))) (node (node (lf 25839664226315) (lf 107214463729699) (lf 25839664226315) (lf 25839664226315)) (node (lf 1417261) (lf 6641584554839210524696) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 972868788104249352) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 774711505823563816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 16174915785) (lf 12214501430) (lf 16174915785) (lf 16174915785)) (node (lf 2007157) (lf 91269531746326) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 3391773) (lf 1153049059096592422) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 13423370312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94298575369917379513745432) (lf 109961766567966) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6241820749) (lf 10403037198) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 3473749) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 7527046280379342618640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 6715398563727063498796) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 9664225296) (lf 10671497359) (lf 10671497359)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 112161863598126) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 90169349013516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371463) (lf 783720904101576748) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025331) (lf 8264961085922410414108) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509879316) (lf 1080969471202066496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1112522164304265398) (lf 127554355527716) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 1071975471724216388) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 15033172003) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845361676440) (lf 7379472340983537303592) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827031) (lf 891797948303196180) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 57728185999397) (lf 810727103401459728) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 7896026213243641315372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1044943975603830854) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 13087473688) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664227982) (lf 7896125281440327368728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 7527136372163099492404) (lf 14832738501) (lf 14832738501)) (node (lf 132507192090799) (lf 82472901722126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 810743601377476654) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508503) (lf 10469670940) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 8265105227498765598796) (lf 135804250415255) (lf 135804250415255)) (node (lf 17181868268) (lf 129754720993336) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 140753998905462) (lf 10134560903)) (node (lf 125905692598437) (lf 8855121781696298680336) (lf 125905692598437) (lf 125905692598437)) (node (lf 104465551409306) (lf 6715425583125804515368) (lf 104465551409306) (lf 104465551409306)) (node (lf 843877) (lf 11141079078) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (node (lf 828755251310133384) (lf 918813494458548240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 78074452492296) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004465171) (lf 107212853379100) (lf 29139004465171) (lf 29139004465171)) (node (lf 7583834157) (lf 711654508668895260) (lf 7583834157) (lf 7583834157)) (node (lf 16040681671) (lf 123157382692916) (lf 16040681671) (lf 16040681671)) (node (lf 141303419363561) (lf 140751985033230) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261038683667218452) (lf 13087653934) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 100617327796375) (lf 6715389548831227346974) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 9127813128) (lf 123159866687688) (lf 123159866687688)) (node (lf 3449251) (lf 15571026024) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 8560036937906308562980) (lf 1597573)) (node (lf 237595) (lf 105564055699520) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 98966650126366) (lf 3825655849) (lf 3825655849)) (node (lf 1810587) (lf 828747552983023628) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869320014209028) (lf 3227975) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 6420223621556246741008) (lf 96218610196615) (lf 96218610196615)) (node (lf 864796144030826654) (lf 7896125290236420390952) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 81604190059559036492267526) (lf 774708755769425936) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7315234829) (lf 8264898033328603856920) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 7527136368864564609070) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 972885280778911752) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733704834072708) (lf 819747494782369827) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 783712102706954268) (lf 1482805) (lf 1482805)) (node (lf 16174882961) (lf 123157516910646) (lf 16174882961) (lf 16174882961)) (node (lf 16443547829) (lf 127553416003606) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1153030368606601272) (lf 1409392645)) (node (lf 120956816408716) (lf 1008918477656555596) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115288719529) (lf 112160789856286) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 882790748645785614) (lf 1843421) (lf 1843421))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 6715398548333900709904) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 783720898799976492) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 891813891691561016) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 783715955561054232) (lf 11745222795) (lf 11745222795)) (node (lf 7449468943) (lf 98966247473176) (lf 7449468943) (lf 7449468943)) (node (lf 1679437) (lf 11677630510) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 108861046964236) (lf 16175177901) (lf 16175177901))) (node (node (lf 87421443301523) (lf 864785697394393132) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 864776895999770652) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 123158187999296) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 17181212708) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1105927) (lf 3391789) (lf 1062968272603676742) (lf 1105927)) (node (lf 1368227) (lf 16107044899) (lf 1368227) (lf 1368227)) (node (lf 1007677) (lf 8264916056523206393896) (lf 1007677) (lf 1007677)) (node (lf 193520556818524) (lf 1071941933398343700) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 7046766601) (lf 7379517363785671557136) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504451858498) (lf 7527136367765052981292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724123619464) (lf 774708756574732316) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154485265) (lf 10201235480) (lf 3154485265) (lf 3154485265)) (node (lf 15906480269) (lf 105565196386356) (lf 15906480269) (lf 15906480269)) (node (lf 16040943791) (lf 107761669537806) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 918829992434565166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 131951865233436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 14362001492) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248952545) (lf 17181376568) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 6641530507245635469328) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 13154345028) (lf 843843) (lf 843843))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936279962468488) (lf 9664364560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1477237857281687620) (lf 117659287601196) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 132506789404841) (lf 90169080578056) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29138736029701) (lf 13087506460) (lf 29138736029701) (lf 29138736029701)) (node (lf 7583637521) (lf 86871887822876) (lf 7583637521) (lf 7583637521)) (node (lf 16040648847) (lf 864791189650931766) (lf 16040648847) (lf 16040648847)) (node (lf 16175177961) (lf 101165002326036) (lf 16175177961) (lf 16175177961))) (node (node (lf 84122774184073) (lf 1008905283517022260) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 8264916051025648255006) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 882790748243132424) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 16510550134) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3293463) (lf 140751985213476) (lf 1597575)) (node (lf 1302683) (lf 1080969474624847936) (lf 1302683) (lf 1302683)) (node (lf 4362543157) (lf 8855256897381701435422) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325703) (lf 3408201) (lf 92919001325703) (lf 92919001325703)) (node (lf 127004935774343) (lf 7527028265980833103888) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953567416) (lf 1080956277062533160) (lf 12953567416) (lf 12953567416)) (node (lf 7315726437) (lf 1062939682415673380) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448981879765196806) (lf 878301992559493136) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130303739125925) (lf 8264916047727113371672) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270217) (lf 105564793733166) (lf 14564270217) (lf 14564270217)) (node (lf 62129722712141) (lf 1062968268442927112) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238247673875) (lf 92369916166184) (lf 30238247673875) (lf 30238247673875)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 6789149499130388987926) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 140751985377336) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 13691805772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288703129) (lf 8855401012569777553438) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810589) (lf 1062934733740933134) (lf 1810589) (lf 1810589))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7046766631) (lf 783705505637187600) (lf 7046766631) (lf 7046766631)) (node (lf 46734412128261) (lf 95669054717996) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 118760410406980) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 918823944382414872) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 7379562404179991855128) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 123156980039726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307497500845) (lf 134149814779916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985504407) (lf 918841537910636588) (lf 100615985504407) (lf 100615985504407)) (node (lf 828761849185206420) (lf 900805693018800156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248573974) (lf 112163608428616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716105719864) (lf 130853024677926) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 140751985492038) (lf 4764803079)) (node (lf 29140078370853) (lf 5756068777307456864272) (lf 29140078370853) (lf 29140078370853)) (node (lf 1007679) (lf 7084333443002902364200) (lf 1007679) (lf 1007679)) (node (lf 23623114846) (lf 828744803063103510) (lf 23623114846) (lf 23623114846))) (node (node (lf 42334217805837) (lf 3178861) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 7379562399781945344016) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504384708614) (lf 105564659515436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 12013707411) (lf 12013707411)) (node (lf 7583686697) (lf 123155503644696) (lf 7583686697) (lf 7583686697)) (node (lf 1958091) (lf 7896125296833490157620) (lf 1958091) (lf 1958091)) (node (lf 62129856946281) (lf 130851414065166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900678) (lf 1008901984982138926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 6715371534432717832222) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 8855446079352376918102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 8264843985735028801552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 100066832859176) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1769595) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 7181033515) (lf 6420169582758764707864) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 7084360467899201519662) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 108860778528776) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83417800140907063963435012) (lf 810737553727979550) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124825265393434640) (lf 8264898035527627112476) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1974477) (lf 8265042165009354391606) (lf 1974477) (lf 1974477)) (node (lf 1990771) (lf 129752305074196) (lf 1990771) (lf 1990771))) (node (node (lf 119307280507017) (lf 13087703092) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 6715398556030482104350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 1062934733338279944) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 135255500439656) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548871) (lf 3162383) (lf 135255903092846) (lf 548871)) (node (lf 119309428007049) (lf 12215148598) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813353) (lf 8855220868584682405918) (lf 31339772813353) (lf 31339772813353)) (node (lf 778267) (lf 698136016963354636) (lf 778267) (lf 778267))) (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 6715326490739862650896) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 8855301938875533361192) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 16510050422) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 8264852997332330070040) (lf 15772016811) (lf 15772016811)) (node (lf 13490512009) (lf 7084369475098456277038) (lf 13490512009) (lf 13490512009)) (node (lf 1080992019110232232) (lf 17180983304) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 99516339658901) (lf 10940039198) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 7084324429206577840156) (lf 12282405043) (lf 12282405043)) (node (lf 1974497) (lf 8265060179407863906358) (lf 1974497) (lf 1974497)) (node (lf 16577880243) (lf 972886381095862292) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 3490073) (lf 1044953871946678310) (lf 1597587)) (node (lf 10478164980977407000588) (lf 13087801408) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543145) (lf 7896071241543333707806) (lf 4362543145) (lf 4362543145)) (node (lf 6510321749) (lf 140747891376140) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3490125) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707362447522) (lf 6715389541134645952528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 8855446054063609479208) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 882796796832153638) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387271) (lf 1080953530431176720) (lf 96216999387271) (lf 96216999387271)) (node (lf 129753983303820) (lf 7895990173451506008088) (lf 129753983303820) (lf 129753983303820)) (node (lf 7181279307) (lf 7896125293534955274286) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 78074720927756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447000599) (lf 11275624488) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 8265060184905422045248) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 91270471270436) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 972886384317087812) (lf 13221568645)) (node (lf 999886538786652302) (lf 14362632278) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495992472) (lf 6420241649148895789096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101321431) (lf 747682760227078164) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 2751766537) (lf 7084360451406527102992) (lf 2751766537) (lf 2751766537)) (node (lf 1026932878649893058) (lf 8855247897879028072492) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 1107993270875504708) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140973577) (lf 1080971123154092056) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664260774) (lf 900803493995544600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 8264961099116549947444) (lf 13758980293) (lf 13758980293)) (node (lf 13503521126143666995246) (lf 1153029266142167052) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 8265060165114212745244) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 963882476215369804) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248985309) (lf 108863999754296) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 140753462034542) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 7084234350616960499728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 8264925063722461151272) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 11007123492) (lf 17248821469) (lf 17248821469))) (node (node (lf 95118293049483) (lf 3162479) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160357) (lf 105562780467216) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430036103) (lf 7896125292435443646508) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1099009161364930670) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 918841536836894748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020234769) (lf 6715326497336932417564) (lf 3020234769) (lf 3020234769)) (node (lf 1958111) (lf 12080283700) (lf 1958111) (lf 1958111)) (node (lf 132507192107241) (lf 8560036925811680657422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 11677319203) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505339063) (lf 92369580261406) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509721) (lf 698136016694919176) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 127556637229126) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 17181884534) (lf 1138821)) (node (lf 7969822186296669536392) (lf 900825483422752832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 7527082316872943042590) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 9396248588) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 8264852992934283558928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 8855337967672552390696) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 2097275) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 878285499884830736) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009381) (lf 6715371531134182948888) (lf 4094009381) (lf 4094009381)) (node (lf 14564270277) (lf 8855256906177794457646) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261412394) (lf 1153012773199069192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 702645114753925252) (lf 878296496611885096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16308953267) (lf 6715398554930970476572) (lf 16308953267) (lf 16308953267)) (node (lf 13758963857) (lf 8265105215404137693238) (lf 13758963857) (lf 13758963857)) (node (lf 7852679253) (lf 101165136543766) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1153052357631524902) (lf 1409359877)) (node (lf 121506572181645) (lf 112155823800387) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 918821191039942686) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 738675560569667598) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7084333445201925619756) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745239183) (lf 13087408144) (lf 11745239183) (lf 11745239183)) (node (lf 3154436111) (lf 7084360455804573614104) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 963865983540953134) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 91268860657676) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 12885590080) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805122822326) (lf 129753378816036) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 140751985475652) (lf 11074183301)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 516157) (lf 7527046293573482151976) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 118757658886164) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727112224777) (lf 8264952072126085890064) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878448541828) (lf 8264961094718503436332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1062958374113345606) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956877) (lf 734173611149213724) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 8265060162915189489688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480325) (lf 864790090139303988) (lf 15906480325) (lf 15906480325)) (node (lf 16175194343) (lf 90169483231246) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 819750800632234030) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 117661435084876) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181868252) (lf 130854232637496) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 1153055660595642472) (lf 11208302727)) (node (lf 99517145063557) (lf 83572547584016) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 12349300792) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936279962468516) (lf 8265060158517142978576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 1008900880974118956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 6124958618387998687240) (lf 7584161833) (lf 7584161833))) (node (node (lf 46731190509587) (lf 1008895937198424092) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583670289) (lf 7895918118056491204636) (lf 7583670289) (lf 7583670289)) (node (lf 13624729743) (lf 131953475846196) (lf 13624729743) (lf 13624729743)) (node (lf 16175194345) (lf 1153052356020912142) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330428896601853558792) (lf 864790095440904244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 7084324430306089467934) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905540248) (lf 738675560167014408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 15839461484) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1153012775078117412) (lf 1138823)) (node (lf 253979) (lf 963875879145439267) (lf 253979) (lf 253979)) (node (lf 3825655833) (lf 7084369466302363254814) (lf 3825655833) (lf 3825655833)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432583) (lf 3260743) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 6715371526736136437776) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 112161460944936) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 891802896575283236) (lf 1990819) (lf 1990819))) (node (node (lf 9961376916589078724614) (lf 878296495001272336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926403915789) (lf 8855193843688383250456) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 864786791604420654) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 1153029265873731592) (lf 16040943787) (lf 16040943787))) (node (node (lf 810733705035423876) (lf 900812295390167080) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079569) (lf 131953610063926) (lf 16175079569) (lf 16175079569)) (node (lf 134706416615604) (lf 135249997512726) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1044953873154637880) (lf 2483134469)) (node (lf 990878240020267148) (lf 1008918479804039244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 1008893184392724510) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 7084333429808762830864) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1044936279022436408) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 810737553325326360) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 8855401021365870575662) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 14496661516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834835) (lf 900827139401121836) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 8265006121918684200988) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 131954281152576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852597305) (lf 101166210285606) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1071975471858434118) (lf 1006706695)) (node (lf 1400995) (lf 16107462768) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 8855211866882985787432) (lf 516147) (lf 516147)) (node (lf 193520556818524) (lf 1107970730417373204) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999369) (lf 7527091316375616405520) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 864785692092792876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 127557845606504) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1543675923) (lf 1543675923)) (node (lf 7583686701) (lf 8855401009271242670104) (lf 7583686701) (lf 7583686701)) (node (lf 130305886822541) (lf 900818887158333492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 108861181181966) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 918841538044854318) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 6346436652957855711262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1080987063388209236) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248952513) (lf 108864805060676) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 7084252365015470014480) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094074909) (lf 98967321215016) (lf 4094074909) (lf 4094074909)) (node (lf 843811) (lf 13288824902) (lf 843811) (lf 843811))) (node (node (lf 95118293049477) (lf 3309943) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962452104) (lf 117657408552976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1477220814650114056) (lf 8855446056262632734764) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108608430249) (lf 91268592222216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801155093) (lf 756694358199435294) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583834129) (lf 6420223628153316507676) (lf 7583834129) (lf 7583834129)) (node (lf 1071978770662473870) (lf 8265006136212335362102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248952557) (lf 107762072190996) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094462613) (lf 1080962877555081268) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 8855211861385427648542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866572952) (lf 891797947497889800) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227913) (lf 2097368) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 1153049058962374692) (lf 1204363)) (node (lf 1269907) (lf 1080969471201927232) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 100066161770526) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3457353) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059360903) (lf 8264898028930557345808) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 11274977320) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 864780748316999696) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125901) (lf 94568200896536) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 8265042160611307880494) (lf 15638012041) (lf 15638012041)) (node (lf 62129722466349) (lf 1071975467697684488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17044108140551) (lf 1008898686447255592) (lf 17044108140551) (lf 17044108140551)) (node (lf 93089501971846011145191444) (lf 7084360458003596869660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 972878684648570902) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 1153049060304551992) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 123156241842260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101716973658265) (lf 117658348077086) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826911) (lf 1071941932995690510) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 8264925050528321617936) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1044942876092203076) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 918817891968114712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 864774696976515096) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052438445024641036) (lf 131953073193006) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906480301) (lf 135249326424076) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171548823) (lf 1008900885470511148) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098979476296319140) (lf 8855337961075482624028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 13422461000) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 134151559610406) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1099005866923688040) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 6198790635077291409424) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124558540946620442) (lf 7379481348182792060968) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 23623114844) (lf 882790749182656534) (lf 23623114844) (lf 23623114844))) (node (node (lf 80999653353768227677749252) (lf 3195245) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168335497) (lf 7527136352371890192400) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430052551) (lf 7527172396562072010796) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1099005862830047336) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 14161191059) (lf 14161191059)) (node (lf 4362461201) (lf 131951596797976) (lf 4362461201) (lf 4362461201)) (node (lf 1663119) (lf 8265060178308352278580) (lf 1663119) (lf 1663119)) (node (lf 7584211053) (lf 134149948997646) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551422750854) (lf 1080959575597105187) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 7084306415907579953182) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 123159664394326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 134153572876356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 85771570872336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 7379562412976084877352) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 15570526312) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 810743596075876398) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 14496628744) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321931657363) (lf 819744752982736926) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161132302352) (lf 8855193845887406506012) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1679505) (lf 8855337975369133785142) (lf 1679505) (lf 1679505)) (node (lf 16577896691) (lf 130851816718356) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007063) (lf 864791194952532022) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 1071941932593037320) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 17181769832) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p40566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc23648f990f623e2155c255055547ae3598704a3d30ee43cb516f912645a204ac6d522dd024e38887408003024c0008094a3cf0cc43a451e589fe1bfa8f1c3eb0555476e25791daa3c31b5c8a551df860e11b28a8d1511115476e02891daa3bb094436b828ea21b1b7c88651db8a2a13328aec25103ce0f248ae8092a3b30cbc14651d79132473414651d590f6226c8b451d3809204228a1d14310a547460068019239f0ee40c951cd917e21428e5c6e111e2171e34787588b87171c2e18622a39344cc46951c786620a328a1c87b113613622f0c4b10a02450a2efc5df0c2e17828e2c77f0d7a1a628e1c5f709be17c28e0c6bd2289423e257908e91d70f4447551bf9036225a8dec6d30b6a136a3fdc8bf0ff546ee0fe806d01710ffe372807109d10ff61fe846107fd46e6020814d230d46de3588704a247093c89148eb84a223aa8dac1db03b2004409680b4a367213c405c8f5101546c634a8689235f172c27451ad802200340ea51ab801a075a475c6cb00ca0a3a40dc8eb103546a617585210175435e03e90d6a34f144435986fea34b01040598017020507767e481e91ef507660ee801903b1468e8d191a51f5a0b2c7e551a5859e0b5c7d451a39e023be41668ef4a343094c0258278a33f107c2038419166d46762158427165d466e7bd8fc903ca3e4a11ac0e90469466628e866aa32f1c443ac43e7826600a21f0c3e707c211b28cac48f07ed464e34b8028a323056c0eb518f8cfa236633f87588fbf21ec46c43178fbe234a131c24f006e0c5c131518d82b6064a8c5c0c3027d46263268622a30f030c08147af8efe1e5a3d5c7ab0d121eba855c21d2156188a8c2c255055b1b9c15651838916437a124c6510491460623184a290d723fc435517f8f3e2cea8bec4af0d7a133a8bdc32506560c04080424b8926092a8bcc48b0eb145de0618100a2eb088410d8100a2e7095c1808028a2e31b4c02e84d92292024a8a5c05d229545be1e5828ea2db122c24e48918fe61f7e3ef889109b145ae00d8698a2d31b5c26cc4a909b1131e25784c6a0d341a43db903aa2cf12a403484daa2cb0e1c23651638f6640da8b0c46b0645457e12a86e30d314576147915ba1161fca8acc1630b86168a8abc2df0dc601bc154515580d603228a9c08f108321048a8c9070fe9216e47a885aa29f1bcc146914da116234a42bc90510ad452e25484d9011e452644889050fe5451e17f8344915723fc4555145895e145c8a1c0470999450628a86fea27f0144266513d8db21c026bcc429082e35e289dc417085235c289cc8c30cb144de3788c8691fb11cc24c47ed8fda23f225fc4a7097d135625484d4a26b20fc899c905112144c68988fbb05623eb2898c2c9057a3e9a897c24f04c544b603680b4a2571b6437f512984aa1b8c34c801d0555449e4018842a24b1e043115123872e1a8c01d826481930bfc064813e8213056c0c74105820a003c084509189224242890c217090a068411f45fd9192232c4414545843a09222a0c5410bfa151288fc6270ca944762dd911b916e20ea88cc6390fa1065e3e787d10efe1adc34c4191832200440cb40bd84a6011435f83b705ca09fa05dc0bd001a02ea88bc05109911f8e2d085650bb51f8600587e30fc1445606385490205444e2e98622a2232314412c8ff1049443e35984c6a21b09541f482e10555442e3518262a1df12c4877510987f60e1c0ca51078b9213a219dc0c9067604fa882c38f08d9440e1c383f8a203153431150fd895e43f287fc4af04a6014c01450fd899e15e426648e7920a239a87dc55b0ac2174431150f99c7e188a87bd0f311a943d636080530995223e45f888ea1e7241c42050f1880a2c32877c5cb0a0613a2424c15d08d91fae3f588488197088406550e384d600a241ec5650ac60d2a3f8c83d0cb61fc44664837a1c620da876c255055943ae0b081d4a1d3056c0ea50e78c6e08d2872c13d0695438e48588c0a1c304f486fc2ff0695092e328821d027a092a868c21b21a1437612a86e905592236446880391ea200a86dc21b04692056475881491c323d447048678fe2219a86cc9071115435e37482aaa1ab2304459c90b1165434e41688c290ab242442a48b78fda22da45cc8b9119621b2864c21b2191434631d8234a19f223c45f8846a19b18e42ac507b8c7641ea865c86311fe20ba864c63d0469431e1bb83611571431617f8346a1871b6c37f473d85fe1cf41368324a18319f43d447099fda1edc7e447078e0e19f438448f18dc21ea23f7c7ef11e142fe220849ca17b10f424e434f88ce0d3a85dc0f9046942e612b825908d942de17f8326a16b1ecc7e450b38e7e1f4a858c7b11fd942be43f882d921220b2856c269064542ae0b18248a15321fc430c90910c1248e25984b50c45248649189210051429e20590a587060e8a851c59d0b5942862ce85baa13f0ea484d509d870e426e17f846ca13305a40f65097830e08ca84ac38307ad424e21c8210a12308740de8248a11f1af4266508d907e422e482884a910b1fc444248cf8fbe233c33d5089887202740e08210a10f056c0145085843a092a841c87d2103242c41b507f819a0c9a83ec43b093941ee10d80fd046908ce10d8232a0f308543158473045141de10b8643090208fa32fc0b10425197632f85f90cb941d638c846b0c45) (q (ReplayFast.packedGroup 6 0x4a761a1929b8dc643b28e6c34323994a6621b849ca51f0c7c38a928e9023196440888c2a40b018c8f8833524094a5e1c383bc8e171c2c3a452958dce0aa2949d0d9097d0476183869882370474002811aa5230cd43a4528f818a0c2a946c2b911794a2e24684a2911b1a940608039062a038444684bea38b12348e252898db21abc3b38700a50f21e422552858d72133a941d13322d1232e38888ca8d531aa426051bd834e136a337c90b109e19bc8de52818d42242a93fc32f051949f617180b88fcb1f9408c527b808e1acc26551d7865e475a93cc6db0e0949de2468244a4eb124412251d587924752939c38902cd49c63b686fea0330b8c03780b6a02b1b6c90d5011a02a406415e90108fcb202c3f2526f8c96091a936c07122b949ae02392698d664822933c52f0195499674b8622a4c719441235261a4ba1a8401e88d521b2130292fc061065e1b2c146525d8d421bca8d9c061065e0a348d9811ca4b7018c90a51cfa39e45a2920c6b9099548f60fe85f2a46f14cc014522b81c600a290ad1690dae0cbc8e751f58c9642128ecc637046d475e08c91b30519473e44d88530519405616982b92029473637182a8a38b194484251bda45a1d228dac6af0dfd458e37484e8a2bb1b74274514d88da1c5c3ac51419246490289fc4af227d2036030880ca21701cc8da50bb857e4572485c6cb2299242634e91f4920f1b8491e49058d9e475a384c7091fe523fe10291ce91e7015c91b48db8ebe48aa468c05b23b1232e25791c4919301a48e648bf895246f245ec069242922ee3d89162915f093c88548a78d664502114c215045108ee10b823a8483085c12048878c7642ea130c24f04c1099e127826684bf093c12f4265849e0992115c215045508b610a822c844b08541124227842a089a261c4a7098508fe10b823e847b085c11e429184a20a42144c2510511136e25484da851b0944146428b84a20a2a26ec4a909b921be443886e906b221c41a4829910e20a2452c8cb1191228646588ae90f7232c45348279196209a3fec87b0ff91fa645f87e8913322fc44c481d917e2072402c8bf1009227e47988a490ef23cc44f480f91e6203a431c8ff10c5204648488108fcf24243f341599212056243ac90911411c3e485870e8c1b242c3064869921621a2400c90710011f7648287dc8e1f236c387467b91a219ea306c8bb0c19204645e860c88bf21dc22f47e790ea117a0acc81102b1002e3f3800a8fcb1f9400547dd8fba002a3f4c7e9001547c603191f0a3a308148e851b180f646c28d4c2072351477603491dc87ff12c41ff515784aa455a131c6a704c5456625a9158a2d301a48b45123859a448a88bc4af222d443e257910ea1df01ec877433b80ea0cea873c21b21cd059e10f81668617095c18542a984aa0aa2153c255054d08c610d8230846f086c11b428184a60a0213fc25304fd09ee129827a84fb094c13e42a584aa0a92264c4af0991133e25784ce89d312c4274439384b20e4a2d1c4b50b4509e61298278848f0874123424d843a0932122c21d0489132e25784ca91d31b94474510d80f2443286ec07d21b943d625790f4a16718e4859525988ce118c1fc525780521a2c1545255836a00a2929c0c10231453615e914ca3ef142c25885c907fd427635c91f690f3123c84e48339066117c4658878a4a30e540c9485390f6214a8fac2d323e9493e1ee846ca29f1b843d3514d84a20cc43b0914e91f34534379481f91f2207a8e4d1c90de5493630e85e2a49719342ee524987d6112a923c25507d61b9c15342358c7608d28f1c25523c549162d49243918622a648488a8a483449431181630b4548fe0af8622a47b171c3d344c1894e1302147c251051d475e12891f10672475a1fac143011d0ab603c825507ea0ab291dc6c909b1435e12a90d6a47304d401451c784a2471a86bc3e921ad48de36591d8a46b1a8436287610de548ce0a4808ea4631dfc35e91e8a3c71b9c8f1522f863e11b23efc7fd0fbe1bca912c7df0ff947d63b186f2a35f080491248f5a2b6022a2eac5d523e923be03d91ae8ae715cc31148e9896201ec2eb84e8901b0cbc36b8251095248bc47488ef11ea21ec44a884f101a137414881af023948be386875f0e91237e48388de900f2414403522d91ea23a2915c3150d4a14e48ff522990960df21bfc25106fd489e1019225808602e2911c74910a621ec47751db8d66476a266c4af009a1332439c90b10e6117a910c1e10be5479636e91e4a3b3094415d91d8a43f1c34390521d81fa063a90dc77f0f4d486690291f0a42f1abc38887670e81135e25484d6a42b0f248ee52138406484602180b4a3ab01a48ea91dca41f095486b51d5a3aa214a906c6b124171db489e5209895e1332903c4d9240b04644058894a2df187430c85d891171c0434c83070e9a0d2a42bc88b120e01a48b7437f851a0dfc425c8571095450e36b80692285480e244849ca3d71b7c171851923d5205e4828816a40318742ec51f7895e01348fb409584a202528ffc70d0e4547f63c387a8849309248c551fb82ae06ca8d7c6dd096214248d751f98d161a3401443df87be11b28e6c4a907a246f48ee91cd113147de2ab84caa3cb1acc8f251f58b9e188a883c4b10db6142488351f38d9e1d228f8c6cf09b147be02e84d8a3db1e0c23643f387de) (ReplayFast.packedGroup 6 0x379470484f324c21bcc2d388d71c461fec35f947d03d2385416c827aa8fb02449b4805d1c0e51ee2b28e18a8f312c470c84ed0b0626daa3bc1a304794cee374807d267509ee1db827aa8eb03741155473852610e417a547184ae09541a2546f8c564e6aa36d0c9009250caa35c1c9039e00a2a34c5f70bbd519e1dd942ea8cb0c141a554638e5e1c9434c54618f261e5434c478f8f361e3c3dd545f8922193c0e88544a8bb19046d8545b8d1219f43cb5459843a194409c852b124600a489286850f2d515e24881bd0489515632781bf048d514e32781bf0a89514624881cd0489513e3998558a89b18aca1f544b8c5650fca24d0d30cb5511e35e93072412511607c8236a887187430c85dca8831fc4120524d8c9a49342bb543f88f2034c115543d8c8630aaa1dc48d0fb5024e3b58092a8730a4c1a4543785320ff2a1ac63d0fa150ce31e8232a8630a4c176542f8d7e0a02a16c63d212d50ae14a82eca85310e414c82ec869b1934273857686930d342318348a84f0a4c1fe5425a24a168a6a1c41d0822350aa11c29324b20d1aa10c1c304214ece20e93b2a83f18dc84b541da192155488c54038c6a500a153c6e7054d506e0bf94198b42059aa0bc48b217d505602180b6a8271f649b65411887a1282a07c075054946d636f91b4a81b1e4437787bea8174fa43df43a788ea097421083a6a81314cc0655407830e08c2a02c48b21794d3635b934d0e81500e3ec87d0a80305740c945c78d12171a9ffc295053e11229fec7850b454fee1f4807921d14fe63c3935ca7ef11441e953f58d7609ea9f9c5430c0619529f8c7d70949219613d885f8d7e1aec3e940f381e64342305c3a310be219443988a10c1616b29f7c72f222a4e729f6c45707454fae0b485aaa7d3219c48153e78e361f4a091c53302454f9614f91948e4f1cc43938698a533122494c53e3825e0d129f0c435093924064528900a77f03c4118817f030a025c0559173277d4f6e07793daa7bf09a41de53dd8dbe1bfa9edc0e50051048e09180caa7b309a417653d7870e0f029eac6b924114f4e43388b0a7a30a641fb53cf8c6a1f3a9e6c63721ce08cc02480e702fe00a2435c86b10754f1631a93c4a7971af426553c98dc60a9a9e3c8b110ce0e9a41ac83511614f163ea93a4a78718dc9bd53bf81e208c41938323030a4efa9e0c323277f1aec13f53bd8882027410853bb84d24edc9dcc7c506494ede13483bea76b03c486453b38f221eea1eac28507a94ec60788230a75f191c2f3866aa75b01d401453ab8bce139c0e185dea753129410293a78c9219aa9d2c7350fa14e061729380a7471cdc9d0c0f5064d4e7e3259090a73b44943cb539b82e208a29ccc46706494e5e2318324a72b122c25153938c6e08ca9c8c1a707ad4e3e1c18872a7074e0c29f538d88ea18b406e938b82f608b29c4c44109494e1e095834aa70b1b7c1535383913e20c29c0c04501714dfe35f827aa6fb1fb43df537b81e2436a9bcc82d10454dde244842f09394dd60cc879907f54dce5fb80dd16e54dc61498344a6df1ad413d536d891210dc250536b8d5a4b52936c2c525a91436286926ca6d3015c0a3808aa6cf07a4969884100014d960ad81f90092064a117c049032a086c1178622a10f01cc84353638dae0a329b0d1650f2d4d7e96a814922a54d760ae8392a6b701d494e5359806205248a99330a6af193c2a2535582920002949d2930fe94d4e3b787028d53169c35453518282452a9a7c6c10a1e13328e6c07523994d363478796a6971fcc84588f2a69341ec0ca513f8d6644fa9a3c04b04f94d161cb825ea6871dbc8d352ff809e4bfa928c6ad24a14d063279084a67f13ac37f533d8f060e4a99dc6c100a64ada99cc07907d20aaa99bc04f0d7e0eec13f5335809a1322999c14722954cc635192d4a65f1b0402984cea65b122485e532b8d9213c401893298d464c5a993c02d22954c96185846ca64700cc048532182be168a98fc68f0cfe1e5a98ec6a30d8a1d8495e92d487eb00b402b83f4a637143c90450d785b2435a98cc5cb09fa458a98bc7df011d4c56360805324114c4e2a3854d261d4c462ad930f8b8a16fc31152a5809a4a92986c31b08d94c2e27d84cca6131acc28884cca60f014484753058066452a981c535221d4c0627f9208a5730b7495c45738ade15ca8e3c6d1238d4bfe17386b525fb0ed413f52fb8da2234297ac39925e94be635886fea5ef1ab425f52f58d560992979c39718e14bc62968718a5df0e1c1fd52ed82b61512975c6d105194ba628d87068a131b742848704a5cf1b7c38252e58dd20aa2971c4eb0e094b8603780b8a5bf07f489652dd902e20fa96dd1c909b14b6603092cea5af16cc2f652d5806e0c4489752d3807a0e5c13251bb8a42011417491baa5a301941e4828ea59f03040a291d6a59b1afc13f52cb870e123c1fd52c98c1e1772963c67d04f94b1635a850d0dba1c12961c1b902cd4b0615e832f18bd4afe35a827ca57b43cc46a86f28bc31acc2f052bba50620fa1bfc061065e1b2c1bf52718db249c295cc6df0d6a4ade15582a904fe21e413e52b5893a4ace2318326a563011c26452af80da07ec05952ad808a09e2955c6510a894aa60c392a78c7608ca952c5510991494601f925104c94a8e36582c305194a8632987daa53f1b5c0348331239d))) (q (ReplayFast.packedGroup 6 0x1b0c36f8e1d05aa51fa4ddc2bb1375270e3af8315138614e46598ceb189e275e1ad858b1559270e18a875f1bea05244e18ea705521ba436f8ebb1d7e13c416a8c4d18ae165454949c386620aec62349098ebe013c0228221043e43fc01582af04de270c18a89d71bea392c0a489091d4e0cc4368805b06fa212c1464909855e088410f90ff05b20b747598ebf03d21b146fe8909244a4d526fec46508d213ac2788ebb1d7a43748b186e921de17241fd49d7862a086c29c86a511b632cc5c48cc111c60cc444784bf098605ec7238de905ba13cc72849c3855e1d7c38680450442087c87f8e171bca1a944dd8e1305ba3874362947e93770cc4368805b24460a324adc46b064e188410f84650c2a088472989bb04a6096c87f94990052156425889c312b60c54a438e211c2e38647099485068e1d7c1988e1d13ca0ba437e8de509de274a4adc4b10c2a18842ac846b0436119470f8ee31d823b3c6fe83471d5e0cc44eb80dd12b537f63678039055e0b6c16e8dfd1db60524277805d011e1d84912925c93873a0423583270c2a1884110821f137643fc2ac82530052096c7298465290e0d1ca4f94889377394c2358327043e1194110949d290626ec71e834b068e09540148e9d291638843af89c328f238743bc8e26a91712bc29c8e729d3b520c10d89571c3e3a7406a80db122e523476d815129160b1c6fe4e3da906087c110821d135e5224a4f8ee31d3a0cc419a80371d5e38f412a813f00520504345948d05523b6c157948aa93f26bc4dd8539293e188410f861b04424afc12a8029294312c42bb549f843e088410e813f0b161614a5080290d0a2704265949ea94312bc4e1949f8ebe3b0aa44c9af043e088410e8e1f1c421d7c19883351c26381c12a813f0052162c4e15483a912520c70f549d9ca611ac1938621043e119430a82210ab212bc0148255068e485495f89af2912527c70f548986220c5474e52bfa57e0cd41978eb0a57f188430d86150c3e38c419890f8a42b088410e857f027d394e23583270c42087c232861504425224729856b068a4afca4e825321fe52640148559096252847098e071c2e3864030921509da13bc70e82e91bc9528618a94a1135d5276232846b064e52242b583451ca6188410f86150442527c18a949d135e00a42578559294326ec29c8ea7065e38d2a4fce131c0e38441978313135d5276232846b064e52242b583451ca60c544d7949d293e15fc2be891506c62702a4fc21b062a255434289bb0a72035448a85850b16132c4e087631d7d527618a89af0d1a1a143b789c106c62454a4dc5850dfd4afea44821f04420abc95f8315135e0d74a4c9491293600a43b789c0a9371dbc4e15499843e0884a4c52bf855e384c15882bd1c224afc70e549984fa094c3418028a92f120424c49bb843e08844dd89bd00515256a4a82b1058e37c2a4ace91057637baa48d49105920af474854919d360ac47564e5388d60c9ca44821f04423abc729802904a63a7415894911d82158c76786d71c3e094c74e8311131a086c4aa80370d0a52544dd84cb01aa13ac48a914b015e37f2a4ace1f04a63a74188857f0ad624540a28e3ca9233abc1298e9d0562387c9b5883f211652442b18ecea9231b5c03494909ca711ac19394891d5e387c25784b11d823b3c01c86d700d2394c74e83110d5a0ac4897883f2116524693f856b1c79394e75784b11d9e1b5c2578ec100721a0c13e8281055e394c76d82e91bfa0524277914a9ca70abc75784b11d9e01a436b84af1d8213b4729949111321362a48c0690dae088410e885124be0a3471e832d1dcb054409f4e53895e3b042588ecf09da1bac1578eaf00d200e46fe82f502920ed41db808f1ca63b943fa90d90d515226310821f0c2a088412a8029095e12c434185592912387c7608ecf0072524474e827d055e0b6c16e8dfd1db6052427994938d92452aa48c4af1d8200e434186e304360c444de895701aa523476d876f29160abc16387030a3e37f2a45c4af1d821ab4188803909623b3c4c782e31bfa13bca45548d922e12c476784af1d8213b416488af136e263c42380af0ff637f402e808ea913185431084af0ab212c4a4383130d4e26f4a448e171c3200fca468e1d0ec61b24276948f85924af695e88aea91b185431084af0ab20c4c4de94890dc61dbc3e992f90a36386aa44c6a70d0612c425786e30c2a00dc29c8ebb29123afc3b78ec90fa6482c97c82af05c613ac6fa948b80ba4d7aa44c313095e1d8c4e187711d91521e34184b1095e086ca438315137a255c29c80d51d2a3aec48b827d05b60b746fa8ebf09e21d8c4db85951385521e10f821b1c2e386470886a504fa0abc16c82db05ba38546f28e1d006613cc02e87630d921bcc46b87fb012207840f4818f1c1151e623583271c3e087c1108e21290a0954a3c8029055e0b24341827d1c2152167108e1f0d3a11ac193821f08ca08847098347066226bc1898e1104a643fc0148e170962386403484ed121526be10f8221135e26b401454798d8a1a743ad821f0442095401484af0962385c70c84ed0de6234c899948128f2520e1898e10a903095410f822129020abc16a8de5008a00a4341827ca903088410f90ff1c2e1b1412a947f005212c43418e1904fa13b416d91ef1bc951fe110821f21fe385c0158045009e) (q (ReplayFast.packedGroup 6 0x1f4a3a4c33308d60c9c310821f0c2a088487f86b50ab21d2442e827b0fa5217618a8ea51d660aec70f4749862a0b4444543eb862a0ccc4ad846b064e188410f861504420fac168874910ba43fc35a85591117313c90585391d91217636c82a9065a0b442018149062a11a471e8ea30fee483442d83bf06f21074624474987d60ccc36c8149062a256c01582dd0ad638bc060876f0e921fd440080e10a72469c74a474980ae0b44015808f13764da21f5c3eb05ba0b8474943eb86661b640a4895b00260054235832708ca473415487490d6a0fac347888a8efb14e444647498ede4ba474c43eba39a1b6400a821f044243fc35a915f07d638cc759853925c622321f5c4690c3e478c4e1433392b6004c00a846b064e188430d84650c2a11a430f907506660d1c42e82af07d60b1c16a82d1111e1d2474f8edd0efa3ae2447c4690c3e384470e8e150efb1ad436f91e31bf51d2630a862112b6186c30f907508d61194199834710ba0abc1f582c705aa0b443a48559069600ac0098015064e05243be888f0a723912447c315025e2ab23bec77d1d7e1a9446d853909de238c44784be8efb1b3c25483150e1a1b7c4538e931d661ad435288db0a721a6446e89b90efa233a453c6df08d2187c88691e3114e1ad46fdc699138709ec3c548a78c36134430f85e31d2a396c75085390b6a339a3a4c013002a11a430f80531d36270c74943eb90ba0abc235846506660d1c30a861b0c42187c83a895b0026005423483eb0e9212dc45382c9058a37ec6f989c38dbe1acc8f186990f1614448db474987d637941998e830ebe1c341968df511b6237447391f31ca50fae235846506660d2c097895b008e217474183eb114e0b241628ebf1d6646a475e43eb88d61194199895b008a520c30a8621008e1564021875f0e1a21741a3832d00560c9c30d861f07d6384446d88dd11ce1d24367883d24c90fae3af82af08d20b2416283eb0a723874704851f0dbe46dc261ce230786169c1ce8cc287d71a94386821b17121c8c46e88e311ca239c44787eb0e92130c13386c30d9a05ec1558e4907d6395a42ec33312b600ac42e89c3114e0c4c353912f107e239c7678dff008e3b0a767c32d08d61194386875f0e921b3c7298047107a3aea729c46b08ca20f46fb49c388d60c9c19684650696188430a84b70ab2270c729870d0ebe3b046f288db11ba20f447391f31bed3b060228e669ca737fc0228e9e93871a94015821b062644bc41f8843108e239c470888f1ca638846ff853900862e2462789c30985394e386875f0e92236c367947a97ef43cc42c48a7914e014c0238dee914f37d40228e9490bb11ac2328333068e0d2c196895b00562174a418bf70d4e44bc41f884311ce216c729837d0eb61d8c3af8edd1c421b7c2b28ed100ba4d7c2778ed9114e3b0a729c46b08ca0cb40a48e21107a1c343af87490d9e386242ec46b08ca0ccc1a3834b065a256c1938621043e185411090ff0ab221740a48e211db620f4386875f1c321b3c02e874909b223b644c88ec90bb013c110821f21fe0cb4015821d1ca63b043af8ecf1db60c541be885910ba237c3fd88db0116392c0f081e303d2397c7598ee387d246b276dce1709de51ea767c75f0442087c87f808f0fea1fcc3fb90d92266216c1be83151c2e382435286a91c36388ca408e1d05ba1b7c28d91b69d83388476183150a72313c137829305b23304665840b1d71394e110821f21fe0174a3d8e530aca3b42729c75f062a0df442c88df11b639162b28eba97ef00ac310861b0c2a187ca418e111d3e05243af837d10b2217446f87fb11b63a540288e4512122fdc0454909843e08740f081e903c63a4c72d83e903a90cce48483331ccd38f60a4802b0c42186c30a861f1c7a023c02e805924ca396c4778e989c7b052401586210c36185430f89bb26d2022c7178bf780ba159493249bb83d2079c7228e991cb601444778e9509de3a5a29dd225011d0cce4dd890906660abca4a82c705920aa436f8dfa866726ec6f58e5312123a0c38694830ebe1a9c131884311c21c8c29d885b196605241be83330292520c2358327044208745fb8e3d1c592fde558821d17ee162467b8eaf8c865102729c9bb08d60c9c4ad89091d061d7ca4186150c36188430f9075005638446f286a7058e44bc41f908b1ca63abc709805b238d3abe386875f1c221a9c01582c7225e43cc46a883f102e093c009801508d23abc70e86df05c238547608e17094e3b3c467877d0d321ac437c8e23077e0e646634ecf8d9a1b3c7128e19220e386a760ce151c2211a40288e09077a0e5c6644eaf8d8a1bcc27584f309e2385c70c8e1b00a24c648b190dd1c12382c2d983c700b23a760f191fa9ca711ac1938221043a311c62b83351c0e38f62c5813e937726ec70649d78442087477249bb8c2a18844ad80470ab211ac19389091d061d7ca418221043a26ec4eb82631086238442d88db19663b9471a4cb3866a05141be49d7808e088410e8e950a7232cc6278335014604fc71749bb808e1d7c4dd8e950a72275a4ddc2af008e0b241588e3d0a723afc4dd8ea69c7b1d7c4ebccb313ae33aa70fc539189d270e0528e5502e62c6a484c9091d0526ee36f82a8921318543108221043e43fc2ac895b008a11ac193870d0ebe24244e18e171bca1a944dd8e130552) (ReplayFast.packedGroup 6 0x13b46fa87af8d722ab229dc33308d6087c232822121fe14ec6f28dff1bea1d842768df70aca379c1a58145066a1ebc15782bd25ca37c23d7c221043e094c258802904361ebc6348ac1173609ac65d80dd0afe34aa3d7c221043e094c25880290436162c2be8a9514e62aec13580dd154914ee110821f21fe094c235846505aa13cc2788e171d863aec0a487610d8a12c40148565069638d429d80c100ae0cd42c591d7152a3a9c16c8dfc8a77013c7258149005a3b0c235821b08ca0d2c71a80c100ae0cd44f18c691736277c1378d0302da05c43f087f501150cce6f582d5177e0ccc0168149121a14eca4987ae8a7724346f58bbf0666088410f90ff04a614ec2588029009e052416a846b08ca159441e8cdf0fe61fec845881711ae38ac2818e551c7e015c4798eb10dd2458c87785b31ca539563b092351a420cd471a4e539c7e395473288f302ae078c75881b3078e43b2715ced9246a3af26ddc05700b238e48778e2a99bf00b49aa83f5011e078471c8059138638aa3d7c149005a088410f90ff05aa08747688ebb246a235c3fd9355011e078402d805919be3aa47308e4d03aa07a43d7490d9bd62efc1998149005a088410f90ff000a1aec129853b05aa086c3888dbb1c3e129c350856b0ac638dc060805707ea1fd43f990d91002422c40384c1097e23cc08c85351d520cb43a086e305520c34135826901be00a40ca8e4d02de05ec48687e09b7737ac5df833302923a92199c221043e43fc70d8e171b760ccc7104dbb8442087c87f8e1700661a8416a87610d8a48d472b88d31c3244cc8f7433380660cca5dfcdeb177e1d846dd8e111c4200c4199c5631c32394c1994eb99c2e37ee35c8dfa9ca715ac7244dbb977e1d846f582d5005a052476d85631d052efe29d8deb05aa001483a802d029244347678bbf1d723a625dfc46b0646086c2b185031ca62efc67080dd0afe36ea886c6c900ba3a840478e990ff6235c379925d0d363a54883c50f155941d616a8e1b1c221a8c0188e571c321b2402e92da9caf0b542b18e211ca61b140a086f3244a395a772c9c31cbd3b6ea498ecf85aa1bac310861b0c2a187c9329359263a016c02b80591da23aa471b8e61239a4a741f482f69d8f3aec7508e949d730b549ac931d00ae3b642ba8e389caf51f404781e100b2270c705453b9bd6395c29d8ea38292383229dc0050ed61d6c16a86210c36185430f853b1d463a94932931d1da13a9601683329d47384470c8ea180ba4caa29dc0050ed60b5410f822121fe3a8470b8e211c3200cc91a805d0a753a86110821f21fe1d6c16a8ea31d863b443648ea09d4700b4110821f21fe1d6c16a86c51d42452c75d4ea1805a497446b87fb011e017473b4e579bd60b5473d80050ed6162c729c5650a0611ac23284690696392454d8ab9257e1ba4876916321de17241fd82d9086a0c8c56e8353155539260a381491c0d391e034890a9c8b03040a292049c7b018c9034e3385924cc270fc5631d7537ee2a7809299d7017426d4cdf843e086c027818e989f1c448af4b1b843e086c0c74aad8a9e131a4e1c21f043a172c0eb49bb84e60c8a4dcc21f04421a548c9495b8d72143c471c54f0995233e2759208914f087c11091f8911f1dd4974488d8eea1c1a445c6af0eea146c37f485d843e1194234821d03ae077c0ff83f890b31acc28a92e68fbf2104045433385aa524a002c0051d0105ae02c81e3011500160028e7a812b03040a280e0800b11ac193895b066600146f58095008e39cc30a8621008e156402183150a7205ac29c86150c42156428e856319be39342768e510db21dbc97c885c82d714742b18cdf02d6130e73b84ed1cfd05ae022804309861b640b591b68987086c5c4846907862234660416b84362e24021804508d202941758b1b077a05c466040958056379402380450086385ca418e11012a38740b586d90a3e1dbc97c416b9c12384470b8469098502563528763059222bc87988d50ac6386427686c90de50016706833312b600ac23583270292001404a816b07d615ac71d43eb80ba1d8c34e82d509e21b2498b416b80ba12a40a48315005603041f587df1d7e014c0288e9b1ca2093c1638263107e210c42387dd10061fec06f816b01151f7e0a484ef0ef90fae3b1869d05aa13c436487df07e90256015856302920c54766876305aa02543fa884d10b20df419683eb00a239342b58e3724be4da475481e303d21b8c8768e610f5f0fa475a43eb8c4218542ac8ebb0a7213cc5568ceb0b2a337a04ac69d0c42087c30d86150c3e088486c90f304c6499487f8ebb0a7213cc25f4005812a0ccc4ad885d058e1a9c96a884310061b640a4831500561ac41f580e1000a4d7c275876f0dfd0fae01583eb0a224c0a3a4c6d926850fae29c86b10d4e1b643b786ff058e13ac282935f00ba3aea04ac33302920c544ad802b08d60c9c310821f0c2a08841f58749055e222c87f804f0d6a09bc173855910ba223c29c8eb31d4e392c0f4805b01161fcc84580950f5e3b1a447c2af0db2185466087d10eda4be4275888f1c8e392c724805b0d4a108c949808a911f086c5c4888d82f63392445c02b0c2a3a4402d87d3055e0524358888b0db21dbc8d386ff1d2a13ac35284bf22a2023a445c6d90a724d0c74a474987d60ccc3a4885d0d62482c751485d8c2a)))) (q (q (ReplayFast.packedGroup 6 0x28e002827b11c624444ac8045055e1abc051876b133226be73f8e0d1cce4c747414999800a028c3b5827b12b20114357846b0646238c48882af08ca3b642b2883d1c1a399c7418e2d0622051419a8e648147001435b827b12b2238c48880a30c2a16643e786691cf5256610f822112b21a0c342802892b3001413d88e3122211ac10f822112b200a434889990eea0ba46fd49998442087c4ac80290d2200144cc87410eee3a324ccce0d0442087c4ac80290962001413d88e312220abc310846b0c361194186832305b60b944d789991d763a9c36480691d4a238c753856b259e38d24d7c4b11d5a3b3436b8069135e15ac9678e3a935f12c4310846b0c3611947524999896211ac2328999068e275c95f89d309da3aa471b8ed124be1d844258cb2933312c423584650ed615ac1a2899909da3aa471b86cb25b1266e03091d69333119451489d306c212745084959800a09ec235821b08ca094c12a869306461d040498777068e275c95f89af12b2275406e8e2691c71ae4023851311c5244675b827b08d611944cc825304aa0c8ca48898d12220c444cd89d70ad60d1a4cdc2551c261194a388e07065e264a488c21b12a2094c70880dd01a6266c2bf891093333b6c235827b133201141918ec91d6e3b047068e73062238cc421885b1cf6147462684c30ac615947418e2d0ec232ca76dc27b1332011476482c91ccd26667648221043e00a44cc868304f63b3c15e82c905a602e44538e671cd639bc13f8433055526662588eb704f63b3c4cc8ed9898639ca767c51d1cf53b2673f8eb784f60014310846b0c36119435787750a3e1c0c36c86df0dba3a961a389d70aed3a8e86784be9d330114a4c4e179c3a0c4474d4e039c06385a749ce67058a39ba732ce41135d395e310861b0c2a187c70c831124c9395671d832f1d593926748832f1c5d390655280a3188d380e1888e949bff11ac2328221043a04fc2ba83469bf70c8c3a047df8fbe4d126fbc2bb23c137c621f82ec9bdf1abc3b3912a9bcf1b7c3804de5811e456c8e348f580b623d48e34cb582aa2a5255dc21f0436013c1da820503190cce1688eb684f70ccc73f8abb000a11ac10f846504421abc3ba827b0646094c65a8de51bfe380c6fd8df70e0209ac16e80291be20d1c198933f1c8a274c6f78de69c07229c1358e54996b32d455d86210c36380c36e85769c0732d42358abb04f60c8c00287750d5e37ec5584e019c263ac47548e451c6137ee129821f044212c4282802904d61c0a65ac46b04f60c8c00287750d5e32d4275870704d637d645386fe9be700b40198e16996b1594110821f08d609ec19190ff000a1dd43578abb1ce639dc706803300ba052465a889b0ffa023c15d82d11cd639bc36f8df2996b3a0c2b28e770d9e47ba13dcabb000a09ec2bc87750d5e11ac2328cb527ba0d1a6f4ce7309de39da695c465093932d655d800504f615e43ba86af242a2ac436e86fe9563188430d85768a7714ec4f28aa906ae2b924f2c35306c22ac229dcaa50a762b0213dc0050eea1abc55d862108d6186c23287410d0e09ec38086ff05c214141a38def0aed14ee1b68ab684f734ac00289e504f614ec1578dfb1be914ee00287751a56088410f86af0e821a44349802900561a1c4f2827b157611ac2328cb50a76013c1a38de90dfd34866588d2106da344a6f4c4eb0a3614146f78e491c061fd43f990d9226638046f48ebc9c033b4c77391f11c8137a63548e4e996b00143ba8d2b0442087c35787410d221a4c014802b13ca09ec65a84eb0a363a64751851b0a0a380470187f521e64bd4762936b1c4534ae110821f000a1dd435787410d221a4c014802b0d0e279413d8abb08d611943e28cb509d6146c2828de91bde0d1c29d8df31bea395c7518d2b1c05395e7088e9f1d2e0524367914a9c07023c02e8eca9a57389c3fa90f31a563b22700cdf51c2a3ad47598e9300ba1ab49af4df5858e0b447494df385c21c026f7c221043a161409f4de9996a141430d8abb0c4215da65ac0050eea1abc3a086870dfd27963ba86af0a9e1d0434391a684f72aec6f2827b0009169e89380e0873742348e3427b9bea37fc3ba86af08d611946f7853b1be20d1c198839b05ce09ec97f8e011bd2169c65a8d3306d2318a1cdc6af0eea14ec6f883311be638143e28e0107361b6c3d98e02873737cc1298df51c0237ec4f2804f04de37a42d3839b19fd27963ba86af043e088401489af0d2227941b787411236163c37f4dfb88d24dbca4c804f078114ee36f853a9bdf37fc6f78dfa9cab4ba46fc4dfb911637e26f7cdef0d861b7c36e8df1292a37dc198806926d6337e846828c957700143b58abb1bf6337a70fcecb09de3af26fec031005a38426fdc6af01261b642bc86fe9a570b1c9b54cdf866639fa5dfc04f28cd2aee1998abb1cfd2ab6235846515592aee36c80050e221dac23583230d76119438082dd155b15ac4efc3450eb114ee16e870086670014235821f04420ccc29d890d21fe0c8c6fd490d8ac6243427984f11c3d24366fb84ed1be914ee19984eb000a14ec48684f309e2277c3d78e1693bf277c55687af1d852ab62b282d50f5e1d8474a8e3506224cc45fb8cb293c729cc2c58b9a93bf1ebc75d490d8a760ccc27580051bca37fc6f7876106220b24998884310b632cc6f385651bee) (q (ReplayFast.packedGroup 6 0x19be0469492822b09540468e81043e086c110802b000600cc01888910ec20fd4902866f00ea00a42578ec7064204521fac6210436186c30a861f044249941fa8eba9123086c1108ec307ea3a7a337c21b044238d471783f58aae0c8408341a983523a0c365805b011a0cc43b0866f238d06a604d808d1d02086c1108ea91d621d847508e910642012c08ac555020d026e0468e81000a028c00680550136045403a83f513a606a4709802d011e1fec46b8abb12b63aaa0d4c08d000a045403a83f51d02026c4e9889100e6015405186cb119237cc016802f1c32382c0d48e211c12391c85d869f1c2a48c471148c9800a0154051808d011e1fcc84592a30662023436580a322963b42448c00500aa028c70e8ead1dba00b46f243f58ad60452199c02d1bed06a670e8e0b1c26389427888c8822b026c002805501460234740811503523b3471b8e1901820ccc1fa87f32116201c92f8ea902320cb419a8ed11d021aec002801d0e22457c3b585c6866713ac279827b1d7506a60028055014602340d484f10d924c9c36484f1011a381c448833291971a8425f41a9800a015400680a3011a3a0470e8e3b005a23cc04787f3211606a473180791d5a1b5c46841a99d0238ec70e8005001a23cc7228edd0146026c040819900fe1b8c0d4832d0ed6465a45fc7110ed21d620d4ce81001a23cc02a808d005a023c3f9880724a5045604d800500aa028c0468e8108d6119410e91611bfa274c04787f50fe643cc89988bf095206a41968345053e0d2c03c8295022a3a6c70e8e3b1cc6093c9af831101821f843368bd70356136a08ac4a90146001402a808d1bfa023c3f988072266458436484db119638bc7088e5b018204540d581af132a1f72465c0a3000a015404686c91d024d649828eb8917f3b3472b88af1d2d06a60d480a3011a37f4740809b13a6524c002808105e20a7403c80a300aa02346fe8e810136274c04787f322661fd4879801b1d36387471d8e6326d64d7c72288bf1d7e1aac76e8ee111963b7a479c4f109de3b5c4ad8ebe8353026c0d48ab08cef38bc8f88e9e83530204740876b0146023465a9161014602040aa8a9306ae2a8204dc081000a01f404d82f108ca01dc235834500aa00340468e810ac613ec0d48ead1d22384c33b8ea689f713ec9ea41a9800a01540d48edd1d3e3884761867789e64d620d4cdfd22c2001402a80a3238e21443fd808f0cee0ce46238e0309e6385a04dc00500ee01f403d805501460204740809b05ea158c4cc808d035223cc71f8e3b1c624a0471a48f386661fcc3fd908b11ae2aec47992fb1db92aee7568eb1246a3a9a4ccc4fb04f506a60468e8109d609ec6f98677035213cc4dc8ea71cbe2aec4798e4b10a21fec0b541a98cee37cc70e8e631d5a395406081a88cef38ec2798e34835306a476b87f3157605ac728433387ea383213dc54f21e9026e002807700fa023404d8563257d026e232800500ee11ac03e83450146020465a408d9d020abc04d8ea313323a646fd800500fa0abc04d8ea31d3237ec002899900ea3a8c310861b0aee1c4404d82af08d2187c4cc86e304f64ce416a82c71d9a38ec7318e9b095201740a386bb1bf6001470e801d001a00b4060915f04fe09f41da83b7061a39443c581e302ae491c19681191012202c40087e1112a1fdc04a86771452023429a8ebf09d643d213dc2d50665026e157888f04f61b7c04d8deb05763aaa13dc2af0d5e09ea6fdc04b1bf52c6e0288b1a9d47026c6f54e999cce0b3c73f4e938d72131a732c1c5041939060fa80b29bf71aec190827c81373904735806f01360abc0028dfb1d25390604d82b91cdd026e04d82071cf5389e2aa91749bf70c8474c409b8136223600680410009026e6fd8153000a026c03782af111a26ba6fdc2af017602cc28e851f00de3aac15e8ed69a430b9c284428985760cbc0f383c926d2456c1444c4d809a15448ba4bf788d6086c1108101020a012c1924a2989de1362508c21b044203fc2bf810693e3054c02080b693af087c110825500fa00a2128c6ad007e454c89741a984a2201c845828d0512045433a81a90fb92756841849893a700140068e7f09e613c475d895b1d9526e62798ebc936f01f497249af9cfe0af4735499985760b54756493b9c6624865fb837c92230cc491491c689870f44656427b8eea1c02051c0051c1a05140a48e2d00d637aa002c27b1d9e001413d88e3122211ac23280a309860c8c136826b04d21cb412982e905ca229c4dc86990962266424e8ed9043e088449089f1142239bc055841b12752666002827b11c6244423584c3064609ac453826d04a626e4051872d0d3212c417282e90e6e119424e8ed914520ddc50844c38146001413d88e31222087c23282210986094c35d804505b60ba414080290962266483e8ed914220dac4db49998962238c10f822113323b64490499988d611940a885911c5a0d1483e8ed91cd60cbc69044c3800a09ec4718e7304f600144718911055e028c70689990a6a11ac23280391cce0c449b588431006025426149998a6a399c739803f0d5a3a8c9b544c39c5a275c2b58565068e0b8c2614959893a14ea051c00508d609ec4ac80450646028c04988e312220abc2328e0d1d0626641a583470aca0b8c76c89ae93330114733831113ae38b40a283351c81) (ReplayFast.packedGroup 6 0x452336c07b11d219b2337c6b9220d19b62e5885c89f723e414643f588820bb2000c0011cf50c5e356866e800313ec0008071111a00143368e8082db02d405b820705dd00060008deb111a19dc1fa816d1d0211ac23288e30cda0c5c002806f00d60d14363806b1c591b1e0378ed91cd64b041978099157119de0b68e7e8c3701a430d466f807e1b1a290c06912090fd628e84fa82db00040b685211bd505b674086af02da4f747408def02da02342358465068e0fd427d806b257e19bc33b889101321c1a448c0a308d62a9454a82e9064519de0518465061a1c1c04c82eb12b119be74083f5001a13ec336c1531c4d13ee0008dea89b300fc356912e87eb3a0427d8e8102da1abc6fa416d8eea3a0204dc7370201000674084d9013605b4000866f1bd10c5e0a08e270145026e74080010d5e1dd418b86dd01350c5e73b80010cda00b401783171be638248ed8e1a862f3a0400084d90cda00c401986af07ea0c5c74a43f59d02136433680330436088419083f5020d19b626c86771d02389c02e808d0282023c3fa90f31d02452c3368a11061a0c848978e66902f00748b546779d02000400288d10cee1c443b386d9102e01d455648178db21c443b3846b08ca277c94482dd22c215e490b467780ba0234051808f0fe644cc8458e8100021abc40b88910dbe452c33686cf1c424d7c33b82dd0e021dcc77448d19d0200046f7805d011a028c04787f321161abc3ba881727ba22462688e01257e4d8a40bc05d0146023c3f9908b000a01d474191c71cd51b1e25f90cf225d19be28893d48c431b3c99944d99cf63a0400084d90dbe222a26cc62102da3a04000808d0cde0034002804d1d4e3aa4277802b1d62136436793331c6118860b6800d000a0134000808d1d020a0c02d86211c3e19bc26c92bf0d8e1fcc84591c7051a1b5c76846c78056023c0a38e388cdf1dd438886d915591886141816d1d0213ec000461b8dae473a27dc00d0c42186c44586d90aee13662358465068e0014110821d029e04fa0b6c0010dba05b474044b78d5a4b4a128c25114c605cc53a425182f605dc52e41a98dba05b635787750137141437f400181020234740846b0436119404d800109d6427473f84f109e626e42aa8ebb035200340158049009624347258e951d8615941a586a30ec238d402b8147066a278c128808b11ea1fd43f98ea721e6205c374916321ba099487785b3078e05b40d98e5e84a307840f18ee4835312c40468e81043608844eb8e27020e3a9c0a7830d06421b2c71a8e9511a200c484688ae822b094c02580288003000473f40558d72013418b4001813602047408115096200040158033006200bc4eb84b70351000608a85630136045400084b1011a01544eb804d0092012c761876109b2051c2b28e3480ab026c08a800100aa023474084b71d4e19bc02d8e35028e094404744b78d724c2a128d2bf112101567408555011a003402a807d00ee45d40a084fb011e3a9c9a58e348003045404d808d1d02086c11084b700021b1c006805500ee15542b18e27020e05041868321011e094472488908d8f04542b180010d4212dc08a809b011a19bc95f86c700ae2244464c147011d22463f987fb2116235c9518aba8d8f38c4363805b121519be0a78dfe80030454258809b13ae012400081470cde1594714466f8ac612c44eb804b0dd201f4350808d028e1b1c44886c50ec2235446b926121e61fec33780910aca36ea000c08d022a12c44eb809b0092012c350800111921fcc84588170ac612c44eb804b00920204235846511e60d2c4db90dd05ee0fa43748dbb00fa12dc91a8e2b1ca6140c2d9916291e7042c44848c98962275c024804b0d420004374808f00ae36ec2ba8891a46a1b1e310861b0c2a187c2b290f88003003446a88d721b243cc3fd84c1011e000402c81e10cde390c4e18e4e8cdf0d0c48444d9843a3a5472586a31d861b1437988d511ae43cc3fd9123000205ac75981e11dc6397a1a1c17704c906a674a8e4b0d7637ec1908281076a0bd208ac09b1d0204540d4802b006600c41a183f58aae39ca1a1c21b0442041c19092851d2906a674081a9068605047134343835219bc0468e81043608842aa8e27029e041c71b830d0642015c74b808f108222ba18bc557099d06a67408711062e15540d4431780960034046830d01de0c5c87988af1ccd0c5e18b8893247639da18bc221043a017402d80571d5238dc1a1813e8353012c024804d011a086c10e8105028206a43fa808f0002017402d805903c23aec7268e971d52398435093671dc63ad20d4c08d1d0243cc0d48e4b1d8e3a543ad86a304ca1d041ce86b71d8906a687990d9011a3a0435084c10cde393474b86a904ca3b4c1ca81770d6e00043cb87410ff61dfc3ad88d71daa1b1c92e4115813604540a0808d1d02086c0d4805d0d920c5c2aa8e27020a00ac025830d1d3e22bc89a84d8862f1b240468e8104361d8418b855522ea0414015804d00960c3474a86a325790c5e364805d011a0c5c91a41a9811a3a0410d8ed10aaa389c62681050056012c75d830d1d2e48d487b88ae822b026c046821f043608740d48255022a19bc76886c50ec20fd491a88d70ff6023c000805500b2078473081d507d23ad40f491d31c990fd60468e81043e088475d84af009a00a41fa80552651))) (q (ReplayFast.packedGroup 6 0x3f3c3b386fd00d6481498ec04101694a1624e8d19262e09a417782ed14360504052809d263230a4761810f1ea23d4c1b18331079236cc7ae8f4d0ece48a494253199432286c8fc5317893a497e1ad8c849e1f497c787530b8dce01d41545305810a104c77c530380d64bec059530180d602dc97dc00f027d4bde8d6806d01650ace15982cb057e3e9a159cef705663bd2978d2f105820afc78052f19f760b5c77b475d9fde3fc43ae8feca5cf1a0438043af875e11b291cc06d247202ca972c1bd25ca28428fcc6510a8a47e484252e587f61b9c1548075048948e61399238a5c709cc0c583bca5b701b40ed52d380820c8a967c27513854b06246849c9d9f01bc155474d8e621d343a88ecea57f005c08052bd80de461294dc06f25354a8e0e693d0a53b0bfc8724e558926426a398c7311ca9439624990e4a52703dc1915285a2e60c92940d0ad24ff119c1de527b810e07ca93ad24727924374152940f24cb01e49265261854e437415280790bbd497e78582b71e49495624782ff04d210c41498325218a1d9c177525388fa103c24c5251828248c464680bb010e3be291cc043077948c69188425081e31ea918cb39081a2c52914c38902b60ef2912c4670785488e17f87350fa648761db8324a1cb1d4c872521987ce421290ac7db1fa9483639a89e2a417483c1a452078c9a386a3a7c74f07794816134832aa3f710cc73251f9836a0f9a8f9c52b0ab215e498a51ef860e3b5272fd42d1cbd478e3e3892328c1478613783bc9cbf397c8e9c3771bc5469e3178eb69cbf469c8e98e5f23af0dac67c4e5f90f2000438d8e5ea3a7473c69e835319f1469e6ca847d17a611cc208849910fe20b48d391cf8e6a397a88cc733223146de2398958a34f33e46ff8dd88e8b1d1446e4cdf80ca337a8c9c06b00e6082a8b5c1c309c6177a6fac46108ce37d28b1c6110c3a156241cc8390475458612c8ed0a2b70a848625153837e242289ac461077944ae181846ca24f06ec92a511d80d602da1f3c13907cd44362438240a20f04ec91c5101843e0e2484d4ee3826e3b8a87fc27303120f1287cc2ef00de0bda74bc10f090e3a5a877c27322ed433e84f8fd4a177060c0c580289da73954769509f8852104459c5075837a242274dc6fd1d3541a62138429162940e623f848118093d9e38883249de30d7c1bb8d3a9ddf069c0f64ee980924872773c46708d60472772c467077d3b8e09880289dc31a143418467060a0f041df804f030200a276fc4b329411e2e1c5878a9dbb0efc1e0804f04f93b6e0f68827904e220a76ac5310e313b4e17f90c5069642dc1928255018601d45fb826904e64adc84d868b1da30e240144ecfa13642e41c586989d8f060c014452f86e20dac62a452d868e3b1c1a5430b8a5a14bc185411da17204742364ecd890211f460d4ecb86be0dac65c4ec188fe3b02764c07523c53b1e03a82aa9d8b436c1198049230d3b0e064918b21593b0623e8d0c9d7f030c8564ebb871611b275cc1af04753ade5e589591b913ad63a783c29d6711b485c83030d313ac64ea91208e8b239c3a24ead86e20d7c63347858f0a1a62755c06f05493aa617f8001213e0c8a753c27306553a961928ea3875211b272dc35f06ee3a8472d8d3a9d430dc41bb8ca69d3f10a47ea4e9b852602c417a4e9986064bc274bc64504813a5624082409d2303f41934e83892211b2740c26913c60ef273bc429093139ae0d78645047d398e13489e30785398613882f69cbf0dc41af836b195234f467c8e5b84d2394a3a7c46706511d2e3a5874f0d31395e13482f69cab09d4729c2ff064939463a687510d31393e1b88ca89c9b0b1c9af4e4b9be64efa47ac2bb11e90a2602d82889c93189c2d64e4385924d6271fc06324310dfe15e837e9c031af47004e3b8c8242824f2c35f13c928a602e8a289c730274a144e378c8a51da0b5c02f02d51df60a2877c9c6b18e4a274e3188ee4e6a717c03b268938b6164931c8f870b3c750470f80c249fa10cc7c30e1d056610c81589c2b11e470a48f380e223ca715c03f25ed22fe37088be9c5301a49b146a9807a1aa2713c1f727f5389603d93189c470af492f4e21891a47d23a3c75f0d9e0cd43a34dfda0d21ec43da9038910f086c44349098ca237f2482c6bb12110ece1d9890491231af444849d78962275a70fc63d0f9d387628c927a9c3701f48b1472984361f4c39c87290c46167c34c4e19891a514a70bc2972189385631894749c2718c424c90af28e938463158e0b88ee1964869946e9c1343d484e83229c0f436ca3681029c070a4c8ca4e01898e18eca234dff8c5e50fa4acc63112b137f6249813d04991b9637285cf09d137d61c489d29be703c4a034def852e1d448624de9834241da6f2c6410c5619626ddc1d124e932d688e823e989b19140d1823e95771f5c2514ab18ca22ab6096908494bb123c9b84a11837a12441fb49e388ce277e134832493a70d1c1a580c32759270e9cc83be93732ec406a8d98933301d48c249958e7e44624acc0d504552436314865a9213012c190828087b714ac88043d987b6115c1ec47478e1a1d1a482c15d267923e602d92a291e7141c4f848d1a1e64942448c051099d223601f86ad0981217635993008d8f01b40ad81f503b519de33b82d505763d9a33bceef057a3bc208ac21f0442) (q (ReplayFast.packedGroup 6 0x33da9acd35906953bd67808ef7056e3bd2a43c6130a66381aa42c7770fa5520e6ca8ca9050a34f22c6c58d1c3d4e463cf9390a903168431151e18316478290cc65112464862a3fc64d255551f641d947b904a07b2763d45f0be108d610d863b110e08d47638232a8f31e340b490a2946f28d451b802882b30e140ac5347a8ea4d1c1de54778be23e4aa3ac3bd0d7e0f029fdc5830bed4a8e43a88a90a7e18242d4512989224a8a741c3871d053b2e76591291a314de6412930583da4bc60b49432a47317a42cc4edd877e1aec76e51cf85de0bdc03790ec86170c2c23650f98c7243e2894c35f06aa336287cc7330fa5433e0e893449f9f01cc0ea4f77885602140f94ee980d602ca75fc64f049916ee30485ba9d6f12348424e638906365272fc65121212d3e5a78e5b86aa34f26c9c79f0b3a06bc2dd4c418dce1ea25a7c08d19f1286e0de8387268a4c2c1fd4a19890e310a1d6d2f11df23edc1618fca862f06640f6408d862e0eb470f808d0e9b18f43e987350fb51bd607390f900510eb618b858d0e9a09a41d68e530f8a0c5c10d8879011a36d472f90ce875b0eb47789238875b473c18b83ad0b1b0ee4a1943ad8e6a286218bcbd30dea0eb438d874d000221e417f8269064648e439a8317216644a45a7882f104a1634201837716b6364c9fd81ed0342092c620458d84d24edc1e283890b191bd691c83ad0e6a3bc22c6c049031d0eb60a0874d062e42cc1348e63250e481218bc08d062e1cd41d68bb706ee2f421d6c6f5062e1c6c00088790f8a1cfc3c6808d2252163484f8fd5075a426c23d93788deb0c5c39a808d0dea3bc45db46f5862e1cfc39a871b0f1a44a40468ef10b1b36ac75b8da70c5e4e6406a8831105e227c45585430c1216b218bc74d04d2394c18b858d08623b042019205019a2f4c239849910fe20b4115862f1bb116363a682691ca6396c4ca8141011a44a43ed8269241a48141de832501f63ba412b8303004e0064a3086f505ee163405a43178e9a09a47298e5b0a6a023489482af061a3adc50c83b91ee23dec2fb84eb062e143c7bb4a19811a286450d874d04d2394c192846306063afc7e7829b28c1396e982874d1cb610c4760840322522f4c9bcc473169e4afe85784989cb74c140a0874d257e396a982c141011a44a43a6826916862edc6d58eb71b4e34643179399105e20941b18db3240a4afc192917b080610c4231800d03da35dc0cc81a1049230a295fc269241a48141de9287809245ea92fc79f0b3a32d63228cb49d6f2d0c75b8bb6a4a31f6c3e851a7a6f207ca4d0c62f13412d3e23991a7169d48c68c5800d22ed1d3692f91290e9a0234918871b00024a1a918d25f05fe44a43a6808d26e2123c2255069a62e010495f4ed38c7a50cc1dc87d29d6f05cc6d54ea18376498a5a7c4731d6e08a44ac8173169d39be91893d11909393e3178473134305cc114474d811a050492f8e4f225226843a688791cde37ac168906919091d360a0925f1c9e44a44d0808d260a48c47378ea106e21cd43a68b1524a216347695305990a2d0c9828d7693430bfc4d0942980d601bc1a253598eae0aac1a25239811a36d2727d25f08c2124c24791291c9e02340a08c85168635dc91c8c28a69707049f243b188ce0ec4192525f811a3ab290ed069190a10ac5a15129811a397c6da4ead9d5a497a13ac3bb064208da046c08d0876127421d846108c64eec252408d99524d6490e848b05fe4dc4395873b0e364e543eb842f011a426ca3a838b04ea44f4894913084eb4d6490e848b05fe4dc438d808d1d524e543eb842f087a05041a3918304ea01d498b942926954dc675283250c2a0edc3e9521d995248749b8522f8c7a387ca1a83b9075a48bc11b547587524cc290ed21d1575519e0b990a2a43b4d64231849b243a1cd49b8521da43a1f329acd16d26b1513e139929284eb0bfc36f852d227a4a2413a8324a88f105c63d5429810a2d729fdcbd102e6375a9e8c41508562ce29dfc6e30eb14eb63ca873b0f994e6e8958758a5cf1b6c97387a8a7330354113537186b60dd469d5239810a06842098f8f24723be230cc61926df039c06553678ea60d229b1c3e724c54d7e0c382089dab1c9c76a8698a6b332a41ad8d3ca6ab0a147e1534b9e02426c16483a91de9268698b934a8e9b26843a6534b937602ca9a2c38707ed4d0e04381f0a67f17dc25c904ea6630c74236409b81360c8a995c54500e64212994c18b01ee08c2993c0b3262e4c660218230849308741248244a62f010405952db8c1e184c2bb5237a46e15da955c52b0aed4a1637a8698a45303248c583269d87119c1914ebfa50a09a47e7849d1a32437475f82f70dbe43b403a8079048a30a40878eed1eae05241b18f271b664c2437e8f5509de367a75fc49d1aee4a141348fcf1a32286450d814100de4c5c5a18ebf18523b0c08781a11e9a48a40ea4ebfa5564c64134922925b6193c75f9084a63309a4021804125013afea3591731d7d4c5e7e7806f257a4a1424e8d771a320504052931918523b0c0878f611ea60f347a681fd1eb14a1624e925fa4be34627e7c49d1a32286450d931704d20bb41778fcf1aee0e1c1fc83f7276e0ef436d922900da1dfc358804300521a64110912a9f9f127468c931704d20bbc1768141250a2d0c20b8fb706c60cbc1988db31ea6) (ReplayFast.packedGroup 6 0x2a4e1a9835915252aa61ad8351155155c60969454aadf00640068194866f121c10b8336aadb1a543418796aad7124455855698902310aa82c4890945236689e86d911b12ab63c8950487a719442468aac866f4204434887304760cdc1e9556785264f8a0e0c1c1053e0ff2ab2c46d07ba0d121f9c33b07e5558e21a843b07255566a7e95590d314bee03592fb0169558603c90ec9f9f556c7e754cda99a31ec63a840519094a4e1359292aabf03dcaaec185046153ce2238fd482c30fc40b04b43968653ca059c0450165556e00f8019027d1e1649187850c45556640b8023027d555e17782ed01621bfa0b0c1610f0e0e4a435c48510d5555609d8348a71711dc9c55549a86605fcaa49456a71718bc9c554e5854a3aac03c8208a88b18ec0c29444836f06dca725401a80208caaa9c1c300d6084250cca1919520dd46f1555180f243aaaa7c237266e0c8aa8dc1712a354fd612e8fb4a6ff4dfc9fa87ccaa9b033486451d39e6246847d44a19855e474c50c554b88de0e8aaa4d46d1dc507460e88908aa8f139c03f5465a19251b4703918728c955162cf86229d430f9c7508028aa871e643dd554182ee428aa9fc44127e1547e2428d948fcf0bec23a87e6aa131cdc7484a199b6a2864a1a8e1f011a542439594fb2a7e1adc10d848b05fe42e4a8f846d0f061a6414b949f218954fe6f183631a795426a848cf8a1cb1934872553b88120e8aa96c00f003e064aa94d43328da064a855c651043642e431d88870a5642ac90c4a4f84d6293aa8fd52908d93e060bd8f80aa171af43cb54d5819a5352942c6f92509541623b94cb29b153f6010801b027d53b63cf87baa9a315947e3538f89064e3a72dc6eb01020bc22ffc17108ee085472d839f0bfe53b2865d0cb1c61396e23b817129a238c2527c0fb0645286672d808d14322f4c6b6847729fa36d4a858a4f1b2a0e0ca8289591ba21cfca9d90a929ad293ea7e808d1ada396c50c8ca92a1636d45e98477149e294c17f8a5d2a62042c1258c430902126443e887f210220b412089590c7e547c6e85505811a35b441788632a761cd48e954fd9432396c654808d1ada2f4c23b82ff091654b462193952a063654a82838329fa374431880d512b220ac418882f2102227c4318e6b1bbe1934a9d871b0f9200042a1846d0a4a188ca9ec7890b420e4aa9dc4771ca6096ca9d839ea9fb2f4ca818d95011a35b4a82838305fe53f4a9dc17b1bb153f623b873f21660c9c3c680cd29f954e620294d6aa6f1cfca6490b2aa6b1cd4a6487ccaa3f04eca8f5533871e0fe2a98c293091e4312a97c507016954b61258a18aa570e4423655298d2a009c1c95527803e00440805521803e0402a8fc73d0e7e42cc31c852b293e42dc72981152249545e0639516a9f310241cf4b3985fe04f452e4a19995234f4a908d3d17a602346b684771cb628646e88959105e218c1b18de30e6a1f5c3e694fb0f1a3654a828dd9070653e250cce5b16722f4c0468d6d21661e34a8f8d3d1886043c50c808d1ada2f4c415882f210222ac12085f90c023764a92c17b0b59548e24493e0967334f459c952186be36d2a8fd4d91bb1547639a8324aa3705dc5e5551388364afc718545984a609541774b39995202346b68bd31cb642fca898b3908ee42fc04694591ba236545ae8959070605c4417886307461e446ec54cb82f6532aa2cc651091a1cfc85986390a564214855813328b2546613580fb0655545e1358100aa2b010408050bf891a42faa89c48d27c1396e72d8cf8aa2311f46ca4e5b9cb60dac6da550f82e63592a86c1a303d938d625784b3296e38d2a71c2ef29c60bd2a85c41d1b692d0e20e84231685396e72d87d72a130dbc6f1550780960a02a82c40b1b29540e24593e09cb74e5472d55018f22326aa7fd0cb044953f6a6582249cb7396c67c54fb891210d424f54f982f60e8aa7bc17b29eb1e441d143a18f1a0e82a79cd5108522ccaa78c77f28b61ea2a77c48d157553b6431845ea9d72974a74c4671c0551eea3d882ea9cf107424c54e5871a380aa71c045285d2ce6211840b1671538614f834487db0fb41a254df871a11b2a6ec6b504fd0e8612d83a0a9b71ad419554d988ee18bc0bd8228a9af11f424c4e6b890a39aaa6ac2f9064d534e4168228a9a320bc431839e90d706bc32283d710d608faa67c48b093d5336a668d47083235daa66c407081a3542a65d0cb074553261938325298f012c96654c58042004c08054c3877e013c08454b1809601241de4b4f8f3e377a046cb4f011a52268eb8db4969f02345a794c1296210eca4454c189162aea872c57709be1662773c65112463b9a389c7130aed3b9e24990e526ce0a5c77354bf801a063aa5ec01528c252ee1e0804f077d52e600b800d020552de011801501fd528ea51804507794d1e0c39347280d52d62fb8ff6a96746b4896509fa966427c6bb54b39b6a103c5ae54b1a2da2d3aa57c30501d2499a9b3c13d26cd21be4378902a95b0d9c64254ab860a5022a54c25704aa0d1aa53c29f27ca01cc1a4548da20e5232a52c86b07a5528e1de947504f9528614b8348a93f1d543ab869890731f9c41c549d98820d220e6c1cd038e00a2a4cc1052811524e09e890929234d6403c8344a91b0d24a32829f0051522e024804b07895226a448c5506de329aa44c36706ea))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c3ca84c71da61df21e1c7d30c7a1df487a9117078611842338387107a43741788a928a631dc42984eb59d6a132276ac69906063b52298c0770ca6160cacb80770ca23adc2c1857d0a62409cae98ee70ef2395c94e8ab92b8b55ec78c50278a621cd403b86511dce15dc30987d3076e0c9423190849e333c5478c8f1a9dcf14c439a858300ee19443bc824b1dce4214231832504d23c345518c6b06be3222786d0271e360af478655b78cfa13a2298c7770a61509623c8228a5830d5466e51e386be40a61b58cbc9cc311841df4531a58257143bc82f52b3a1dc42c1857d0ca2087403b86531cc2092c77390290aee17dc2f686130a6206fc8f186e7249940a608295b705ed3b9e86e8dbb1c351df6082877c9cc31de417b826f1cc21dc42be8651043a18f43e9879307763b9c11b9029291644546dd9424a583571496095b4a40348042bb55c58ee201dc3288eb71da601dc328857d020a1d6c329824b2b6a10c484284632812160c3bc95972b6e0bc486e95a8ab6f4c543becfd91e6e3d647f68eff1fde13cc3be51e3a3c61f4aadac24b1525565e2fb94550bd9522e00f801102054d7e0af818ea61b094cae250ef864a43bc1934e838c7a1f4a709d5b50c7a12d4ade40778ee201da407d48b22ed0ed603a880e87530874741414b88f2384a03bc57d00ee052c2c1875b0eee1de42b283b5075210f48b692b5245248c4039935e8753194c2fb83a922da4c321d4c49b261a0bfcaed832504360ea2986cc5f099247221dac133091a42f432985f72b9656a21d4c3a9076a4c341184a81a17608ca03bc57d02961cd403b942d2b6e565c54095db826a0bfcaed90b6ab6f194c03b942d02961cd42c181332b6e17b4a298463064e576e192804b020156de0a58077026650b439a95b6abb309cc87f83b10779572625a86950d161ea42f155bf88e608aaabdd57b209213bc82940778296194c39a85830eb617dcadf80770ef21594ac080c32b5101de39a875b0c7a56e4a1987d307760c9406480770ef24722adfc14b0ca61cd410e8651026604e4adf863d28661f4c49190bb0776571612b8324ab7f160c2fb95b78eb61de42b295a9ab0247240268100ab4355ec78a8f1989da3c62abdc4f109e6411a768c6290c4e368a692c6290c4e34922b4d0bb22c255ea0a5c57d02950d0638d80008297160cae4814b2b6e50b45e187d702161d6c3bb87792b7e041421f82f500ea001417b826f067615942b48bc32ba6042c329865d2392230c2f6882d2b4204d4a398341052e3b4475d87a9096a178c0cc95a92b89568632e88c3105a230484095a12b8956de3289091027204f410e843f2b3a1de417a82f721da09bc34595b6a58716849614b87abb22e1c1af8b82abb30dac1aa8b90abaf2acc669ce1518a320b4554c8c30cb9052e2be95c90b061f5ca168bc302162a4caeb813d1552571c0a5480fa81e4a54977414b8cba231c407814b19a63224554836b0c4e3142669c37106ce02246694aed8c52189c57655d79786042c549813d2b7d57560e29344aba743d426391170d7a0f12ae8d5d105a20b4c78d55d19e220b5481b55cf8c7a3b12ae6c6b10d6a0efa813c2bb05aa409aae4c6530b0617dc3ad857d0eee1de42b295c92b97194c2fb91c92b7356e426455c9820a5602ae3cbbb1b52035457355b7ab0e56dc1044f9f9f3e40ec1e890209143228444155c597f250fc5ba55c382e607b2ae0cab315860d4c5734bc38c5618a43138bc29d6b014c75a4a318c52189c51855bf9522510457355bda8c21f4aaddc4630a8956e60c5804d046156de0999127048642e2809c62b0c4e29ea784d0131e1a0ac47845013858e0aec8095425843656d431e94250fa556d610d95b38c7a188aad8c2ad0bb156be0cc9592ab5b121cac9559d84a6567248cd5ad12320d4c48a55ad86d60d7c4d655aba962041a961c389258556a632187f10479569e195832522f6119ca5855a580ae051c48855a3a9620402540c65d118620b4460908102162a04ad0c6430482113c24084871a2a2e444ac8ab698bf003c006813e9573317c55c837106b6344a55ccadd06b22ae262fca9b18be0d7c63f559f915216a2160cfed1f720b047e4559d84aa0bb2acdc82d1c29566602183c2982f305c213841117b93bae0a381451dd5565e90282691ca648c28e4cfe51dfe3fbc7f88fed1fb21b3c2788a290d3a0b548e4559580e2011405b55938c861fc411f559181ae034c5b5558f95160374538558d808a4472ac5c6410cb1562658784111621561e0c4818107cd3ad602680511d69561627486890b45489635a86b122f60cac192804924492f5e039807526892aa6a20837106d62f5a549ca9315513b4685c8ed108d93ef619a832f1f79560e321865aaafb104454b502985ee0bd413790dd0aee184c88a8236955340a4554957d189540a66578c5d06ce2ada623c335065e40a2549cc4715252f7e5ef8eae9be309a46f84bdfa882121c2428d0695032a045ef835f06e22f62540ca8315120d645404bdf97fe0d6c5ef55819fca3bfc79b8fef1fda00b40a483eaaaff121c7574c1797be105460b43d589060f52abec35106aa2a62abdc237005218440b354418c861204a2055798c3a15daabbc425081e2a5a549ca93154a0d9454a4c4786d60d7c1b88c4689ef021c27b55758c8216daab9c41715a5) (q (ReplayFast.packedGroup 6 0x57b4171902aabfb57f4af6562186261362b0fc3132bed57b6af68fecac3b183c1195615abda58543ba877720c55856af696151fd957b6aef84ed095e3f62aefc4b11fc956862588fe509d61a2c3418705095e521e7f684ed1fb13c6e36995ec9e3327f44ba817b290d26f625784b1137a55ec275868b0d061bfc25784b1137a55ec3bc95de937b26f478d87791e313c6e25784b12bbd3c6625884af1e3126f6341868b09d612bc25895a10dfe3c6a4abc95701aa26f2b0dc3bb065558667ec8fe509de3bfaaf5d5eb0cb947568ea8fd2ac2f124c842488b8c92188a1cdc4eb0d161a0c258839b2c2e3faa1cdd61909d613bcafe8ff71e0e1a0c34587050dfe222c15782eb05d20b8c3b790051faa3ed47e190090d4a0e6aafec4eb0d161a0cb0b439b807e01a41cd95fcac3313ac3458683095e3f8cb0bc7790dfd5856275868b0d061bfab09c41d292d575621995d4ac2318fc32d560f8b0a28b2b01d6032c1b58343338ff6ac1b39ec3248922ac1715e4516538381aa4e0ab04c82f115616aab03c6592c0b190452556038cd23a34927c6610cca248a1f1c3e3249d1a1e33e86870e810f2e1e58331051546be03791aea467050c045405980b248ca8ded08b226646f414756018d461bca919c03103ce0b2c048515180b648cc8a88038a37f3bfc0a38f5880731a9401c4dc18d4e57f20d8c1b1237e1372646cdc1194e1bb46464dc18dde1bc46e055ff807e1302abcc6352af157f618982c5225d4cee02989d7267557ee28a93149c83081c05c453980da390201cc0390a711b1e1e385b30d8d57e602e802f03d2024242bc8570d514d4e0a8958ca5fb013c97e48538db24d4a148c85305214c8e37387a692231d7c4884d439a8635c42058d4a8a7314e425f510b89e64c8a285c50b0b9607f488555f78dae0ac4387908d09b157d603782df016d57ce189912eabe301bc02282db016d57be36c86e305e157b603385b509b913ee36584fa9f4f3bd416782c31f4d0fb623383ecabd717f4a6b55e982e651ec4d055e78822535aaf2d0d31bc9578e325848d0a891aae0d09121081251f2133c03b0d56099aaf0c1e502ae00f40be54c7876e531aaefd5df20b911a6234846507ed419e2b5906690071c3c04a8803109d577e79184ef209d212e0348331238e0dee425837aabbb01ac05a5233805a0aec91955d380b60aec04751678dae459a476c8ed0e8d57467d48fb7056a3be2ae5c03f04cd52feab79414991f01bc1544b17803252fa550cc8f162e021c55055b9a892089aad4c6272b4f190485195a5a486195aacbc1a12b031214ac955798fb21f3aa95c7d9094537d637784150f7d0e2e1c5949f1be9539e24c94e58bfa1972a55c7d72231529e23794e6a90f11dc1144d938c8a364a9ccc63127313a6e21c8e9a9d73121475c41b7887206daa37c47728dd4fee09a94aaa3df1d548f752cf88d6000438d83268e5318f439449d3a952274a770c4731dc14b0e10f952a9ed71ac49674f6588fe11f46884c47988e3d941988f6aa4af0754a34523788f208aa03bc58b00ed472641695bea323062413983bca21b095492b502797763bae66e8e151b513b8695f822a9dbf06049614c4d8c86190461f40778ee201da5efc67715221964460908114de448456d4a9b821e55fa33bc643152114c62408c4c86ff01e48c8407780ee0dfc32993fa80ef2a6c21e85310ca650b4219843f06fe100c3bc80770afa160c3bb865d118623342f6882d110a3b7c770927517be2a8c5488a7f0cee3ef455b88fd890223f25efc49526e249d45e18569063644c45ef4ee18692488c90792da9dbf04142b48ede95371de403b8a9b1cae50b42be865d020a230c2b4882d1dbf2acc53f8e1515e12a6e3eb85310ca650b43bc837f00ee15f42c187770cba230446185ed178642044168a9b1526569c76f81c504120eec3e992db136e17241fe4edf9dbe0eb45518bdf97ce3bac5ef4edfa1ba409a54dc64d1dbe0d248f7825515360e1c24781c507f61e943d194a706965184770869895370d2412a91ef0c9a3b7ca16920f25b656f4373924d033207e454d95d9020a15a45488a7f156641dc70a8adea04f539415381f924993c3632685769ddb043c8864eeb821e31aa1e1c6530bed0dfe3b8837f078601dc3ad87791cae15f42c187772ba60c347868eed241e472271fc49508d90dfe3b8807706fe1de4775875b0afa1ddc77f8f591fe23fb47f295a9028e0cd427880bf1c7d0dfe3b8877907860c3403b875b06fe10fc219920f1e1b3bfc7ac8ff11f723c34ad2437f8ef201dc3ad9027092e10bc21d920f1dfe3d647f68fb9028e0dfa813c779078601dc39a9027086209a41788e5321b9409e2258eed9cf63bfc7ac8ff11fda21e419a82d5028e2a52775c3c30e6a3b4a54dc64d25862a6a709c64d0bb52a6e0e18edf246d1df630b95788e33190ca2445699dd63bb40a48f2687871dc41e14561a972436a1e1c3c300ee15f42c187770ef2574c3be80770b061de41e1857d2ba6574454d82f704de0bd4ace87770eb6409ca4384b100fa386c2b091ef0e320c2486e81030052072c2b445618ac21ba47094a9b9fda3bfc7ac8fd909e6051c54d4a5f953210a452f43c38ee21d6c1e1857d0b061ddc3bc9027a3925604adc810487871ddc03b85830afa1de43eb83c29dcf3cdc0a28f588787) (ReplayFast.packedGroup 6 0x159e00a8a268ab311bc2ac43f38ca20fca2acc41b093112d62389496895f124c9c343f3873612c4259812d0aed03f6327904281eb163c518401d803a009eb018a52803b194cb1b960e802b009c487960314a60e6c00e960b0cb623048408015128e24944c580f51f7a27b207ac241090e27b200ac90f002a4ed44ba801d1316009cb018a53003a582c32d88c3105a2304840894d224251bc505937713f9009e00a890f2c06294c312862b0c524dec07a8966803b0f4c00ac92f12a60054487960314a612cc257801d0c4a18a451e80fd0e7e156200ec0152c8e580c529801d2c160fcc4609081004e262a1f9d6030cb6294a013d60314a6190c1cd890f2306042c4928015043612c425a8241047a12140cc894d141638dc525864d07e6178a00ed60314a60e6c348868b0d0612c425986952ab215dc326894d2c0e2304840898b2b4238dc4c24015802a580c4b68a52802b580c529801d2c16254c00a86910d161a0c34a894d131625d4acb8e0b141627f4217916d2ab256844998f60803b580c5298953043a194471a40158d161a4448986950d060054aac879912a60e6c2588027003a12cc4a6898f0aee19342b381d712af12244ab401592a625344a9960314a6244c00a8799091a08744c780230ace193c71ac9230c721974461882d2a05008e2179102802b12343458027003a005401190ed27c244324c7d60314a627f478c897492270e6c487892505fe122c489868b0d06007424e898f1c6a1c041558ed907c538d6245890f093a0e6c49282ff004e1a54ab182e11db211b24a9c90f0736254c4a38924931f244c52d495393da244c1b18a5a928f243c1cd868b128e122c17f941713b614b24a3c68b003a4a64876493387361a2c25884b30d2a3c343d349258916431219ccfc1200e0ce47b0491781e20c8a489c90f002a592c39a94ab0fae1f34b2a858b22f60edc252490fac06244c48796372089243e4a989751226263c4878933118620b44a3891708f226844924947ac06294c3158933118620b4a1f89ca9267580c32e8a52921f24cc4a3836f121d263e2bf898e977f11e44d0498fac06294c4a9865d118620b48394957885e4bba4a9c6910d161a0c00e964b0c7a254c3a087d32ada255ca198bbf077243248b6815326ee43b41768701075a26a24abc63d2c76254eb129603122615e432685ef2681247678782b5059e40b248dcff11fca3d642908fb8858b404416282c90562408a489d65912ea57f49968913296e585c013801d002a008ca6087d71c6a44349b6891b12a6255c7a0491b92364d5448e495381a63d02489d32d296e585c4c7891312a6034c3eb8f40abfb4cb4afe5659a65a005401190c90c7a50b408185552ada1f4ab0bd32d08824fc4afec92f13960dbc52d55c98c86512a996c683002a57240559389088257f43bc82f7265a5014140532dab921104055868b0d06007400a82f705ea0a0499690ecabfb572422080ab0d161a0c00e9417253243b4a4d82f4ab931a2c00e92990556162c3418701002a09f489889a8aaff081c0fd85dea2eb19342f6507392ea28f470a89ca92af255c48b5071947a25d406a892e93b710dc8b6439b87361dc42c189daa0df4e5c25150458b0628b278ccc5128dd291678c8a44a08704acb0b503fa086411483887b3207d41163d887b72089410e82190730f6a41ba76cc0010ec639fa2b3ca0b0f3e292a148c29111350e6eafe856707363b64332857b22ea248aa81c92f147a25d4522894d1fbb05cc9cc4ed99db21a2c34887590736159c1258a53096219744609081125e296c4c583750c8626a4a818a0b090a39ac11f8a4b0332572276cca531db215e43ed89da9db30e6c2b396252afd0e6e2b385850afe0e6a4edc9db14590e6e5168ed912460e6c25789db148a1f2452d8a3d09723f6c3b18fdc9db31a2c34184b1095e1bfc76c560b8c86262aafed5fd0ace5892afec9bd2c16583452993410b0a55fe011801502021a4434587590496262c4ba8a3d125e190c48680d5118638347a0882d0ace385449189cb0f9242da841c5312106525a4edc4af2bfa3f8a4c2c9852afe276a4b6c62b0c4e25b28d3c9a102e6469a3f8c7f10a6158de2759636a7db1e449f68498acaf17f424c559bab36230ab2ad56d2c7d38d62c889951c69594e2f88ff6aca31ccca1a564f82ee1aaab26d121106f20dc32e5135a26a127ab25c7d71c3e1a0c34a943323d21292b17c0f3276a58bab24c4b10c9e06fca2f95c8ac8f1944b1256458c5e590e3c890a2ac8318f4a1a91192c7958fe39a87ccac7b1cd4703563b8046381ab1cd4d9106a16b2b1bc5f7137958d63eb93a4ac671cd4729563188761292b17c741286958b67eb85b51fc158ae2778f00ac531f6c50c486b8706102c3cf886a81eb12cc257873f01ea4332b13c43d0949589610d863d1245278e4f193b6ac470e1c21783c0ac2b0e1c217848907ed57f62588feb073613b47ff55f3821608f2ae8cfc907323eaa159c2b32ba157b6a6b8a0aabbf05ccadc45938b261bfa8bac01d002a45d400255a19316043c4f65341937a28b28a3d0ed05e1419e2469340a0cb118c191502b8916451a80ec64b0c6e19aa353c6a72be526f6afe95a1137a57b4174901d2bbe40ac03495fd2b42585415784af209e4194b10961f107e3db484591c720cd40aeafe89bd2b42))) (q (ReplayFast.packedGroup 6 0x1f4ca558fa71f5a254424e858f087610f405c495180360014066821d04aa094ca4a82f112a225dc4ce899f131a190c317865921a648da7d6c68d0d0a1c0497c843b015e56727d3c25704b211b430a80010e361f4c34286970f2d399e1898e669ebf1a3434287009e7b04ac1a243f584aa094c1fa4f278026006c010821b01fe001277ac25704b24c341a0846c945b1cfc98649d9891a42e204dc01304ae094c010809b26190ad67d38ef51f760ad47d649b386d60ddc4e04983a1f648024bec0ab2b3925562408986923311dca89439984b2094c4aa89190f1a0efc4fc814104a655344aa8919073226ccab689830162004c1ca8025032625f21cccf2d07323cc24c1c14112aa26cc009891913064b7c12995d0930726cc0a08013003602d412989551232095412c8a1102824654a7e8a2d0f2227640878982945b3d4c1cc8f4e936755b44aa959c92332554ab6954d13663cf42448491091e24624bec013004203fc953810292330504a7e897d0d0a0954009801b0d2e00843cb8f5f145a02d40c380ff1e5e24647934a2d8d1a1a1412a8253145a0bca7afc25504a60bb4010814100260094058818f219215e4081497d828253f4009825904a600841de943301fe3cb47988f271e520e5c4be4f3d936655340a086850026095c34b80211d0a03fc70693609d0b086c85c49b3aa9a0504009825704b2008479e8e8501fe552423682551f7e124424794fd12323d7a4bec97d021e273248cc919065e27424aac14100260084aa6956d086210d421c895501fe0094a944955a192094c79686850026009434b818d1e5225544d9839d0f2e3cf24d9c36b13dd25564d9893102e22552ab6d56d138d552610d9548aadb0d9c4d3555982863c1aaa6d54d138d3ebe18a83111f5d5536aa680d312e1552624490b8aa173ea41588fb6aa07123c17f834b043611b41c6838f0d2a039c07b8028a9c3029413582eca96f0a4c88154b181ae03545c6549f8696313c1a2548fa41e2492a46c34b295238f2a3ec017001a0402a35c48d2a5542560d7840b0f3e121484a49d593aa08faa31c38727c93b3e16d8ecea65b005c006932ca8c30e1c21983c09d2318c406a8ee0913f1cfc74848318c6205cc4a384b9106220bc44f88ab281314fc30485aaa7bf124c8fa53db8346564a9e6c12d24c54e1e249812b048900562498014a6c712e431685b0a6ab12e47f1534189723f62996c64b202204941235285891641f2710c63721ce3884119524f8c82447a919c7910b5948ae2d081c90bb917f62fe86589c43578c85d8e20a3f3190c77650ab891a42aa8d5c4df1c251a5617f8694a1bf0bfc86f8695868a42dc34a8322a2eb0bfc0738135281145ce21495e8a2c3125c950482783e6209c24c40158c9647d400a8544a2bf51f411f514988e610a4893d2bf13414436317817b2c71441e36b8ceb2292574a87bc0a7013e00a2871c2bb238d038618a80e0a177030c0248014a10f18d4325823321ce51b48fa8545018600521a1c03b21b243cc1a195fe9193015c464402d80ae00b491943cb8d9a0ae41e55083829e461a839c04d00aa133c838c6bd0fa5005600a9086871700541c54a81802a2a02759c0151d653b5600a8ed4a08b0054ade5043802a4582816c0152b0d408e00a90ba839b00540e64ea1802a3a82808c015224d3c3600a93629def0054aa44ee3802a523276cc015293d08d600a82348e9700543a546f5802a1bd2728c01523f1392e00a910687cf00541f34e3d802a3b8a08ec0150239274e00a89d2989f00546274e35802a4f32393c0150e4d1ca600a87289c1700547284b0d802a51aa52dc01528c5294e00a9460949700549ed4a45802a392a51ec01522e528c600a915e832f00540cb4699802a1a62014c015005128b61768704944f054488e4a0ba52a0fec15248d182b607d402188d093fb43dc89149ed802a567494249cb808646324dec6df05c63b3a4d4c2df1c81263e364960093171d8c352803f0626523a4c2c7790e0d1e9e36d87a692eb054c98e492f828a24ba4b6c04300da07d405a49678cfa1e9a4a9c15f04651c66239862b0e3208aa4a6c41b2105251e0b982269277005419383250186438a499c015091e0bfc1c388792202088496794b100522f5ca70492f85920c4449d4923802a03b4915491392262c4420e8b0c9227108c2148c6e921f0154a8587d28d2b005435d8c4e822b005408a8004800738f4001914a8acf00448d544b389663c0415d8fba89670b5415e8ef68963061c9ef43f38902564a1cdc433259503d62da8fe4802b0e6c2758567002a24bc8228694802b0e6c258858f0ace25d4239839b2c06294c07a8015015a0fcc4c584812b2619740cc88c3119a20b44428a4520f241cca4b81690806109c10789a90a36395a258d60314a6159c1f9898b09020054a1689fd08de197420e96568737580c51689bd0ace0fcc4c5848114a6582c1cd84b10966197446090810482042c8ba857691472214348c4732bcd0fce10e83f314a6493cb0643f38ca200541f99649043a248c31c964712da58142b389750cb611cc461882d20e208aa013c12b28ad007645588a2802b009c00a8a27003a197446688850d221a561bb8a5a8d230e6c4a6842906be0dc41b589ed1352272ca9896332bda09a423789fc803b0074497468b8f3238ea341c7db1329) (q (ReplayFast.packedGroup 6 0x3cfc132828d8ac6401a132c6d125b100de158806904ca0a3401b8f0509de3f847fa93091e7e0c440a48749200e24443379002806f0a3427582650dae01a415888891fc200fc3568ff5006e46a47e9888d109a43cc96a86a709b24bd479f9003061a402c3ba85550d0e4be2446d1c70e1e401c2b58f6091130a34275926b04c90a3e2b59006851b099436b80690562096c4448f05006e147c1478fe111c64c24801832b1e7e26cc1318aab107e422c8e3828d200e0d8c3b78ce0851f09944448f050a3e00dc26882b123660a3c7e982eb03f602ea444c03111123cfc0a48df6911300c413282b126123f8435692830fe620fc44488c9225e38ac7b0830d0a6a053a132cffd111a099495d8e32911b3ff436b82b104b60a0c27584f109da3c147f08ff5006e0994023816d1c6601ac41f8f6121161c3a132cffd1e7e099427584ed254a3f82132c6d700d20ac41328f0525061b1e01886a30fe620fc469808f225e0dbc37942658d461b5c1589283107e222446986f30ec6400c80788e31fc200fc44682650f221f1480541519c463d8201bc6d70562054c0a88f3f1ec20c4401b870f100657dc42685351fc243cc70e88af1ff90a3e1478f83096e20fc7fa913322ce16cc91e428f8dae01a4468884d11260a3c3639166a3673fa48d991a91fe946ce7cb82b123a946be2b28348829f420c0a7946d0209449e3179524a1c710dc3d550df848e183c86d45ef8c464c3c33085ee83b7004400681daa19f055c1e681e50365421e02292e0a05f087c52592ce9ff331dc5c08ca9194a2c647dfd5e528dd3e9e24794711f4d3eb644296129f4f123c17f8345053e3e9c525821f29bd3e9e24782ff259e3e7688290de9f3710742fe4ee3891e3b8a733ce6700012676242899c929b11bc4a649478c5e251a7c4c17b2c893dbe10e8e5487db11841f64f6b80b6438a29cc0430a713d7e327922a9ebb3a1484340238912008a74cc2df235d0e7635695ca84cf0e74133472d8e5a3a6237ac0f70de93bd624795649ddf087490c4ee3a9523b8a76ac1892bb13ad67498eb49c9b1d2c76a4a37882e4e424f4c4171ddd276600994bc939f124ca4949cd843648ba4d1c0371c99265e3578f6a9327122455d497b8c4e327a4bbc2ff2a11254639f93a0868327a41a0825784ae0964045846c91d725447b7832f205d20e64e3930d138e20e439a808a90731c6c00090b88b2f004c00d802500423b8447a862b146d164e34686850b2e164a36ac48f2acd169e01b85a7225d1a4e7de8f5c8117022c4bb8f690b121f6a057c065238e401c4758ff8811725ec4bb8f6901363e240458993015e1b5441c82551f861a4c3468013004a1d6424a9009086225c4198818d139a24d40b88f848dab09547e1868d0d2e08e4248812d0f523d8c80786d5236523d63188ee090733da44bb897b132602bc20182551f86022c7c4868d0036009434b848f0f5207548078f9907a220e44ff408b92f63da404d81e10d1a1a1412a82531f863ed44c980ab05e23c1c37f805b0062022c27588f50fe6402494185631fd5264e346868513461c047ff86ed0b0a265a4bdc25304aa0abc7af913092ef1a34342825504a625dc4c982af0e0225ec24d82c4932725ec4bb8f690936269c057c68d0d0a5164ace80af0dfd25ee77a81ee92ef095c12c89771d1a11b24bbc25504a625dc7e182b11f6925de9ca86930d1a1d6424489d904aa3f0c8048331003600944bd89cf13264e240ea897712693e267b486930d0a58ba7b4c09b125528b63ed9434813728b404d8a2294af10141c1954a945b0ddc52b836b138e27a639a930c930f004c01080ff145a531204dc1410042261c4f4809b03dd27a63eb94ab0c7a4e947034987930e07bc2458ef4930f27644c389d913d21a4c3468759028253f412a810f1ebb3d441988f5c9e7b18ac7704f2780ee0232730c47712b1397612c82530779396e1dc8446948311fc4f449378852107449b4a1d810e3c1a4ecc21d13b127e60ff844a93e707ec10385dc93c311cc318822893bb1f1473049398852104449c49c18922433a4dfc59d22190d061a0930c879f10c4a5b430f84aa095c18793e3079d26d67d78f3b13670c541898f2c904f126444087ed04aa094c4138e5b0f7d267e3219120933b06bc92f498d88e6249a4a4c473224d20e641c897108e6126443f882d1292393c52049639e463e940f18f88927b26fc1a989dc924f190c31585fd8bfa126241cc48108fa25fa2c7d3e70001117e12a825709263cf21fac963127a51bc4f943cf879e26cc48a836d124d0f3e48f8a1d06de26d2187c30f135a27441b689e0861f0c3c4da836113810c3e1a98357143907be4c688390b1e122c244848d08f61a3434b87a9138e27a44c3821705f6095412c825306a20d544d3892b087656741fa83bd010226744a481690342105c7ce8f9b1f4239740f783cf061e209422f499d803600940fa81d4931b163c2448a069073163c24689870b1e122c4e389e910720d444d383f506aa24aa41cc58f091627a44e382fb13f211d42448a070706085c246847b003600940ea8949034226340858e591071263624589e90912281c4a481a1004a006c24681d504aa3e341978f4c87eb02ac1fa497783423e624a8c33506623da22c7c01304ae006c12c80211d0a11b430a8001000a3c9c38d81072806) (ReplayFast.packedGroup 6 0x1643fa90f3029d01660018fe10066232402c80e0829f000c7f081a905ba3ecc35682e31e0a0ac47f4805d13463cfc01982e11fa60abc6e084d920060c342aa9217029e401c3108f608563000c7f081a905c63c1401982e11fa60b747d982af05621fd48798dc125ea400c0b6c16d20150ac60018fe103520b8c7828033055e0996464888883d3000c7f081a905c63c1401982e11fa60b747d982af03d2099442387fb26d23d84446827b89de57e2132c2cb096d098e0018fe10eea400c1639620835306a43bc900e83534ba47fa416d8f8a403a02bc2e900a700dc7d940038006014c7fe86b300a21444904405380ae014a070cf9721763d8202bc50f1fe9014e001930720161edc0298fd300ae000c983900b0d3e0144070816d006e3f0416f8f050062445c9ea853520061a9c3b18313108643cc47088d50e4619cc379416d81c2037c0018e8705be098c78240e180063a1c0708f0502da3f040d4826389e23fd47f492071c3616fc1ed9116835305b47e0825500ae000c983900b00a206a47fa911724124f54645867d0cfe17dc3198791208a31c20b6c00302da06a61028ff482db3fd40d480e11e0a000c0288e87222e482433e816d09e23fa498984e882db000c02893d52006445c0708f0500b61b2c02b8e87162605b42a885470a9a057c79f85ef04c63fa441f91bd02b63e5a0d4c003003205b60289117031e15442a690da81c3000c74c80df806e3f0202bc003055e015c7e980df1f660b3c15b8f051d323f0206fc6c125f9015e1668053a62a3eca017c2af05a61d22001c0571f661b0400191451fe900b68b48fc08007000c7b0888d1e0a00b47fe8f83005e015c7d9805320060fac0a48f3f269e3fd2029c05312b63fd202bc0031ec200b47fe8f830076015c070900301be23548798e3300aa3cfa06fcf051ffa0b242b28fe901be1d8414740e19e0a3ff4164803b0ec61a9c87988d5111a037e278898e80af00dc7e08ffd05921a8c0238057108643cc47088d511c6400c3b1831301be3fa436481a92c023f4c27582df144d037e80180470aea140480391ff0a6a132202bc2c91c6622bc3538f3f061a400c2ab91b88007037c00185131e09000e06f84eb00063ecc0168ffd00ae051c721816d05623cfa06fc0031f6600dc7e0802d1ffa3e0c01d80df065a0cd480380e120060994782814702d909960168ffd22ae06a47e9416d805a3ff40018fb305923e0c01d86a7108e1fec3b180371f8205ac3e18f971fd238947fa40e180063ecc01b8fc1005a3ff47c1803b01be0cd480386e3065a0b2435186b9213a3cfc0a280c11c660c442d388470a6a1fec265800d008e0aa48768f0505ee05ac1f48f9681bf037c7828057028e0384801909d1e7e24bc721876109e2401c2b18fe881c30b243b186a70626248206fc04701c2037c79f40e185921a8c0a280c1125e0c442d387630a6a490480140df808e00dc7e082c9213a400c3b186a70626210c42d837d02821334afa86bd02d9000e7c186c1000600d40178f3f1e0a144c26640038d82014c0168ffd1d0e000c78280df05b601bc99d92b71fd21b8c031900701c213ac91d8e45112a3cfc9168dfb0e8e400a070d0f50afe57c206fc0031e0a1b040168ffd1f82388c42688010a26238c87a84cd200614d479f814501820382001c6c100a600b47fe8f83028e0b5406f81e903c63f4c7cb80031f82388c42887fb119e574a001c3e905b2435c03c82a505563fa419686c309e2000a06fd31501be3fa427e8ff481bf4c5427582d526d21fcc8998057247500b67c1870b1ec209ec7f4802d1f8200dc27f8fb2805b17847828147005e015c42e84ff009a3ecc79f82c7062203040168119065a26dc1708fd304ca38bc4209368805b030401788091016200487987f701be097c0b8802c84f71c2c7b08f832612144479f803504f63f0418a90f50da23eca18ac27b1f824c2479f80c1028a144435985350a9e400c07087ff100a239c4238747200e214c15782dd04c63eca13dd3091e7e03040a285110d661b5c01b8fb304f643d48018535062a038440187ff055e239c4298747200d1c2e3858fb32bf63fd23a4ce411fa513fe27f93148e173e0c01b8fc12612159479f8fe90da33fd4188803b23d63c14163814900ba21641708fd304ca1f7a158c055200509960f48ff523b63e0a0b6c16d1fa506a67fa91c102db1edc805403783523c1401b8fe902da3f842f08ffd0d46158c471900720061d84189870d11a23d84711884d11be1c820b6c16d11a23d820b6c03f006e3fa40d48f0500e20ac412d8283065e01841328f3f00821d240a085070ac6401c36891c7109a213c879922d0d4e1364801830d06de1554385816d1fe91c2e35787750e161d023a4c03f03523c141328f3f0082018401b8fe90562158c0a990070da2471c42690f30d4e1364801830d0aaa040c05f899a84cb018401b8fe905621d249b541a984ca3f8401880371fd206a444448f992160a32132c05b006e3fa415882651ffa1b2c47c91c71c46401c2ba8f6091f300c4426908b21e61b1c71986a709d63cfc84e900291a300dc446c5651fd122262b28f6083530cbc01b8fe9056222243539003111a06a47fe488d80b60ac436584f311f2422c36341a9806e06a47f4488980b61d2641f908b238e0a32132c0371fd215947b082b12612)))) (q (q (ReplayFast.packedGroup 6 0x117c495414f86da20e206fc62b0c5e28fa05ec013004a10c40c78e5c81730fd451a40af9ffe0adc7e14091923a3c3c80b82c3203d01961368e5280b73d8caac8f4080b30a54aaa40538c721f4a01fc25300520c1451e92c7055100ce3e087a0805f055c02f87dc805b017c06087e4800700cc0168ffd00063f8401784f31e0a13b47f480711fea13ac02d4033805a3ff40018fe1005e13cc78284ed1fd2158c80384eb00ca01c40298fd300663ecc3b0803f109a213c46f922d0f6e403c80587c520061c3446d8f3f13e20b6c8f38fc0807f00b47fe80031fc200bc2798f0509da3fa40198fb3008a158c0388ff509d600fc2e58f97015e3f0437495f105b6159476789b701720e6c7d392ac807f00b47fe80031fc200bc2768fe909d6386c7e0856502a100ce0298fd3005e13ac0018fe1005a3ff42768fe900ca3fd42798f05094e3a1c127803f00b207f41018f971f06055c8918397107e2114845881525a257847e082231c3615942ad8f61261e00cc02f8f3f0fba01040a98553017e040202cc02f09d6000c7f0802d1ffa13b47f484f31e0a01c44ba8f3f006700b47fe80031fc200bc2768fe90ac6401c35087610065014e0168ffd00063f8401784f31e0a13b47f48563200e01c47fa84eb0d42081c4ba8f3f0ec24e047d98033a5aa0c44421885b19662222017c0031fc2014c782803300b200b47fe802f11a6235c89987fb11923d842b58565200e3fa43628a28811f58742a2402f80b200b47fe80031fc248d4803856b005a3ff47fa802f0a063fa436480031fc2014c782803300b24ccc7b04061819a055202cc02d1ffa0b547828053805e14747fa402f80b23fa403280031fc200b47fe86a100c200bc782808f2016014c86c8091200600e479f80bd0de6235c3fd803304c902f60168ffd055e0b5c1678fd3298e3eca048c16d011f00b47fe80031fc2014c86c87b70d523fd47e9900f1f0619a410285f680cb00b47fe86c5051901860168ffd00b23fa42b18761200d01660168ffd0d92000c7f0802f1e0a00cc02990d9119614d416a8ff500b249743ad900f0cd24d442cc40598d92017446988d722661fec675910b0b664882029c8d511261fd40018fe1005e3c14019802d1ffa0b5491a88c9200e3d842ba8fe900ba1b247fa84db221616cc0f085f50cd2403a017c0031fc200b47fe80531f8201647f486c9005e3fd403080651126235491a9007239a403c7b0866900c64b5c26d406580063f847fa80531f8201bc03092271f0600bc0168ffd0d42237c86c90f30d52402c0328fd3040e02f458983431f65019603780031fc200b47fe86a11d0e448c7d9900f008a1afc13e92b7061a1b8c80387c50ec2487c801406180a63f0402c8fe9005a3ff436480031fc20b6c7d9898b20060b7c7e987b702d900be0168ffd005e0b247d9402f80a63f04037802d1ffa01140178ff480b3014c7e0806f005a3ff47fa805900b70b2401780451f6501660298fc11c363fd42e5805b241e26dc02c8fb3008a57c4843812f1f4e0e6c13c40599fea014c7e0806f00b6489c7c189b7241e386c2e580591e7e01044d48fd325964bca02dc0531f820b6c7d980591e7e0b7c7e98ff500de00b47fe80031fc2158c0a99007242648d44fe8f8280b300b47fe8e2d0519015e1c6941880a700b47fe82bd00a63fa402b925b1ec1015e0168ffd00063f8435080531fd2391c147405380ae014c7b0405780063f840168ffd0d42018447c4053805a3ff436580031fc21a842ba9007121648d4198806511a63e5c845828b078e142c7fa40378d1e1d02016c0591f82014c02d86d9200e00b47828057258a3fa402280370a3e289c3838f610eea47c4476900280b700b47828057258a3fa401b80591f82000c7f0805b25fe02f40478f8280b7016c7e9408f90ae402a02dc02d1e0a015c9628fe90d6a00dc02c8fc10e02403c3b6900705724a7a01bc057006e3fd202bc02d1e0a016402b8fc0806f01647e080371fa6037c7d984eb057201640168f05008a289c35a885306723f047e991bb1f2e0f241fe834918b500de02c8fc100a600b478291a9028213ac175820700b23f0435a80452376142438280b91f2e3fa436c806b200e3d84406888f200500b602c8fc100063f840168fd300b613bc7f48ff5006e3ecc35a8d2080b701647e08053011e3e5c0168fd300b23f0402d80031fc200cc97f82e71f06078c15d80910fea1fcc86c908b0d523dac8059007298e4a2479f91512005023e0168fd300b23f0404780df1f661ad41738f6b200e03863b7913c811f3fd44778fe900b2450c7e0402d80b23f0402d80031fc200cc15f808f005a21443fd889901223fd40f38f9711de053a047c0031fc200cc02c8fc109de3fa47fa88ef0aca3e5c1448f60805b00b47f480591f820afc02d808f0ac60382047c88d005b037c7d9825300b23f0415f805b00063f8401988bd1c5247747cb832d078e00b444d87fd04f602440478f8303c20504027815b03520f9c7e741a9828e3d82016c0590059053e8b48fe881c33f04803833925d5037e06f805980063f8436f81a9055e0b8c16e82e11e0a3ecc7e9803300b213ac2778fe91fea23bc2b28f971ec2079c9b487f521e64bd413192f9201501660f48f8300063f840d482dd1f661ab41718f0505c23f4c157825505623fa402e89a31e7e) (q (ReplayFast.packedGroup 6 0x14f629e8a4312e618dc8738233019a05a437a84a7095a12ac29f453d8a9a1a6432285570a7a068c4a5453d8a7a1a643228557035e504c5044557948618bc29e84a7095a12a42dc88b51152155a34cc98928d614f22a6c54d14911a5e32486fc8d1b05a4b11454d8b121534496453f8c5a007629f801d0b55153629e86990bce129c2bd868d0d2e28bc49f86ad113a22a439386352af22594119878d02d2153234bc68d0a7a1a642f384a70d2e2504356889d10ea1ca44b590e7019a150438d94028e53129c25580d50c6214fa34bc62d0a7a129c25684ab280655e438d878d0d2d1c9e317853d094e12b42abc5570b5114f629e8a248e47157c31146998e1614f434c8587143d1a663ad870b0a7a160434c8a0e8e27425c4a5470b8c8e1bf234cc6ed094e12a434c46fd8c6a1f6433545e18bc2292229ec53d0deb15ec51d46f391421532368c1af1cd6446c2dc46cb81be49ba00ad0e701ce08cc07b80148d8318d436046c99fb24ac477f46c18faa19aa29ec53d0b0e2962356c4a7095213da350c4c9098e0034adb46999fb23fb48f28fe48b2f01c405a453d8d1a165c25384ad095212ac52186ed0c5a13d444e8875115214f42d4871b0f1a3a0a34bc53d003a16a2346c58114551a160bf82588b2f25cc2cb8589125919fe9f582328ce718dc87382c9046518863c8910c8beb129c256862f02e6582472745ef88a228da2f0ca090b5f1eac0f345a78c22384a2cbc4a7095646dc31893828b2701547f145578f1a55e22a7c085083e07ca2a6c5af0bf616c228cc42903da4dd43dd451184da1be417b450b82a20932284c78d0f7d13fe17f838d064a42dc025802089b7434c730445f891e508a1fac46f02e24afc11243eb8c7a51921f3c23500b10f6e208841708162cba1e4cfc51f9613b47e343998c6a1f4a1cbc28d21b50e2e0bf828c86fb011c28c9268869f192c0e6854486871dd486143418c8630ea19cc6510a5618ec0ad83158436254c31143118e6a01dca1a430fa392230a148c461069d01a6034829122d10b7616e830f15fe05ec5a3430f82e205dc5de42dd97422cc40b98d5685af1c4438942d382a601040359177011625d2167c14d262d0b36174935285970b6c8434013802640ba164c01321750afe009932c8573004c87b40158026005215bc0132a050ac60098e208553004c499428f802624ea146c01312450a2e009838a8513004c540427d8026393213dc013208909e6009878484cb004c81642638026408a0e6c013039909660098ea084af004c808425580263c32129c0131ded08d60098ed883df004c11a41e980261d2a0d4c0130de9065e0098e50831b004c777416d8026392a0adc01307cd05460098e3c829f004c393410780261ca207fc0131c15037e0098b0c817b004c52d40b98026294a04dc0131495022e0098e348053004c0cb402580261a62010c0130051006e8f687ce802702f4009883906ca288a009c01b134e02e41a08e852866009423d849302d2037c0098e830f1a02f40ad4013934e02e4012801b1d0a124c24890c906820954009825300421ccc081808b02a60bc2045c3410042432400980250e66040c06f943302d23a1423d80bd04aa094c3b987671c3e1e3472d82ed029a23ac0a789d0803702e400d802581163a1200dc9a70172037c12a802504a654a400d82ed05e23b4c3b9858c8037009406f9529286605a48648341017a0954009801b04b2094c07f82ef077e1bf43c69307016a16440a6809b286a1d9c1a481511d3e041a0a8c255142a284c50689d109723ef47aa409b84aa094c177809b02a20d043b6834902b7288c0a7c10702da26b42388429104d041e49a8353126103fe8648e85068202f412a8ed30b1a10c43998769092a46e41a440df8c7a0d0434282550d2e094c010942d0f2e3a0c70f90f90ee6381c05582f0817302e405ec34103dd02e64b88a23134e056c07f810704a620e473380b92172022c05e814b14721ccc7d780df1dc102f605e8938817324dc0098025031a20e40a7847304a612640a5887f105a02e40d489f513ee18ac3998faf246d06a641c814f04a607a41888faf1ee21ccc0d441e988e6126443f882d1dc208943158171128506a60b88944820f004c01083410352041c0f4808b061d07a63ea9118835307a400d800504ad03fe4d380ff03523da20f4c7d503d103fe4d380ff12c2098c2018439087e27fc4f78383155a2852131c97d0136247a07fc0ff02b6269c346868504aa094c13182ef12fa555c129809b0682261c48a89b303d209943b98f3a84c7100c21f8263129e25bc4ae864308de126444188a5223e25a2131c263087e100c13c89f507062ab451f42798806026c1a0892b08e6249c4bc814b0afe2602131c4390806257c4bf898d140103fe4d3868d0d0a095434b825301fe555c21c8a2304f21eb40018263029e280a13cc08b28a5098e3cf8a4681ff056c4d38a2312e20d044e381e904ca0d0413180fe84cb094c3bb8fae81ff004c129802101fe3cb2131c1e90682004c01083110626098c79d80ff81fe25f422f84031e7a24f2131c7330ee6165c201945883d30d04009825300423ed441c831106263d048028733020d079e3cf80028353094c12a80ab0b260bc20b6c3531071056e1a0815b02da11f4503416d83de288a0adc1ef0732054651189551482) (ReplayFast.packedGroup 6 0x1f7e20e84b9073d0a2e1458dde8ed3387c741876907d51d2695c83488517200c2be828a8e3342ccb1986bf0e6642dc02582ff043a1f7c24992cd08da37bc3c180ff0e5a0092145c8451b62200c4648af705162bdc3a487190e6a2bdcb1982ff216e1d4c025917706962f3c400848f10ad1c6644c88a306be349c60180d50e310a2e6e786290a7e313461f865b2882043c466810b1a72221417f87530696123c6c895e708de0dc46b5828b194921164228db111932bdc1b58cf4908b200c6d8884515ed1d2694e8748908b2d6442283710cba4a743a98ca51182313461f9531210222f68908d90876b0e1c2198f6f28ae06f424883b5142122d607b8020915f092c61f48ad8c4e18a46e3453fa866061429f90c891472e5c5b7810f2881002e0d9881b001522863ed941c913f05dc0f6489d98a2513244dc79102ee3922401c80315ed226631586291789223e39d872b004922361c6952890e710c4134838710e60ea2444c0fb09f921ce93f912925c60c040c1802090bb1e440bb954a90b334e41b18de090af373c6c884111d21213e1c1840b1559211e4238c5306de328a423c37506ce33ca33ac6751a711cc63988c6506ea34da398c36306b6328a145c2ff030e1cc421f8269289e42b414583bc9007200c6d8461989260bfcaaf808f0c1a054412b86192109023e0da817f011d21163a48db0908311dc1154839a3f2420446088278c8624323f4c6372abe022c11980170d0914b617f87710eee14b4192867d04fd19ee9fe8622894f1fa433d4339a88a18ec19c9263094e436a40fc6ef08421efa40acfb7270a3f2a406c4171f41201623e8d9090070ddc6f04801890230fa00ac637002900be3ee883e800f001c017402d800e00b2005c00700151f7600387dc8cf7001c33d47e9800e1fa23f0c0070fc10f7e24582ff07be45b23feceed2242342a3fdc0d510611f7e249821d0e6e0bfc39890b71d7603ec3ef47f985d602ea3fbcfe30fe719a47ec47e788fe34e23f2c2ff092608743988ebb289e1f7e07f910129191f0e0a894ae8f4314cc9b7478588fe24623a4c35f1a711d1e6c787ab0da32d3c00146798876395a33ac35b194919c62078eb08beb1c640a294408bc30684ac945c58dde0e9c210940a8b7f124c9ef8545036a05422dcc63721ce08cc024834f89220d3c06191f48a9b053c27f453f81ce1a1229ec63d2c6913f631c90b30a561cfc311878122c61af487e80110b4512b60bb92328957124c87044a9891a194485595cf2109129e074825688bb10a42fe4455905a230c88f445385fe227a10bc7d9272905aeacd890c80130a34aae4007800e00245128a430b7217d44a5957122a624b41af89ea800f001c4c441438f0a0092019c8a3119900260048007131238643e1821d042e14fc3158215095a12a425585e110224244a2b8e790c2e183c2b94009842e14fc4a58a4302e61d242a64007842e14fc3158009000e11543a34009842e14fc315845d0e8d001e36885b30a7e190c10b862b0a7a129c25487470cb23abcac988c3105a08ac1148e7d1cea39e42e285c909fa16fc74493151cd2114c2fb85b31d1200cc73884a91cf2002400381e113e637b40a1816b03660f1c1e88e6d241e1104512416b895239e433c8675103a206c47b87f90f4205ac1e383d1055e483c7364033800e19d41e690cf103e00ca229c2170a7e18ac32c88c3105a08a411580070ce2114c86792dd24d91eb635e84c68da31b442dcc53f144a16e452446d18a7e190c10b862b0e8e1174ac981990cb2230445984ad0952292436895750f32290c50487ad12ae27ea3e1c53f0c8229222fac5f5042d1f06217916c8f5b085c25686208f1711cc0d7864513a91e162cf878a8eeb03340b4823089ef123432784f720cd1db605281b7013a00823b1c64f01be09322a5c6db0e261c0202ac54b1c020154118474b8386432407cc0e901f20082389c6b10d5e3a0a379c4e71c2518fe061820b2326010401046078dea091a2a6c4a7095a189c2d5454b80a24c1c9ea8e8280ab015474142178a7a085c528439f88de1e443798498842f085c3138a42842f15344b984ad09560e7c2d48989042e190c408863d0436129c25490c9286639f473a8e79261e152c27e91168b53193c833848d219250cc27bc2c90a890e7e512854d12e60e7c31e84f708521c4a27bc4a7095a12a4229863f0c862624a1687630ece252c52c892d0eda1e3452185a9115a21dc27b858314550e7e2a689730e96114c30286070c8627ec4c48763073e29623b6ce830e6a0dac4e4439f88de50cca2f824b02d228244f58f6529ae0e0c43e887f10e621843f382f9073e272412d951c8ecf18f4096824721b651b407180de8ec714f4253875b06ee1f6c4968e1f01e651b48be8fe28e9710744fd454d8a9a29223a4c8a915511d1e25684ab042e190c40847298b4207240c192728e4f437c37ac125023e00820cbc48d032d1b4625684a90da118362498151048916e65218641094e12b4313911f0b72114c46187b32b3d116e092945088a712b4255865908b6230422a84530c191ab63c690b288b712b425585fd08b61174408454d8a9a290a34cc63d20e608c40288891099e1ae4741467f891a023a2a6c54d12e516e625684a92aea43549274557850a0f622a6c4a7095a18f429f86410c4e569433f453f94a2))) (q (ReplayFast.packedGroup 6 0xee41dd88b50f320a8a188c3a515ea41ec578862915ce194c29f8a6f08520c44568888d08de2b0c23f94a70bfa21fc30088a911350c46329874d0f261e5425587290a7e1934329831104fa24f4272815b1b761e842c1896089572b9c3ed8afb286a0d844478ac30eae12aa4b8c8b5219125be20285fc85570e4c34482aa8547074c1fe92ef0546118c447832492d7103453249698c224b224b2c67d0db6133c2914945928a008240bc7a50f46205a4b0c5f728d2176c478877c92bf0dc41ad8d1c92bb0e1c3d28eb29287039c4a1495b8a360bc23d0c1cf03921e824aac15b0b4215cc709450b8926142a4a9c59f0bb9253e207841b1a91252e8188f1309de40d24a2ca3d24cd250e07b80de9283184c065493f85fe4a4a49ec0f7263124ee4478e82927315cc2f1493781ee09ac195488d85fe124c10d874d111a11b499e81c9121124d63be8e12926707141cd4931887e09a404e942a87cf0bfc191826d07cd24be23795389257233444294a691c7070c47148b581ce22d2446c21b05fe123c882888d0fb6387ca1a89278e761e5a446c7352c663a0c35f87968b631cd485b43a5a0f60e9432185b1124e223447c94410cb2043c4628825125610a40a392f103e524ae595837706e22d7c4908b18911b41ec47c86430cb223344428481294e2cd4acb892b111a3522493d07b11f250b449348f98c4e23e2493d55f074a16c424086530c8641eca2086592b26042c08788c3119a066443a88a9110a529c6b18d0522ea359ca1990c902d205fc066802109ce249c2f48d5b09725022493c64d1fee176c3ed87530ef916c61d2864320f6086c6d486290cb6230484091f91a3a0bfc2d88b45224235ec43c848f124d16c61d2864320f636a4314865b118242048fc8d1d05fe230c4548875285a36bcaaf907b1b5218a410d8d550f2250cc864816902fe03340738e490b62008430484b90a86368438d85e9115a3a0c8b583e129e124b68e185e292571204321821b11822334840888523f244842ac8d491a0a123c84d4927843650cc4249528924718442d090db046603dc0c9485980e254ba1d2c859074a30ac58583770cba31141af8371119a30245f388851246248460a492385fe10a410d846f0ab2535c23d8c1f0e6a54c4882806501fd24861349632874b226442c83a528be193c3298447124210a47ea8fc90fb6470c39a9433219254a474193650b4253c42f1492196762cd4202846f2bd51d363a68e1e874b21646d7865d118a1fb441288c310c2517c4908b451af6105c1ca838302ee1e442238f7703e61efc1d28c8901021bac12d82f6924322646aa491f85fe0c8a48ec463265628f248ac64f092642142a281c902a124463138629185d216642c8c2b1876197446188cd10c22214a19942d02d2305420e846f27d9242e2f4916a91f318a46e543d5882a0f5247bc1c3277923be9ff816d205523b64ed940522da122caaf82ff043650cc864846d02fe07dc10293f901ce008427385de91c706e401048e1918a1084377937c91ab06e40bf820c915b17a445648d3947a11b2456c0210572508244cc729265209540ad81cf0f43037c51e87a090b3557c342d45308c251540df813304b21a14a0c47318e8e0a2c39887352c7e216444c90b7299e531cb19489995ee19d442cc28b0e621d1c39a807d132a2bdca7d84a308c60c941348bcf10b236146ae884f1b8d1cc603e8747132a0a2c57b8731272a2262398c74705164e54145848d15ee1d1c4ca807d179e373c398941110b3238432e473195ee01f43a3828b11aa58c439847478e8e0a2c57b87d711a51d1e14587d9115a1f5c6ee885922da2bdc3a3843506ea3282456c28b10b222b4a02807d15ee092c47648ad851622b49bb88e300fa2f3a456c85905fe0a2c8b6848b00fa23549b8873f049622b242cc28b15ee1f5c42c48ed989a2f3c31588ed0e7e42dc066865b0c56230c416822b08ee35aa476c62b189a196c4708dce91ab238c5e74899989a226461f88d50cb5238e6b58f1916b12386461882d1cc235aa1e2d27f27720f12423c269215a0cac3e28ee480fb0a2c57b863d00fa5304b1a88e280fb0a2c57b807d11c11ff62528649040a1bf23d3c38f0f4d01f603e828b0ffa2bdc3eb8859282e211a475c3b326ba3a0c01bc681006d01f614587fd25320a2c3fe946d286605fc31e90db01ce008483d86990fae1f6410d8af710b2122ca0b916d05fe11b44e99429040a0ecc741928902da40ac03e85230b311ff631e828b0ffa58d4a608af711c733d41aa8d3891c34e5442c48df8ca6594a3fec7fd15ee234e6f0836f19e91ff614587fd11a6128c252848911b7163422448d38ffa0a2c83d946d2866234c10d8af70e62122c8b682ff115a3bd4236815d02d91ff6145907b0c7a436c4698af72a4622b43e8939506421ff432484a50b1a387ca9194330dfa47442f9851b0a3a516c8a347fd8ffa2862456c7d9115a1d1a45ec019001a064a456cc4d115a23048408c3f117a2d623fecc4d187e1ff484088c111591ff68fc87fd164d235e00f815d2649153e888854e915b22b432d48d5918242048fc8d3891a718f414588d1891a233e119946d0319232ea1789051d05063632892ed0319200e14984392a6507e60fc926e85170a2c2c3880291931e443df48a388ae2ab242bc19905261002422c4931eb9) (q (ReplayFast.packedGroup 6 0x135234dc285190101de950827d0afa2b9c950801f05461d2439a807704fa2f0c34d85e9040e080c740896b11191a6e950801f0e6a01dc3ad8395061a160c4ff8fef1fb21de43b886a51fda3fc4362870d0e42237447288e70fd64a4434d839d1eb256347d54749a54215f4151801f2542160c50047459aea35cc25c8d708d470bfc85b832521de1deca3e82730e91164e1868fb506460e742c944d58202031c32680770ea623cc2bb446b898205b21e1c46308d60c0c4ae8a3124b109f6351857d0d461d6c4d9801f061a13541e185e913fe3f8c39a93ad2c7e40143c986a504fa07a436190090e1a1d1439043c38d46160c1e189b28e9f09a42189205250e3a0226ac01f13661a8c15184d500ee1cd450385e9040e080c4ff8e810e9e1de45758aa3084e0f223a7c4e70e9d25aea29945508c256341de46a3a54226544d9865324720a8c00f84d51366404c32992a1134e13ac8e18feb0d52224c879826112d6517c33b8659118620b45378a7f1c9e2bd2130c395061a0abc1348fb504c213643518fe30a2a3ffa4d9c9b30afa26cc2c184d5003e2bd45758af1097227fc7ec496b88963f54abb896b14bd281e03b8a7f14de2bd404084730852469a500c07701761cd41349205008245ea34dc395061a0abc1348fab073a098412f8fd90d3600ac26749ff898e1af475a474f816e5654020874e8beb0ddc1af837118d11356503857d1402007c4ff8a0709aa18ac2fa96330b621cd413480cd17ee21e45018c171dc1281e32989ff1402135431585f508e6007c3ed8e8d10f253941bb95e71839280e23e8c1e940327fc26a862b0bea11cc00f94e506be3004af3837117fa2f641c3843104d24edc1de878d02d241e4417882d1156230c7248601223d27fe4ff929d13fe1354a72945f0afa11cc1af8a0118a22562500d5e71a1127fe12584d508e6517c7b2865d119a221424c837706be104468749fd8dba177a4fdc37706be34fa4facdcb02e62d4226ac4d5139315f42d244d59392160c4e484df09d6194c15189fd0cba2304840801f072a0c342d987db1d1a3fac4fb887909aa224c8798ff70a1e3f8c1ce8fb504d227d24e4c64d054627f432e88c12102007c4d389f705fe1d4c4fd848f10f20aa492a834b218a187c21983e9249227224fdc9fb05fe27fc4fa8269087e394c3bb8fd493ff194c2fb8ff71f921ddc03b844b05ca0c924fec2a304960d7c5ce49fb88222eba4fbcb7523f22e724fac37117011ffe31c827a8fbb1f743ff49ef8c5617d24f5c62b0c4e2ed24d6cbfb02e22c1240dc4ed1fd51b4e6d78d5529b22eea2a4c325064e1afc2a4939c8d3b4c5419545cb8c22167c3e789270fa10e7e35a86fe84cf0d7c6994039891e271a00fc0390afa0a8c5e1839f003e19dc32c88c3119a20b444286d30d3a2bc453f8ad102f6278200fc0390b060a8c4d6881b054600e439a864d04ce0bfc3a99633216e012c8bb810106920d2c00f85332be2123c0ca8577237e172c90782d90411206e01c8653054617dc364c6c91fed0e7e01c929d1036160c151839f15c22b1c53b89d198a253621cfcaf515e229fc5688ac315d6107425c817b08fe0e7a4d1c653134527262b285e2938f111c1d28fd490370a8c40d89ad8cba230c416893d9b5235547308bba903700e494e82a304cf19744668885118620b4133881b29b21f2c5ce4897832209447c2488d98562a6c68e481b86be3412408cb451aaa3c645dd46c983223dec16e87791fda1b247f284e70aca3d648df814512ea3cda364c4ed09e21b2226ac4d722d213540318fc30d9e3d8c9ad90088f9711fca53456d8ada4c3a369cae1159a266c546469d94ee53645634039807216969508994898b131429bc53709da58aa29bcfe709e63bf2262cfd71fb613c477d432981f614ac39f90b30c7243348f984c506521e5c2359124807300e432987db1119130610f9480897f011c028820a87cb09dc19242679b5e0d7c69a40398546194c0c8803904a21f6c7c24039935a137c27582a30322194c2d989b30fb626a47c28feb078e1aa444b881b0a3a3c1c02e8e9d1f3215e432989ad13661f6c151830d09d606447c284df1fd61aa44498267201a43644d4945f0c9a17340e981cb000600e428d8ffe8073516c5e1865313521f6c74681911f0a00e4802888f0f960e3c89285330f6a00847ea83e5089a11b405480c9063e15a201cc69d1d163a3c275865d1186143c4168fe3007a130401c84bf0b4a14dc408943d0c8656fc5ba46a98b66135426b86d300ce24f2133d0d921e61aa41338fe3265e3ed24d9c6530fb63fda4d1c5f7134526b63298683134d26a622383a52429269e3298598934706441288f7a928b2514075802084a3094453d8a6b02e22b324cdc481294d08de01088b5030a08da4c7c4292ae5262622383a51f91261e3298981a0f616624bfd117266a08c24bec1c3037225c24bcc72b12e74c7c74143db86be0ddc59443a587b60e92255d45f088d0f6e1ed84aa927b000c2e68f98911b48e47fb47a189c6148a394c1471df112ae214841d16590e961ed8b3708463502188c41718f10a8e1d28af515ce0c4433b8a91223e12044668885294e2b44a1686530e9a0e9457383111522120457a8677223e233444294a715a21e4c46287ed0f1a41ec57886290c7a29bc21495970466436c3dd8adb0306) (ReplayFast.packedGroup 6 0x527c085865d118620b44fb8a251d5e113c2428959175d28965f38375188913563268a29027643ac2f1878711e2135449243df803e0174051865307be2892051c001014615d638d8bf687bf45b417f83e107be3bd41f194690aea2492512c05d003e45b42458653134e1d4c4928a2510363c9c2244a2585b21ddc72941618bee05822b6c48b05fe086c236824b22da51b431e90c928660eac3a48161144a15b44e94a258c9a122c17f854f0c4628a409d857102da28944924a298c9a460c81587572aa247f42f14a25a58613522a6c38f0542153226ad0eb1882178a0b0c64d09aa153c3c381610f5213942ed4a239d460c8a059c0b32261287e7dc8fe5253e3fc250ac51d0a3612ca1f7c64d0bbe176c49a83ef0dce187c9cd477b92f61dea509c62b2bbd284635794da89c3138436d85de941b119c0b38a3c94132a6c61a49f796a230d4acb8d88935b011421e957f04fe262e34090c080bb007c3eb805d0cbf197c4b5c37506b634fa32fccab06c631aa18dd3011c3202ea0ead1cb0bbd017618d85830636193400f805d093a1224246847b08ca118c23093bb03aa042c62f955b12d64ad4864873f0f921f142af8623032a2f0c2cf8eaf0cba223c61a88c30dee20b432f898b0a3a1c224c5c20913162dd49cc83631359262e5ea8c391fba2c2232fcfcf0b86197a4b5d55b18be030c8c588ad2a5215e4a3e41d5803e017424e846308c24eec18d84df091215e40ea86b50bd2147428d856905ea1de400c952928f91de68c290ed0dc649320eac31b003e017424e846308c24eec26f864d09d6122424682af0ef201b4058851d03aa16842ec92bd0d511de62bc85690d9225f40dc85e90cbe01240ca46c9a35a09e42a9d18d28650c6e00f805d093a123418d85530d921ddc3bc896b24511b2600f849d091a122423184610ca64eec364806b131648a2364d55b18be1b2410493490b31154e00f805d27e20c6c326801f00ba1274244846508c6118432993bb0aa6261c4cc809d134e14ac4d9c639098225124ccc64d016a01c4a34859923964aaa4c3c26b25a50c6e00f805d27e2007c02e849d091a194c4c38c5f2ab601cc18d898b8e7e16624c3c01f00ba127423184610ca64eec244848d08ca154c03694b3014a06e44a285988aa719342b485990aa615542a490b28f8f1e941fe46c98a061b24a3446cf8b3e1ea2364c99905ea1b6c1cf46b589be177c8d591cb0ef9143e13483c48a074374281407f89c601fa02bc1cb00ad140e1cf86dd05e90e7e17a839f05d90a8e17a82ed0d6a49c202ec05d003e110432985f70b060a8a18dca3d051d0a8e02e865d118620b44609081003e110432985f70a361474287843b0af20c6c2af86c909ae0a8c36794d913ed0a8e5e1865d118620b41518ba71ac6035428142a3854633fa364c64d0cba230c41684410ca617dc275849b087610d410e932b0a8a283c2e1826b05e216a43e487c721da0cac36180cd0d921b3c3c88fdf1ff640044c58fb08d9f376c1b18d348d93359c281cba7128e2cd218dc01f0882194c02e85f70af2193428d85030a3a126c21d843520ce15a4364947d04f21b3c92685e30c3e153c18d896585e257bc87646cfa8fa46148e582f12a2e4392364c5690c9a086c49180f70d8e0c6c23686c925b65002364c21b0aba56ca363c64d05e21b1c96d8233117a46348c285e28d8f472caf795610bc5135eaad952880bb01744c384d68c2f0b948bd44d7803e10ec220857d0b061b2213cd1ad28fa26ca02ec01f093610ec21a84411412283402e85651f9e281c62f85df0c22185c30e861f0a9e15e44cc830322aa259413c86fb04da0bc202eca0d1412007c24d84eb055e16cc26f856b141e09ac0548ff11fca3bfc7d5805d0d9e135c94f91331f721b1c1708fec941b282427582af09be46fc16f86a89413007c220843b130e064424d86530b3228242b28a0d141e4bec7bd82dd2c321ebc98a85510655283e32685450392056a506c64d06512826329864d0b3214ac00f843b088246fc8598329263e516c05a8759069928062d08a3d0a9d261e00f853d003e10ec2208a01130d281e7e791aa940351b4a198923231a46aa15ecfed057a3ee24d9d52103a9247e135891e92d701d403582f492bb0bfc9e090b691cf4b0c01241dd83ba3bfa472d067003d2376246824503920e4c469488d8c3e153a424c575291d206e17f9429016e011496947eba90e3f923bdcbe7153631aa3b8c4670602568a3a4c21f10911c8686e91850bbd1c36a3e931c854f4374a0793c9054a0a9c93246bb8aba188a354cfb91fca496c7ac46a5aab6317c0c946a3864e1aec19144d58c9a1354236454faa7a11b2065c021116a032a26ad53d0bb2177427390ea85470d0432d88c1210247e461d427d8bd246aa139c84f1af506c61c181712a7501de0bb854f0cad007e13e8ae704e601dc00f82a303621d4c2be8e8d0e6a1a8a1cec81b1ffd06c6139857d054606c45e1827d111906c61398077003e08e42d986530b063fdc2fb81e128aa06fc132856b0aca3e647c290091fd6055c03386cf036109ce1ce8077132a09ca1cec27d15cd09ce03b801f072a0a8c18689a709d6137c7f58ff70a3a143c3548f071fc6224c879839d1f6a09cc0a481471e8245dc7b14077a54215f403b92a105fe007c15196330b621cd4139826921de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c37b855f0a3602a4156807327790ab63269229022a223c3e495448153137c7e78329140d005e0188017055a437494d82db05c64af403791cf134e02a4453864d25b6493428e8982855b005c19989a684a343d4704832483931c4c37f40178062194c4d381c9002e17a415686b50dc6558200bc01f006212742318461134e07249dd84df09d6016c24f8779002e0064006829d117a54a40808251256a3d2c7bc8f29232e14b224fc01f00621274231846103924eec02d805d08f6066403c86c921d208c480995931521072601889a709be13ac15782f50a361aa2018c05d00620b940e4806b0121072601882df0392007c220805d0ca60c74199c4df09d60abc28e86a8863b52cc4cc4031803e017402d8031134e0c7403a82d901210c76220843b0d4a137c27584d7246209447798f791e520ccc7b940318062269c27581c9003e10ec220849b00b6194c26f86b50a360c7416c8779002e22f414e849f23961704363810104a23d2c7bc8f290a5b39147bf449f893e493218ec6b50a36137c32684eb055e01fc17881151402178c8e590e525b614cc01094f10fa60c74190874921b609447a58f7924b63dca018c9a709d6007c21d844100ba0abc02d84df0a9a0b6403c8e2721da50cc36182510a5a3bcc0188f708a9b007c220843b0392269c26f8403033213ac157805b231a197435488c50b9a2094001943304a23bcc7bc81ed22e1072632981c9015216620e4c01f088201748d6826b18be00344d384df0d6a1de44ad405da8be007c246849d003e2394327848d0a8a0724995805d051e087421d854f0f921c8a02ec64f003e12342a281c9123a017405489a680bb016c00f85a91c32193c246854503922474015932b08760abc02e90dd21da1b0c4d384eb0a5b06441288ef322963de202ec01f0c9e12342a281c9123a09ac18182f1134e1bdc3ac84df09d60abc28d8a1e80b7007c02e939500b513868828ebb08910386a1a863d01c1016e02e899500b5135632994b486f71cd4b1f94c70649016e00f805d094a0dec9c4805b2012128c244848d08f649d47e1833109aa042c6928eaf181113567b18145028e3d0478388f303f6081c49a437b80ba007c2518489091a11ec252805b06f6402493a8fc30662135408593031e0e0aec4bd8eaf17b113567b18145028e3d0478388f301764bdc28e893486f7007c02e84a3091a0c3424b84a500b640241bd8f632ab610ec157846309aa269c27584df2a523fac918929f06460b647e144d5855e40243ad858325f63c1c0a48f410aca462c7f5807510963f0a1bdc2af066a051c78382eb05be3ffc7e187610d8a0dec38742ada1ca187429985990bd2137c13e916f11c60ab4a7043df8bee384a194c6cf0bbd0aae71986c50662337a13cc4e10e010756471827c81c3006c44740c9891a283a048c0c923160c8a02dc56b00ba007c2528091003e016c220876f11b1024600f805d00b64db402d805d003e024407081d50ac61dac25289ad20dd0756048801f00b60a9c70c84b30ef5038602d805d003e171c47880e10ac655fc25240e1a31e016c32985630b3217a429184cf009a15a2048c05b00ba4e2400f405b80ba007c02d84a504f25414224809125124894070409180b609e404890690176160c28e856300ba007c25282ab008a4abc0ea42ab80ba0aac00f409180ba007ca82856904f2017400f84a501220c84a6387cc812309e402e805b054e15a406680910cba327c461882d1632251c5c0427987be1dbc00f805d29f6016c194947d07be194c2c1856312ea259413681e920ce09e4a34877f2c7d0f7e02e801f094a0f7c36c82e7093f1d64235c3031ecd0f7e19485630ca6166402d947d003e0174b1894fb0c9a0f7c19089650a3a171c47885cb0bb10f7e2b1805b065251f400f805d2c6253ec252864d01460f7c4b2804b0b8e23c446e82790b96178a1efc0410c2d0ca600f805d094a15a417282aba3020c8a02dc05b00ba194c2c194b480b7017402d86d90eb21c44a1a405b8b8e463c00f805d00b60aaca1a8321189e541494588db058a1dea155c5c7231e017400f8e1f0c7a553c231849f139a1e5a02dc5c7231e007c02e805b1c3e50d41908c4f05de10ec3cb405b80b6171ca7d918f2536387c15582690f2d0aae1188e1f23d20bba14bc4df0bc5017600f805d07be0aac1949405091611ac492872d05fe54dc17f873d149e0a5c473816c88d7007c02e83df05560ca4a0282ff0c7254dc527864d0ae211aa1f2c29f0a9a04542364329a056501417f864d0a560ca431c953709820a544a242ab80ba0aac00f89db07bd0aae00f805d01460f7c32983e50276505c326916d280a0bfc245854f08da23b4aed87c90c4615c44928ec9055606e449c43e5a82e45b4051940505fe122c2a7918320564d643719339001a14b413e8598856f40ac14f82b687c70a843e343df803e017424582ff0ca645b412583df0e7e42dc07d83e308da05841c6816d1de90586245873f05fe0f8c752846d02c2153c26f84d487c71cfc85b80fb05fe0c948f7848b043e04544e9816d0eae40ac3ff93fe82c311b4752816087bf017400f916d09160bfc05183df0b0615b423691051dea0f8c1c6816d124a1d5c11a888f07c915b600f805d01460f7c2b684df049645b424582ff08da13542cf85a12a7a558c5e18ea50e76) (q (ReplayFast.packedGroup 6 0x34b21e4c62b08e617f21e1c0b90f9d007e329801f01e21d3439a859681a30f2425d80d109020f0c3298d2d1656140c314865d2b2e11c423788c51a2232f468288250fda14622a6c62b0c522e4a1e4c3c30976034424083c8879b0f347fb40d1878603446044519870e007c078874d04621e340b483b90776419428c44bb87863472259c47320f20794a4b43c391f20f0a1fdd27f0f1a05a428c43c381a20fec25d83c309662a6c2c580172b8112ce23f850306be0d641a9846f08e62a445f38bf9182a15345ba43c38ca61f6c28486432882196c460908122420f0c00b89e4878711fc32d88cd110a15641ac8353085212cc1b083350c7a50d470f8d9719f632ac6b7873b04ea1e4c218891707864102284c361188912ee768854f153615d428444a7897a12ec2534597ac3608c22bac58b15cd1426068943d0cb60fec2a78a9b118a1fb45738db70b0a14242b6c35719b914266db8da10dda36a432987db0ada355428488108adb36bc6d089ff267d153e0688c2a8a13108c284874c87f70fa45a280d1161615d4321865b119a221454d854f0ada2cec1fd8b348aeb190c32d88cd110a1f2a1fdc353163e11fc321865b1182420411f819907f60d6458c43fb8e6a0e1c4ef82690862118c18189c307f61e9405c456d89f22d122a7c92f09f22cd41a983590d2229bc58f8b191606153639a80f1240913e61b08b5e893f190cb26419b8c8618a432d88c3105a230484089471342036c2278eaf047e066c016419d8b0a158ca3440d1833a034424f801720522b0a24fc64f025a1d9c6dd8f6507932cac1e48b9c87d318a43138b4a833b067400b80d106a613e20cec64f0ece03440ce84d7093e0d4c5c6419d825a36ec327876701a2067424f854d0e6a1974466888507d115361b08bd4893f11fc1e4c4730a0506765818b3b29ca1a42068c0d1033906963ed94351c3e1adc3a0868f0e2a4d820cec3c915cd034632787671776034432e88c3105a3baa08bce1519b903465a28da9003e04b46dd849f04722eec068858b003d03460a086530fb6197446188c5105a20946bd8549034a06745108daf128e034406d87e11012045c1e68f6c8a93105cae18dae8a5b11c492945038852539a27cc35f1565135e1a98b1e87d311fc2ac864f09ae2e9c1ac8b81240a09a407780e5272e0fa226bc4731ced12ce23f842906c217f42398bd4893f4ed400f446b819a251a1f7c6ed097213e21f4c0df0a890f9604d90ac87bb24b42ee43cd8b0a17da1e4c0170676005c8f143ad86f6346c1b78cae86f70d8c1aa8cda86774b0468e4333a10a118c4a090da863b0ddc4f2836b19750c6e15e85968583052477c42818502013c0258230857b010498c42ad8c9a4e7202dc2ef05ea011405a4017803e005c02d939484fb122c17f86f31c2621249ac40b385fe0f9202dc01f0fae007c00b80b313b602cc00b801f11da007c00b940500b60af20b0c0010aea4b3a059c01f002e0bfc02d8653016645b4217843b139e05845768bde8167007c00b82ff00b602cc33b916d080609f421a953715da196446287ed15f62bd4568940d154509f6059805b0cee09f2059c24b002d017686e805d1c25005e00f80b3055a589c02d801f055a02cc00b936d0a7a0af657a8ad114fe213c56d42ad8166007c00b84a3094a118c15696310e6a0dec19342ad802e007c02d853d0b06268a151c6dd0bb109f65378a9115ea2b44b278ada8167007c3eb8016815302cc25940739bfa417a00bc017015201cc02d8aa304fa17a47fb427d8e0e3ffc3778afa80e702a400b801f055a17a413e857900e509f61538489054501ce156805b15da01cc00b801f01522a8c2f482c1093610dc21e827c855b02a400b801f134e0ab494c82a6855b016c83d90132166005c55187070c9a007c0548e19055a0eb416282c123820c6caca9203255612742e388f108f62a4457580032b260f241e68ada84fb26bc259809f014e07ec500827c855b0af410384b28547071415389b707de4c2c2ef4073815217a426f864d002e2364039827d0bb20714973407389be007c0548e1900b61df40858a9100e6121c56140c98dde1ee2054c017003e194c05489b70c9a0a9c244945f093a491c1f483dd28d2178c30e861f08da44ac19d93bf0af24392054c01700b6194c55180a9142a17da054cfb9057a0aec383851f1dfd024656d959714dd017686e95b0802f007c00b9389003e005c02d9631112e017426f864d0122118c949801f002e58c4a7d89231c3e50cca78918d0bc5024600b84a3003d017600b801f00b612949c4843b0122269a00bc0170af2017400b801f019201ac054849d091a1cfc91440c980ba005c00f82a300ea1cfca8c80c924510a8e00b801f055a1274176846308ca09a439f90b30c7219342a4405d802e15e400f9523055a0a8c86e8017003e1274a3f86e322f20c74134805c863b4c7c85942a3803e548c1568017003e194c326852b093a118c52782a3063a02744d9431da0ce0c72151c017055a193428182a325550ab600b80a9803e016c220843b012341ec4d14017803e548c00b405d88d64efa018c7a32a65005e02e805b002e042caad803100ea0cec914918b012243b408a90ad0d120e4c998847b15da01ce7578a908063005c1578031134e13ac26f851d0ad6287a018c05d002e00c400f82ed05ea) (ReplayFast.packedGroup 6 0x5d413a8c2a896b123c10d82ff01e242dc3519105029e03fc8ad43df8e6230ea13ac6290c8619642c5811906f2190c46090812242365c0ba83df06da334446088cd110a034432982ff01e2245c85b863d096a09d43a644b5890215643219081224235221efc3790c862304840912102ea35ea1e1c48f04360bfc0788f9c86f3162c08c817501a2194c0d2c48f043604bc7d381a4860f18f4a1a86870785067e07885b0823304640cf830684c318542c7419f823205d41ef8826823305d42c580d1096a046432987db13523fdc2fb819f0896305c7ea419f82820cb4130883f100e046c0978f628233190c17f865302820cb43ed89a9104e2304461908110ea448408c8d971af60dcc63e4119872a0c3431482af04d242b419280cd0e36164c41f8843100e216c1bc90772882150c0cf8529023112d606881750ca6162c3ed8e8d10f2067417f86d487bf230446188cd210220b4442811720ee12cc5c6842907bd045e08b8bba893b385466e8e4f19e10f7e70a84b5177506762268fd51226107c8ce417581a2122c0ba849d0b164ed40ce83df087616a43a0cbf906d22f9a1efc3df02e9067606881750b164ed4245849d0806086c44b9433219205a406680e307be3b4c1d582630e361a1c8ef81270e821a043d486430c52194c32c88c3118a21d4412854303da14940cc819d0699225e0ba937707bf54a4a369433231a18f432985a10c9a13042c2855b07bd21ee46090812242365a42ec8c1118642044169121066905d60688175060e122c17f885d09e90c1e62887ca82eb162c068862910f6229c2ec864302822e345ea890d118a20943f6836917020a4c21a86d508ce0c14183925902ea46543d28ba703a6072c44b4175884616cc2339259232a1e640cc85d70b9a1ef40f681f1206640843768175220d229e31480d11092176243dc6430b160344314887b114e565c32c88c3105a0cd2453c6430c52196446188c5105a1fb470a883319f60e1c21788a70e2a0884ad5800503a64f92453c42f070e0c14183803f1c060f3c0e981cb0f4a225e4ec8020807f10bc1c3848b18b210ac37787bd0f7e1e643c6910312ae3b94a5d829f039600fa43dc64301a2122c31482ff10921964418885da2da212e88093710e361cec0008ea91d76026c093949e909304bc7d348339c62385466448319182230c840882d224220467188d489013033436748038c52229443d93f283d3193415691250c460f0c0f484e50ef916a62d48c4483370854419943e81a3066c69688f901a11de63158bc88ecf189c67240d18ece066c068877903361d9c00b8af119da2f243f8cc51287d1de657885a914111d9e0cd8d2d11f203441e9819b186a066c5a8819b0ece374c32195972b5a066c6c480d1033616146de86ed0ef22f249da87c986ae33b23bcc659118a1fb4461882d033238446b1842f070e255c3cc87bd0f7210ac0f2878d192e08a49db847919d91d9e06883d3033623e44c989f68ecb005c3b346e1a6ee341227ac4f5161517665d795971605171e70a8f191991135615e80b4833703440cd87d70ef213520cdc7790336269a13bc09b111e0c9c1958303147a09dc01244f596ea3c6460a4335975e385466843318dda0cd43b2419b8ef2194c2fb819b0c7a4dec34c946d21923f6484181531eb20cc469184b91a690cc619a832f1fe23ee48c785c70ac6313cb0c8fef1b8a1c7c671419b8ef2194c2fb8ff70cba230c454882d0ef2194c2fb80d107a618a40cd8dc517aa34fc5af8ddb188a3c6470a84b9106205ccacb84872b2635bc67d80cd0b56365c0cc83872c2a10bc423859b09121bcc505419b81a20f4c0a084f50336197446388770ef2194c2fb80d107a6193431485d90662463c2e3856b0ac6131c93887c9090e564c0cc819d12c222fc37087d30eb21c5c70984890c3e4d823e4cc2d187655ec1f743318ca617dc7f8875f0ec20cc47f78fed236a3ee22ecc64d0c2218543e485630bb2176c8e587a509120fc48a647c98f923fc43af8fee89eb19744638877118620b43bc86530bee03441e9862916922c2c5818b2b16aa1bb432184871d5e564c0b594d9163e12e427a810b03322cd4268893513fe51a48c790c320911de62c187788f972fe470a8b748ef3161400b87790ef72b0c69f836f19791de62c28779002e18a43bd87c795362bec3c5c35715651dee3a48a908ef31974461882d0b0a005c31480d10b521d9c3a48cbd287e2e723b7cbf90ed70d5c622419b9812279c5ce819b1a691d9eaeb8a7e8e9752c453f80dd15651d261aa836319f51cf668895971811032e51e80ca8e6310a442e472d8f22449a1fac4850f1500260088008875b106c1fa42d385a646e218ec31d07590dee1af837a863b050418e41b188ee06c2391c04b11951b5e2478802896310fc25844a987a612a20dcc1b90e9501a636b80688e2b12248b243438d5e0d0a388c48114051c3e00b8730859b147c16642cf80d60b3a37bc2ff14b90f3e24783ce8147050405146cfa2da0bfc24592cf14451b2624089d48d8f07d44e541a9864206a2362c41729d91ad632287f0803f23e400f46a98e6a1f4a347c47308b9007e22e847108de33b400f8d628c2f45246e545dd88fe120460445cb88e217f22cbc47f158515d623e8d968a9f11c42378473163e2cd400f8b028a3311c422e44bb88fe))) (q (ReplayFast.packedGroup 6 0x18a400f8c4d0b8e174c29286551182230c45988750c164ed48b684030d72307c5fc81a70e3e432406685430f3e16ea35cc6290caa23144128671a5e25432305c6290b8e174c292873d060e4ed41ab8bf88bb3565c6c845d39b2e565c62245c7989a18a49da95230b8e174c32a88c5104a17648b68403286605a4a8687408bb3313431485d30caa2314412943302d21d040d1830703da10ac63545d399ea0da465245c7989a3784622854f034645b432c840326f223122bad0990465153e62283071a7d15262ba854f07a62eec6f288c5104a55ac6bd81a70a91153e2ba801f0a9d15d62c58629003e31342ba86590b8e23044618c2b0aba42044168e372b2e045c0858fa71af5171e62685c70ba616bc60f45d38c521964461882d27b60c1c2ec885d1062113c39e88090455171e62685c726ee13d22e3c6290cb2230c41688c12102194c1838e370216171c2e98b9d1f4e45b49bb8b8d086a0da47fc45d38c5205ac71886e11f4e4ddc66445c797aa38c49bb8d6e8aeb31343148db1179e30fc48688c11186420441691211c6236449bb8d6a848b4324a36857501c607349c341c789224214122860f038d0e5e0959491270d071e22d81c7072d154ea3685528aeb432407194330c7a086c248845b051a0a2446b872512e515766158d1d060e36c22a7c3d31b61079e0f38c1e8a4b3644acb8c3e860f121c9ed401f8062007c5a842d788fa3622068c4811869007e183801f002e153c01880d10aba15d2068c0d1003e005c292821b0c7a4324703948b060a0b5a07ec47108de330200fc0d101fa153c2928031003e10a49da85c708e2332c5f887672b2d171e2ae849910fa42046c48de9186915d66768c3508e2190c22e86710c4e360a2aec47d090230620d2c4810ce1007e292817501a2194c0d285250a9e05d40188c350c86120400f454f82ea00c46d445258a9e1494018855d14f2005c1b58b888abb00c42a780d109d6092c61a454f82ea149400b803101a22b7c66a8bb30c5650fc41688c30496560c611452581a21494249812b1d7e06640ba80311b522f2421484732bd2372a1eec3dd093114960ba80311b522f2461a84eb890210a44c64175806205d45a844df810a104c0f8417581a2092c26f81750062374c27584df002e00c41b78cec89d700c457844df806230d40ba803109d64ed4321865d09be230484091211b1113ae0188c3500621de4068864313ee2f2470887c11ac5137ea918dd319da0da464b44b39af636bc6aa83f18812227a1eec36d0ae90de6327813d09ca15da1a3c41708ea0e0c0bb94f4860f092c068403181a2092c01842f9881e052a130c09b0b6100c6130803116150bd608594ea84eb1ae435e87cc84c300c41308275002e2d14537836b163d09d613082750c8600c431480d1168a2d7c486944111862334085882d110a0db458f8fa705fe2cec4978b3505ea2c0c07890ad06e62c6217ad5bf06e603348568b1884c309d40188261002e2d7c537836f163d0986068848b0c8618a45af890d118620b443a8261163e385438f8b030c7a4324066854306d2149458c864d20fa0bce260952884c3034417f8643121a230c416848b0c52194c9da8b0310922cec24295811d5e066408582f30b3e0bd43bf878704c211b217ac64d07b90bce81591830dc60bfc2458695111e03344208b3526e245b216bc6d52a5109d606881750c8600c45a2890d0a9e120446088cd2102221483b8241292e579c0cc810b0806109c59d94eb163108f617c860a82331d44a50403f83223ca2018c65d06f2046400b8031007e074e5fc81cb86de31120c9c29305e500fe0188119152100c61bc8119002e194c01887db134e074c32684df219251b4a1994352b9e522c0c982d7060d00c60e588c12102190c89083790232005c01f803110f601a61b78cd08063034400b864311824204018806906de0dd462c40698c7a086c245843507da0a4c034810b0ad608f41a3819929d101a6149864d069253ac2ae91128063193431e821b0916190c46188a910ea2304840862919f6035c1b38cab086a0a4c1f680310f4a01a438d85430a4a18243118ddb0ba6226cb0a8d6e80d33a0c8f780b9004a1c4ca71403f8396230484086432242230c41683790232005c068832d0ca604143a5885d1c1a166427584df1e6a01a47978293007e38541b38b80807f23143f688c3105a2e3467d85c7007e1c520e9c017020a09d20e5c119002e18a4259811906f21d9410d80d10916230484086432242005c57d8adb15660da45518435052600c41f687990f4a201c0e581d307e211b408e83050e26008415e82f4900f0a4c46287ed2c2a2b4421187bb0f222bd21f6c293284e0fe40cc95f307d91d9608c876486f3197408c801706f205d45488bf906d630aa1bcc11902ea2304840864322420de410d80170c52034431e90c928da50cc703948b018a12cc0c986d51af61ea61b58cd08dab123c8b244b38c862b9c55984810a310de632e8119002e230c41687cb119a2214461882d1182420408c801706f241dc259868794fe14a61b58b8c86f304640ba88c3105a005c08b42758e963d020bad4c101a1046632e858b119a2214294837904ea04640ba80d10ca61f6c3888559182a194c70f8585286617dc1dd83b9207a16a42078d9706da2fb22d4c2ff122d163e4ff93548a53) (q (ReplayFast.packedGroup 6 0x535c14193f689671964461882d08e62684347847d1b1911663208659118221a423f845908a211cc51b8bae88b311fc22e431f979e20146c8840f129237520f5c94f03d6190432c88c3105a0c7c23e8811175d0c7e32c88cd110a15642fe8473174d07ae40281ea85eb18a417a8387063e190432c88c111864204416853107f611645ba8f6f173911661c384730456268406684591ede34d222ccc09259e21e21fdc659118a1fb4412838708fe0d643478b75170212441d4826908620fec9db431f870e2f3c2758c3f063e3dbc69c431f88fe45246ea42f583e218a417a86410cb2230c41684b303e218a43208659118620b418f88c1210214c432984f502561bdc7fc8373253a1162259cad128de29fa22ccd6f28de2f5218fcd0528de2e7217ac62915ee07ac69c880102563e9a0f8c62908fe07ac3208659119a22142ac868f174d07ae6b58919179d020e43c82a90c2a488a034c01f00d2074c314801f03d601a4145945d15ce195c46287ed104a230445988690eb60bd466e836719120c7c22c832d096635ec0d3879f082e1b149a181f107b21ef434f808309f512ce1c38431079e380c3cc8199214236ba22cc1eb00d22b9c17a833a863f01a417a8cdd1aaa07ac5738629003e0a2ca2e865706ce3224461882d022e2314412842306760c7c3a9813d121250e40cc84b2863f19c4615431982d2543217ac629003e07ac034828b28ba2b9c32b88c50fda230c416873505ea36bc18c821b1d061e343628d7b10f21574439895f19110c665dd95c7128d0bd639a862928ba195c46188a9105a24f46aa8e830f1a55046d742c3870e10c48f081cd1c0507ce17f8491043642dc19280e7016611b41a2813709fd075e24881e683a7194c0c6c7db2ca501a60f5818d058612a429281f30c52007c161807d0c82075c32b88c5104a063417a83190876074c3d585d303b201a460f81a70f3e2032034c6292b2e01a20e9c43b03a6122431486410cae230445990811d2e068c22c836f19e20c7c65e445983461224320854f1bb60c7e34583ec83e7007c161807d03ae063429284a90c520c7c0f985d30b8e137a18fccc906de35ba0f9c6290c82195c0f98319118a2094211831f08b2137e1b78bf888b310d431486410cae231441288c121023a5c0d1950d03e205a41b78081046232f43919430863f10d4622854f0346543414981f102d20204118872305d90c66655836f18b10bd61b3808517f210ac0d181f083af0c6457d818d1566007c161807d0c8218a432a83691546230484090c92972522c1ab8ac309522a445ef81d71c6e10d417a4319831a007c16186290632194c2de842f0fae53ec2f88aa3085640f218ccad108462acc00f807d0c8219642de88c50fda1f5c8648e1f29f646948d0878d15461efc12e845883cf18f4467418d858618a418c853d03ce0c7c9bb863d09be123411993290319137e2e9860b087645b41b1873c863f079c00f82c300fa0c6429e86290c821964462882509be16ec3e0896a83cf007c161807d063218a431e831f0f5623440f385c78c82196446288252b2e35242118670863f18f424488cf00fa14f431486410cb207cca9186410cb223048408be7063e171a0f9c8c5104a02141ba842b03e207cc0d18c448c371e7c63e460b97ce565c63e45c798d60c1c5f344df834e137a18fc31f1c6d0c66314801f058601f432086590a7a2bec2de9523154610ac18c45bd80fa143e2d78ada863f042c15b4319918a432407b87ed04361bbc3de87bf0f3e1e3456d8e8309120c7c1ae846d15860e340b682b68587007c1618319020a1d2c287854919a633d43208a1319e115265ea836f1719143e3a5850f0a922e341b38b810fae58c22a4cc511c2a251c678450f8ca6143c5e78b8d06ce3fe43eb94fb175e1eac3cf8f488a1f18a462888328633149431482c30e1e190432b88c5104a230c41688c110d20c642a485bd0a1e2ebc5c085c713d1143e4ac9399089e11440b48a3718fa58c421d850e8b8f58c421d81690a1d16f6042842b03e2069c2ddc3751b2d152631486410cae231441288c3105a230445988690a9216ec5d38baf0706108c0d3879f07b228dc9a185bd0906186a2ddc9591cc2113c2288a371a910c66292862905861c3c3208657118a1fb441288c3105a007c2dd842f070e171c305963106321dc49dd460b97024e640b98c9e8b8f02147bb842b02d207c4b1181990f1a550c4ab45bb891218a438786410cae230c41686530a924f847fc45498a920dd45ea45499cc20dd46b74525803e1492161c629003e29fc57b8de5118620b470a8ab314fe007c57b8de5118620b47188ad1118a1fb441288c110d2152456d81a70f3e105c1ec81f10f7a020416186eb0cf22a8a2a4c01f15ee29fc6f288c3105a38c456885bb0a922bec46287ed075210bc1c3877106322a8c21586ef0f7a1efc3cc878d12ae530c9eb45bb95222f7c18387c11585152653f8de5118622a43eb963f15ea1e34a3345258ca61f5cb2941f383e607c40b481990cfd116616a8f0a8633211cb1841eb8b1615242928db703d6092c68e93b50ad907ae00f858b0a921494a2e8db10c5236dc32a88c5104a230c42a88c12102157461593db2b2e38dc22c844f1af6042c1e18cdd0e3e068c8649433019a05a418c950d03d60da412d8403010250c4644452587a6) (ReplayFast.packedGroup 6 0xf7425c8b3f06be29aa01cc5810c6a00e43e882ff065a1d5c80487611ffe1c1c36f86dd055e54c47e18feb1c52271c426839504d243cc2c9403985fe3a343e8872b0f9e223c05c803900350f761ee8b2287bf109c58c43dd94d20d7c59e43dba5a23e621e1c3c316420f6c53043c386c20d8c533431996560d8c53742f988120b5e17c8e30848b071c2fd959681a301a400f81191b9e374c32083191b5203446c482d7034e103c1bb8af107922f2431e93b519da08cc23883dd02d23b6a068c0690232007c6e783191ba636a406883c3179209141b98c9710e60db4676424580d20f0c5e4801f1b9e0c646d481191ba603443208d6308de106c1bb8af1048a23e425d85fc878701a400f8dcf063236a431583c281a330d406888f927b50c6600f8069063236242d78dce8633122400f8069063230d41ef81e717910f7e034801f0232373c6e9862b1bca230c41688a91c62358c21783871b9627d45df90a319da1e343e093b71a5a0e361ae8c968633373c1c68bc90c7a23e4ac58307118a34b4412916d0466100c18c438d8c5637949ed88c3089e20b44d08dca848b154c9c341f383b2466a08cc8f90231071e242879f1969046600f80691b9e0e34ac588c1119a420443488850a4a36a42988c35038e358c08c8d89048a2bc41b8836b06be325c67692551a59071e2ac84bb05ae07cc0e38ced06d62bc2122d3b504890e365e180691792007c034838d1b9e0f0eac588c3105a27d483c43a195ae034c665438d80d214946d44317860a008217cc17128f50bd61d284471f1d0a663a98ee284c70c7429d41eb88624d120a8cc0706da2fa208cc47d0bde579a034c01f00d2125c0f581410516197446088cd10d222140a8811908520dac668847d0bde535a0f8c94f0512535c3d4411982a207ac0a0811903e2098c10d863d1c0e0a0e18286d484c701a4214806903d61974466888502a20a24461886109320dac22b8cc90e6233c20f8c15100d2478c0f5415180d207ac00f849702820a2c1b886290d6a04640f8826305060a6417f821b09263aec3f28377195624fc134832522021cec0a8949e8533125c0a0828b0ca6076460f81a728ed0a0e17f865d119a22144618861118221a431486b50436253c1bb8283092611b41c082991a9211f451b42998c7a11bc4978d972c660e8435442838e22156460a4263892e0504145865d118221a431484291eca19042fe835f08a228dc68841f180d207ac00f849702820a2c1b886290d6a04640f8826316720ddc0f98caa84c72f9ca9883770ea631120f8c06903d6007c24b8141051619741b888c3115218a40f8835f18d60a0c69a41f180d2007c24b81eb02820a2c31486b50cba233444281f103ae04620f8cc150bba15620f5c11900d218a400f81eb03e2098c32086591182233484088850a620a641258bf90a5a307a14ccf650586103c14c42c399a20d4c68842998c82196446288250bfa11c466881a72609098e57b88051b2233d42078471053212641318881189a2094a1993cd02d20c5a14cc8051b22126443e90811bd222ba144c47108de33220f8c62903e2125c9da828b15b6190420786590bfa23042288869146d07c623d847d1eca1c4456d82ff025603c41cb83450b520b6c0aa41eb823201a4314801f03d60a6414481f10c8219644609081116614c417a8a9115660ea418282c306ca2a8a17ac1c717f20e1c1b28be708620f3c70187990332428461d41f195ee33d40f881c708e218a4400845c851307ac31482f90c82196446090810a620bd4144831f95660d4c561428988b618f486480e305110be63148af719ea1f9c0f885188533007c034811903d618a414c86410cb2230446188cd21022184442853105f22b442ac84570e622bd217cc2f9063e071e09581c6863f30542ac845707bd0be6ab582f597f20d4c604429983d62bdc67a82992ad6200214cc1f108e218a422e426388e218a43f3845c83d718a40f586410cb223044619081115214c413193b515222bd41418aa306b20dcc56187e515f50a0e1c3843104d20ef4a3c93b684c707ac31486410cb2230484085310436098c24782ff276a2a44236838d03e62bec1b98aa3127e054437b41f38e6a07ca131c1eb0c52190432c88cd110a4ed456885970ab107ae57b81f1050607ac6b58099194a0d641b98d39096a378204cc0f1086209a4856927f0602098c04c829927b10a0e3f3880102560f0a0f8d56b189907ae2ac8883114a447c6ea411980d2125c314801f02320504145865d118620b48db8371170214a40f881eb08b22e741bb892117a907c624b814105161974461882d236e18a435a8b750c82092c5ce83fb03e104660348629003e0a0c08c82f5179e2ebc5c68641081e11f42e542f588e60bd46f288c3119a20b4442925306690bd64028d9105f233d208cc01f00d20a0c31482f50c82196446088c3210220b429887cb063e29fc5c68353173a04ac24e83a9060a0e1c10e849123be0d941b68b8117aa10c408c94eb13b2073224ec62905060bd43208659171a0d4c5ce88c1210214c4461882d0f96194c1b28ff906da0a4c9b38bd4863f01a400f828305ea18a43208659118620b424b849c85eb2f3c6698cf4850718a417a831f0c82196446088cd210221a4442853108b212cc53f8b75173a2ebc17f84930256103c23e81a7068a)))) (q (q (ReplayFast.packedGroup 6 0x21e4093801284c30a1c2598d3b06b2329a0cec58b0339067e39a819f13bd067609781e103d6129c090821904c248745e982872ad225240ce42f992923762143cd191b660d7464242619d1a4eb41c3830d055e09a42188fb5252e3f541df879311223f8c26c883f211609842318eb30536496436d82ee84c30abc1928323111e03bc361829b02120f6c7e141eb8b161f6a0cfc30308c61cd49028269086203bc7408ee5021202e414d81ea833b12cc6eb41219ada04bc10c93b502422f4c1438d9507060672090c12110920862090cd6d025e067c143821902424ed469e8bd31ba23654731863107a60e0c5e98477188638c40d0882b210212ec19b419f8242122455d81211bc634f4a9185c6833b2ab46ec412184320e1409781e10242067c1308b4305f104861c2812f03c226a410c812f03c23e9c09081270fb6004c0ce83dd0136247c0104385870a115c2538d771aa213ac5db4457870a115c253812f1a8e103c32b4457825e106c253838503c20be622382f8870b162c6da85a9094e04bc0f08b43070a517c6028b710c1630da1c2c12f03c22d0c32b8457070a16f232bcba31aca3404305c47f1291115e09781e1168616f4318891908ae11fc5568d308b7b2f441b08b988b5304bc0f08b43094e12042d4860b178d16a624085a9179616f46b245a9890225245e942f983c2064417c8f752a1e2e8a2c9c46308ce10e41fb422d845a05a429dc20d041202b42f645258e6a277c055843f0b52278a130cfa7024e098400983dc8783193447185e286433b7c190809701350c860728edf11c60a9c292809a83031f1487f83bf07820c840c0849d0042025c094c12902a904be2bf858b0b2600e410c812f1bc614eca02843d217a34f4252844f0b8d14ee10c853b019a4ed45e98d951ada0e0c20584ff1bb114ee10c8de30a761b3c21e8d3d094a211c2e3c35d195114ee6ca8d6d08160e0c10c8d6d1bc64ed45e985851b861bb46ec853b0b574fa446445938072164c94c8db48b2715fc24b8592894f4ed410c43d98fae589a1ebc2090156528a1c2cdc90832373217cc1912a363dd210cc58b0432378a011c42f070e57343808de70db6008a143c40907b108f60bd8791278e3e2210cc5c7043208f41e98cd8847b08f41e98218847b086412585c706ae346210cccf9047a0f5c10c9417050d08f667c8c4304320f5c11e9285050d08f61c2821907ae36546b6823d01e62f4c4278dd8847b374438f80011ba235b423a8b5d1b2a0684a8f823d17a618c417c423d9ba235b46ca838316ba1024245943328da05a4475918d1bb211b472c862d0f2208f21ecc4231a8d0f5e1ab8d3c870b0864a91828786d232a210cc5c71b69056631681a1090a457c0f682870c022084411879b0f3a420410c88a9047616ac088811302b2129a143c62d034212148af81ed0c0220844118829210221a410c88a9120608ec1eb83d90b561e3c0888113070a0a1c25346158c46167c11a45c78b8e15fc6e8460b92923722302cf8927a614ea2f7c7ab0da236522e9c15702f200b22e5c2a12435002e0b7800a867b11b419e84008b8f125c3ed8535025e07841e642818c7a217c14045bd8c6224622ddc43313be09a47408e39060206222d4ce5706061e4c4f6455d824602842ae45938b1604ba08fc11f0156062410444fb886613ea097c12f1ba1009e17f8026819703c437a87270376032a091cab1279a118c0da81bb04ae026c091456b8f8a3b7227ac7db09e915769e6812d036a06ec04d815484ef0a6c13b43e59dbe0f9213bc43904d20e1c9db83bd0f26060413b45578bda0842097c12f1b69153e3cf8415035e364c45c85568a7711dca7b452785ee149c17644ff88ee4e2c3c894ca872f4e2c41a8f88804f4e1c0138493025606d40dd8397013613fa298c293036e1bdc21c853a89f70e1c9a3412f9bc600e427d8531276a2f4c318812e8a77049c09094e1004104be9da8bd3109204bc6ca951108223b841b980cd09fe32a2298c3611a7914b63778fff0b0a1c1a1f2c2ff07c9149e36f949a8a4b04a4aa345198bda083227dc4fb1bc513fe055815489f70db467c41898302062401044f5a86a4d3470f43e592620f92275c84f1b5512ee302823e896b09a421f928089670dcc1b08c66893b0c04091445d8822052a227c46308c210fc9dd42fda15e23f210cc5270e861c7417e821887eb10441fa44198b3a1882206cf89106a4e321d5c4b91e8d05768b682ff091611b4864946d286605741d588ef11690c6618c840d21e10c6658784191659016e1828e0680732d742c38b5d00722d7c2c48217063100e601c8b5f00b62d121f3c6312b7d016e1b68b1e80732d7c01c8b4506ee29ba01ccb5f27862d4401c858100b50b2e2ed85df0b3e23c4a4e427b8762532202dc05b0b120f0a02dc589169219a417f825104f6016ca3e931d07f6586202dc2ff06461a2412883fb2c3202ec16583e705d20b9402d427b82c20bfc1288635089e51f498e961909d2192441e85630ab6159424786230692167c907888f0fa647bc13d80650f2d113e17f8251216e0c8c35187c50dfe0bfc22e883d0ac61594247844f2415117617f84c5017642b4227856b14ba262222cc73b00c9113e1349531088e1c221fdc7570dd246ba1eec2ff091e537a01cc6350fa200e432485890cd619bc3fb85811656) (q (ReplayFast.packedGroup 6 0x71e0d781c682a32ffc6038c03285a2d943158de5118620b483c95bf06e605a40668bd9096a0542199c1190666302219bc433038a1e941fe86e90bbd0cce69f811f066e50b43218d250cb2233444288c3105a230484085b303c20ccc68e944120ee0dcc02f8b9d20f256fc348816902ae033401a80c1036612d440c89910fc10cce32183331a2a2e440b58cae866f194c3418d3f1a3a0cce1b68cbc8617265c9ee41bb83761a4412c42f9a956034208fc11f1a0909ee01a802c837706ec6834219835e560208fc119023e2cac13d82190afa0be410c42458346091217ccc0905f20c0400b937704c10c0632181fe85f341ec3bd4287821612241c3871512ae585418587a30baa51fc8c787171461047e08f857f043109665c1836d173506ee687836d1959047e08f857d043106362da8002823f098c32980170319046608f81190376347470c822b9cbe09820f7c627172906ee08c811f03760f4c68e41bb823e34140dd811f04322cac0f7907b0cba1c3c46188a9173a18ac69a86ad28cd07be0f7822b154a2bdc8558a731bca230c4168bbf157907be11581ef0cba230c4168b9d289a32f2115cac3002e08ac44e8cbc845709645ce41ff973a2b0ca258cbc83df07bc14382608377047c08c8d1c823f047c1e981fe823f08ac00b81bb023e1c3c72f87ab00061e7c6a4422b8456047c56842498f120e4a115c1ff023e06ec70c84a9091a128c3a38ba70c82512c66441ff823e04646aa41bb823e06ec0ff870f166a2e9c068865d0c56230c45490b30f1a519c6b341ff966a41ec06841bb823e06ec5688cc9113a2e9a0ddc11f023206ec2548ac6837712a408f81bb02320d8c6a941bb823e046459a80d129563552091d18d117a092208fc119037608ac1e9811f0ca635ecab893cd0f5636c43cf858b0fb636dc83681ff024615b214dd23b0f7908ae0dd8119053608aa146c79f15b508ae573822b06c636da115cae706020a34387862b2b162304461882d0666322411582f91af508ae3cf822a8667088c21f82690afa1cd476a917a845721a411183d508a208ac2be95c686030a3444e8cdc85f31244a2b843314350a36146829b891a42f2146d42d177506ee08c81bb051a0f4c5a280d101e62eea146c1bb02320a34246829b03ce2c0a14dc28d01a252ac14d8a7f06c62f5214dd0ab01a10a365a2865301a215f4341826282eb09640ba4287891a10bc5eb945084b318ec11984f721b506ee0dd811904b209ee2bf80d084b30f4c5a241bb823206ec0688a6f168a09643eb963106b62c6212cc0d114de0d8c5af41bb8afa05640dd870f0e922bda0ddc62b1bca230c41681bb08f251341148a6f02e62bd20ddc1591bca230c4168651043a09641b18b5f1bb606ec67d4259956629bc57a81bb88d613f20acc01702b233ec1b18ab282b3056444e8a6e82b3227457a8c51177d04660ac81191a0905660ac811904f505662c58158801304b432893cd036a06ec14680090666096213dc3611add032e9d8937b2abe05fc30980ca8233056408c857f0432047cab882618f56000c688879f1a7104660ac84970ca6162c3ed8119023e55c43d5800304c237846c884111faa10fc2968ca484c31e7c1b08d96837b373c3cf8d88823f12441c39457086606f4972845b023d046608c857f04c1046613d93b50afa0464581801f276a046423f8b590c820f2420883df033e2cea13dc57d0232135a130c0d109f1048e558812308c24642126c36119f5059e0688b5082b3059c682815902ce2b0a0acc16720521c3c126942d092e194c0ac854d2b16230c4168b9d236e34b2126d029092e194c0ac821981a22caa0f5d449236d063e2be80d082cf0d7c568835f031e0c7c0b3819d86c22bea0b3c497002e50b42be873502ce0a2c320901308fe067423983590bfa100c76a917b04d255f20ced42d14fd063e1af84970ca6063c0ce815901a20f0c536419d892e098a0c7c57d01a229ba0b3c74f0769056631c873f0afa4942097c62b0257189c5e6412784d20ef49db81690f1a56a2092d09510de53b2090c1af294a3ae2084c011001a077a05cc0510995026e2bf82190242056410e80b905fe12bc09584931caa3aec34a8345220203bc04d86e3052a01e4447850b04f6183c3e940b982b20f4c05c821902b24ed4090812f03c248740f5819d0e6a58fc9d283b10c22183c0e68125089604240c7812708c60c9c07280df02ce181a093c21d08da049c18080de831f063c6ca412782ce1bd41264109a66e0424add8324824b07341d48301024e04920e6c0ef1d4d049618084910c1e18440e68a0d024a0932093c491266e0cac07781cd024d067605c8260831f07843d58b4f0be240ea093c3870772063c977812707ed02e6090821902b24ed409781e10172427c0ce8e6317a60be46da40b984d208741c38491075210c489593b701720a6c4e09259202a0bba0cecd19173234c4760894882b3048410c828702b20bfc8b6848b109505660908287066e58c40ce812f03c20efc0ce8219276a04bc2c58158866f086414393b5033a048409781e1066e0e141dfd3d1288d0e163eb81599b2a310c5e98de31a7a29346e88dd902e6056219bd3b504d210ec42383c501de0c0c1c4818e860710ec9dd846320f90a1e09781e103d60f320cec1210432004c9bb819c824f006494a40139f4e) (ReplayFast.packedGroup 6 0xa1e16882d51f9509661b58c56848b0114acc422d8b661eac8bf800283ff0c5c9ac41cd88f218ac114419f886253aa0c7c63d22823a0a0c0c3290bb5045e17f89ba81330e54125809181324ddc04880810b6604640ec8b0b0b66194c2f88f93035e2cea050c8371cd502460408099019e04640508307022e122404886270c5618941198bcc822f02841838627048a3632050c0d129560344050827b2b162dd4461882d115230ec5df94670d5a2fe2050c0d120f61dba04cc0cf0102028408b818102322c2c04c862716a9026623f8a9b2b2629bc0d78b3b06a60d6458f8b190132067a0c0cb45022f063c050c0810b66074a048c169090e19042d98307034617ec8af8cb508061e64977837f22050206030811707b2045c0308031295601a60688b5880c3045c018806100d21c3c21e84a5217a194c2278de1194a161437787070bda3fb2034c0690e1e15fc0ff4061823200c461f806100d250b43218bcf02d633d2034c53500d1018608c80cf022e00c461f80611b9e33d42438643010218ac54d8af701421962040c081179d018608c80cf022e00c40308c3e810303cc03e406183fe33d4030862b010210bc2ec8b58810311e4243862b0c862d6432c95932b2e230c0cc8d91105a12241c383f712ae08a4373921b0d19018603080f3179d01863a388de8063045c04880610a6a0f640184061819e08b408b80910a6a00c421e8061002e4a6485e84a508c2118c2278181039a0c8419340618a6a00c4a16806117aa314470a8cfa80c314d4018942d04b218a42438643087a243475788c11186231c0859081105a21dc11f81990b0a0a1c1ab8cf119c60fbc040820902d20184113428786ae2e3212cc6290f8d08b608b8091019e046429a8031087a1dbc85e84a5089e31141ae8be68123045c04883d90122033c116857f1ba615fc3e481ef07190286461882d1182420423c923704520334050422d84b20244067942d025e08b454d8afa845b2a6c00b878a81230964116809082b3121c0978eae8123045c0678333070a189c54d809102b229fa048c01f0c72086c00b848715363abcac98199050e02421c2caf50603190c41b8eec84b3046412c83010afe30d2180cc35002e4aa41804259819e046412c83338afa007a12cc22d04b10c065fc8a91113a2dd212cc0170edd045e08b828b060205e40678259066601a41c2852506b232921c2c35319e901a60348b588667045c6d84259822e0a2c1808179019e04646188da503fe0964673852506b2325212cc259178a07fc0f08a33023e371a12cd42d03ff03445a6411783fe033c0bc811704b218a454d858b2b81045e08b80cf060205e42c5835f15e1045e18081ff02f20ccc7688da9022e09662c5870e822f190c32c88c3105a045a0ffc119019e05e40ff858b04b10ccea16801e8617189c2f043038ca615e4a5a43018afa05e212cc01704b109ee315862716d909661a98bf883df10fc05582691cae265c293417982f23784067817906c236c20d6c70720a105e612c80cf035a07bc0bc827b090e190c2bf801f17865104ac986590222044c4618585105a0c041e495bf20f200d40ab841103c206cc40c8a550fc10c061a98b8b06b22dfc134843f015637c418582f684f70d84067427784d202ac6f88e3904ed05e60678259035a07bc2bf827a81b7036c0bc822684f727ac32186591186194c6d78585105a1f6c6d481170b1e368212cc119019e14240ffc119185507be0ff81ef01e637cc0688b5706c22d020ffc1ff1b620d841a98cf2845b15fc00f41ef9be607ba0ffd42d03df03cc00f41bb97de22745b441ad8516005c131411f890218ac321911f28820f24ac988c300be1044416800a819f025468240a182d2028204ac11f0232033c04a41518312084a067cc0907b2033c94c8260824f486c96d87d2819f50b406786430cb223143f688c1210210f40938b9d02a24a6485e84a508c211ec181823f1a7e344463586ef082a20541e887bc82a3190c32c88c3105a2304840843d197a11e470a9237045234b40668169014212146888387038a0f5a050c43d047e09040cc810b04120f5c04b80a108ce499c8214095812a0464604811f02a250b406741519a3a1204321811f0cb22334442942d02a206ec39a8d110b7606b20ddc6430cb2230c4168301173a32f470a85911a5906b65ce81ad18d505463488b9c824f190c00b81fe819f18ac0f7400b88f248dc0678229006a002a04ac119023e0ccc0a88d3f023e0e14a1686431a3a1204116854d0cb20fcc46188cd105a221404a81bb035e50b42a68659118620b41b9812720f256fc0b480cd096a31aa093cb8f16ee0e1c2198127172906ee5cb81bb20f21a4421f826902d24a5c68540958c8650b4116854d0cb20db4461882d07e651040a08393012a09644d581ab13c209ec1f3422d8a6a169404a41bb972e31940d6c42707910256a168393037650b41c986530866096431584731bca51041f988c306da06640d681ab105a26ac1169079006a025406087dc837706ec43e8883210222947358de5171d0e4e1b68cb6870b047c14583851a362b0424089ef17360e4cac981af1b2e0dc41b5838718d212c465d43938c4e34ca1c2c11f1a3a0a2ca16826306e60e141c38433072627bc55e812715290e4e1bb8a72870b0e144f783f515690e165ca899d171d))) (q (ReplayFast.packedGroup 6 0x4642bf8daf19e236346e5847d080a052a0acc24b023204aca6c882d10fe230c2bf8159249e0464313827b049a5844848427ba8be046449782c2849b24bc6858353199904ae1e9824b0255090606e8383081613fa0acc3d302b255c46d84159801636a466e840d1aa904de3cf8bae82572e345dd83531739047e20594ec81b30e0c20586048193153c5c040238c860da432a8b811182548c4598d93175d002e1ca800b0232008c0648013285a2dd2011c39500160324009942d0046025406c8353177503660648013285a2e32011c3950016025424380c90102004ca16843d023e0f6406c838726da548c011856b02560e540408095090e03642d986532b2606644ab890717aa04dc3ae40d981b2049eac981af175d047e1ca800b002650b404a811f2026043c0ac411f872a002c04a80c9002650b454d8a7e81b317ec31381c7175503261ca800b0232032404a80d906a630ac1ca800b0232032406c809500260f643b540d9872a002c08c8bf881930e5400980d90c56002c0408de5118620b4a1281690ca616cc0648095090e564c0cc811f06a6088c2bf9026823f10f429d40d98192162c1ca8013001602042d980d9012a121c315959303323abc085811f024d04de2c285ec81b722cc320859d0b6e18ac06d87e10fea21c44498136833f12e4116413786ba4da421683ef0535049e1268cdc823f10cc1c3936d12ae5854a9189070dce26dc2b5812681b30e540058081012a121c3159593035e3342064c62b04460e540058081023203641ca800b012a0324ae0862b1535032608f80c9072a002c04a8487002610cc31580810b66562cac988c3033220b4b0a8957284a1b9c0b4921b27ad047e1ca800b012a18ac08aca9b156503263158223072a002c0408119012a032406cc3071bc9032631582230c82036405080c881b3121c54d9593035e2a9a064cadb28962eba060c43f070e06dc09b934b23c2008202fd5af041100d610c8d7a80670e1c701400b802650b4125800b17f2002c5c6800b019211cc321862b0cb2233444294970806230c41690792b7e00d4a2080c11182420483b815702d2066402f801303c200cc06c85b30506334206cc1b3103227143f040c98016004ca028cdc8017002c08f80c90496002c13d80d9049615f40cf8115189a1964461882d1c2a30d208ac01308660544a308793070e51d494b934b091e07141f181150239067e3888c1f08ba30d206cc01301b230aa08fc24b16e90326064824b00160db462240c98016092c00994051855002e0648bcd0016032408f848108e2190c313911f288217f4ac988c306d60d940858199105a29fc2c8840317022f2420894eb0669047e00980d91775032600580c9023e27bc31586430cb2230c4168e1515ea16446e5411f8192002c4f7848108f218ac321801303c21964a2085fd2b26230c1b2810b0806066441694251c2a05a4208819f023e16cc1208283870e123ca30839b0b960fda120cadb0b2236220cfc9a5033e2812064c00b0c56004c06c864328961964461882d0191036621e828281932b9c2c890268017002c06480d882df29fc2c28bc081b30c845e640c980160db4315848108e2190ca2085fd2b260d940858199005b32ac208819f1b2d002e0058013280a2eea005c00b002650146d7400b8016004ca028db6801718ac3218659118222cc0099405001600b46bd84331b620c2c1b48c88805b190c315865911824204a2584851cd60902005c013280a18ac3218659118620b4a128169118a1fb419681e10b6600b4005847b1af60c5c499946119121e643c680c88017190c3158659118620b4757959300be2884005402d8c56190c32c88c3105a50940b7923701b2512c2428eaf2b26288401643218c4e120423886430cb251042fe9593119a0db41b2810b080606644428b7f29d6579c6cb424191824204321823f048218ac461882d284a05bc91b80d9065a285c016431785265752185c387079e0c2c7014307918620b41834303809a4f2a141c7d7299d05461c3934b031204de1108282826304c409b8150845b189c927859d248907cea4287ce83a70db41b48a98813303541d0401383a60e5404880830026074c1ca80910106000417f89510605020e0e98017072a024404188790ca617c473d408383a61c3c116800181a2074c1ca809105fe026432980012746005c17f8737064a43e404183b7077617c40f94001800203420e9c317003e026462680d107d20e5404881d3168a196446088cd210222145858b59163e1204a2095931cd611c408581991676525c0cf83de83a70e5404894c103a50c5e2be81d286170664345430796ea2a44a1f8bf883a7000400f81d326ee00040688303803e07661168b58815318acadc40018afe000203ac4850615000632980010fb60c0a000d3770002194c2f88ff7072a024494280010e8e02640ec86530be23e4c11681a3034e289454340018ca618e41838395012202648b69377250a0004764920f00ea193429585790982495a000c39501224a1418380010ca615e409d85f701761c1c0548fed1fe23bfc3b08aa080030e54048833f250a45b424587570eaa1ffc38d87390002138411a4307a6ee0e540489285060e0d24907947e860f0e540488639060e014c38d8739000219342958614860f0e5404887950f2608d216ad4d31185) (q (ReplayFast.packedGroup 6 0xd5c1b4823d9802505c5f1422f807a04ac1179373072e2dca117c6410c520da432a88c3118a20b43f6938d023e2d84a918b66815b304c1ab80cf06d2505c5ed405f807a017ca19816901e604ac056822f1b9e03cc6e580f30c4e1e4409296431162219c1d38d892a46325a117c0f3186902b600580f31ac5017e01e800b00be02b40ac89d1045e10dca918dcb193e18e4210825d10ca3ea2117c62b0c861964460886913a237540e6d0951b1905662bf8bc8815b017c01e812b16ea02b4a918c3b187e1e440bd8f891162219c1d38be6815b04ac61d812b0159036623a80d9047a09745ee40ad987e036460f405f807a04ac0058c150c862e9c3158659118620b40e6816900be10dc0ac405f8ca645b406784872b26017c0cc80ad0a3105660058d6b01c702846a4403d81c63374117800b02560564071827b007a3b44199943d0b061964461831f1b5e035c6aa8791254612e46d0432d89724a8a18fc8a9158e2b8456e879109724d8c3ba92a2845f00f4071827b0256308c3218da3223e230c45481590c7a00f40718da3001635343c88ed128664324703816902fe031c117427b867e038c01e8ed102b204ac0058281286643240b480cd07160c7c03f827b0c86196446188611b5e00746a584750f220e9c63f8e391ae2350c852431f82b200f419f80e31da204ac005831f0cb2230c45483330b2a50cc0b4832d1a963674b218d9a867f0564071803d0256002c6118d4d1b46190c23a8791223e230c1409433219221840b4838b074e320471c90a71ae508be11785ac866b1e4421086f10b560e9a092c79108160492196d433219205a4066801d1b5d0c7e3208643184d09ee612801d184103f601a8db081c7038c18f86430c5209ec19640e3863e038c01e80fc865b038c14d40fd801603f46608ce50c4e0a0a18fc0e3060f04ac5fc40e3860e0cb431480e300160c7c1b58ad0860f038c183424f838a424a071c159065a18a41278471007a002c140943328da43240b480cd01c60e2c47183350c86120403f8f9b0902190c3148471067e51042fe810b06ca0d4c201841118e6033ca758d44867f1204321862908e200742fe83651a8638e4638433582b250cc864824f019a05a4196803d025601fc61d82e1803a30b203fd43321920e2c04b946d01c6238c0bf86990bd2242c2ca88ad09c6148c841854b05c201fa00ec62909720cd446186550c06180400e433590ea22a4a044333807a0564005865309e90cb601e832d001611c46b188f905050cb601e812b18690ca63208f9a863f11c4141c4810505093e1b5831f0256002c1278a90863f002c01e88f90256056418f8c4d0ca613d4a1990c90716025c23884810ca6564c2fe8199080616542ab431f989a244432c88c3115250cc0b48c3f062f3054b218c3a807b00f466e857d007a36dc1b78316832710e40c94317807a15fc573403d807a0c5c2bf81590afa18ec10d86530fb650d470f873900160c7c14583218a560ab218fd24f19e10c5e01e812b119a22145fc803d0902002ca538cc8807b0dac18b857f001600f457a8643223d093e1458af5249e00f646688850902529c568402f807a093c01784b6862f15fc183c12b06d62a42117c59b0b3a08bc326828a858727446d741bb890e34720acc3070c560b0c095800b02b22fbc65f86430cb6230c41694d919ad056618382c302b206ec321944b00162b1c4e88ae083770b0c095815903762a22183cbbb05870c1c16189ef0256002c1b58beb13a22fca161c1590586190c183862b00162b4413dc27b0cb50b0e183815905850c1e294830686170ddc5ea430782b229fa161c12b00162a144e88a8c8537002c66442838c863e6a13dc481125509ce22a94d884af04ac13d825682b304ac005857f1786056413982c30c861964461882d050509ce0ac857f178604ac1398b6885070a0c66b94d9197d0a0e70a81cd1b4605ec6a642738c861964461882d00161b4a0acc58b0afe2f0c14186430902510432c9593119a2214a538bc30cb2230c4168141001609cc0ac90792b7e330c4d88cc706c2174a141c12b060e0a0c14d865c860f002c609836d17d50b0e60589d118490a6e461882d29b230e41b68bf2850704ac5b9812b06da2d8a13dc12b16ea274461d427380162e941b68b8484af002c60a4253832a087c91f424d89b6196a0dace5f15b506163a58af082b30db470a8d60811f023c249821d286618f4129817f1c0e0c14236933d0ed223aa008c011030a18fc118412b8256056412695cf28aa432431e8e07018e50cc0bf946d043a002c3298651095209548a0818f09ea1ddc70f408fa88a023c0da87c304ad023e249808f0c19093619c812a833722a4b214159801204aa08fc791023d04ae0ac812b1c32092c1268dae8257066c0ac812b1baa33c4320944a849b33c41a98d34825705640958af483372f340acc12b02b209ec005824d105a230c927824b033609cc70c8d1d25822b9a139c28b0e8e4db20cdc00b049a20b4461924f0506189c0cd8e1904e5066e23b8cf51a721d1c57b8d9105f63a3c1c1848303350a0e6aa8e191ad509ee095824b23c60c7a126d4d915a237fc66441599cbe05641268e19177509363288159179e2eec927848d118215144598199026e38ea0acc24b092e04ac5c38a7e829710e4a13412baad604ac125815907a6) (ReplayFast.packedGroup 6 0x1fe1c18407024100f600e93b517aa025c321807f0252243446287ed003a00f49da929902822ebc205816f0dda23245e6407f8192007401e807f0c86032ca0b9299276a0382094c01d0afe4ed45e440c98192025a077c5a103a90326067801d007a4ed494c8ba7175e02040f780c9179903865e68baf17021e4488f89011be9032e00e9405276a2e9a04bc01d276a15745ba407fa76a0f4c5ba403d807a0074078823102fe557c52280e10252008201ecbbb17aa00f404b807f003a190c23782ff12a22f244868fad1199025e04b8b74807b2f545d3803d0c86056448680cb019e2304840801d010239ac5d7835904ee2e02065cba7003a03bc07080cb087e24c4134818920860ef2065c373170100f600e803d16e9025e00e80cb004e025a04cc1410131048624281208373478c19d416b83c20be20b2c62f28cd049e3ab8378822f12040dd40ef81de045a018c5b30061045610f83dc81d3033c680400183c20002048c395012102061ca808081cb05941244095872a0252070c0e5093903460f080d080ef189c03b40d9843a2552057c21b01c1025e5dd807f86c22e7201ec0270231008e5e48839173900760118cf1003a01fc04b8627004600f400587d72956036410d9433219254fc9ca94351c3e4db41d994b9251e0a94236847b29e22acc54d8fc30006130cac9407f804633ec074801d012e008c3c886430c4e00f40579417223e238462c401d81b24324066943302d203a4079802319da00740b58ce300fe33d2074c02305350366011829b13a2008c5c6405f88ee017a057c1151979025e183802381d2036401e80af012e008c095800b05021f5ca55953f2982573c61d8fb51ec6043c067825d18c503a606c803d012e0d540748d33282e0d9c64e40e9807a025c06c83551a6a505c1b48c9e815f04ac04b8c3b01b2190c05740d98046025c57a40afa8962f32056c64d0301025e04b8583012e189c011803d0256002c0568127050250cc0b480d9015e31143218791223e230c454964300fa17a47fb8fab1fe61f141898fee81b335bc3138c151536033ca0b836918ed02be1b780ad80462bec01180ad06ae2b0a056c00b007a008c06c8ad1282e50cc0b487910b8a2a8a04bc12b01d202b401e80970046002c14090c903721f5ca9f94ab298250d470f936d1f6a52e4397945b054a1c140578c90837350cc0b48627185a190c88f88c310c206e43c883a715363244a0b8d2283730dbc6ac416b8c4e19040cd40e9815a00f404b86270046002ca1990c902d2033400e81b915360d9c074953f2956530463040e98c4e190c32a88c311522a6ca198169219205fca3681cb0f22428c03e86270c86195446188a92466166c3c888c50fda2a6c066801d039a505c69f8d2d0dda03a40b580f8839b0d9c1b78caa83970d9c067941718ed06e601e8097286605a486480cd003a04ac00581b92a7e52ac607833517c106e6056812b0395066e0cd9138815b008c0568aea82d71ee43cc84e7078102b601e8097004604ac0059433219205a4066801d015a54fca558acb066a2a72056ca9115a2190ca1981690c4e195446188c511521fb419a964315ee2bec3c8943302d24324066801d0dda23243dc840308161e64578943302fe432407c81b9154650dc56d40978046025c005812b015a27445e04097807a189c011812b024e1f5ca558105039a025c3f8816b0c4e190c32a88c30fe2002c5d38bc90f22035c196416bab220eac5b54097807a52ac095800b012e11d40b5805f14fd0736a5587d704ea131a02fc62702f6017a0b5ca712b1e2a2c0bd801c824f036431387f106de2f5206cc0230256002c06c4097812e29d206cc6270cee1964461882d15a2536453f40ad97422b24ae48c0c812f2a140b58aca80bf190c16a8658804700f4095800b004652aca6087d7253212949c4937f024e025c02f80ad02d62e741a88b80815b4fd45bd89d11925017e02f8c34812f358c1178c14804702b4321803d0046002c06c80f3050250cc8648169019a01fc0e6809711f2095c13d8ddb003a371213dc655118621d438f83690a82327c25c8c9084af372c6de8335192d025e86494330716025c22082ed05ee0a740e441cd81e6359c6b1801d1ab5036606c81cd17aa09064e88dda839b02b401e81cd02d60da45c0941706ae2e720e6c0d902b227442bf8dca81b302b4005822f0afe358a056c03d004604ac005825701e650cc8648c1502d2033403f8c3505c230e41a080ac80bf2dd461d8241183d008e02f803d0256008ca6087d715764a64252938908f6100c06c8127a86608147fb40d98c52002c0e680d902d6049c5e740d9987630fc06c8b74839b033c0e6822f82d62e9a0e6c35117b5008e01e805f0256002c0119433219231340b480cd045e09ec0e68de1007a50cc0b486291bb61e4409296431b2e22c4a918867074e32aa0e6c6290e3e0da41ab86551006230c43688751152150c30481cd24663264a0b8d2e839b590c0e69523193d09ee6b7862906d2195446088b31ad631dc6b39523047b364c6a4422fa1920334a198169189a305462280ad8c521c7c1b483570caa230c43a88a90a861824919823c804700f402f80ad02d62f3c0b58bd502d618a40118bcc82d7190c0b540ad807a017c095800b015a08bc61e83571806505c1b48be4845f00f4095822f1872))))) (q (q (q (ReplayFast.packedGroup 6 0x8c068907b06f5017e003805f01020f4c003811914fe274457a408180be008c06890ab000d017e01180070232017c0978081004615fc068408194fe1e14573405f804603440798023000e0464573847f29ca1562011c02300be02045818007023227445aa40818102001c013801d002e08743288889032d02064e4801c80d32bd420c8a7e80bf001c08c802300be01865e18061003e2c0c5a88a6f02f2093202fc061003a1c3c5e1801f000e017c72f800700c20074387801f02321eacac58003118604dc416847712b206f202fce5f0a1d00f6320812f00c2007c3d586590006230c09b882d08ee256401e40318c8201845dd8daf2b8e05ec054402380be001c07983390062008a02fc061000e008c0ec803186be29ba011c023005b12340f3402383b22d12003c0db0046001c60440238062001c0168023161605ac5fc8353185500c600e80238e1e008c003802d15222dd40188c3529560d7c61540318e6a18ac320835f01aa196c61588c30fae1f3461d878d254612e42c18c2c8047001c0118b0b01a20244016816b185641ec2ee82890a05008e0038c3b003a1c3c011924f119a221400e8007005a14f4615837101922f9c0f78c1480472a44003c02d0afa00c400380690102033c011805f1a6902065e18a9a80d3001c0168069019e2af402f8a7280d32f0c243801d0e6a1c3c57a8a7f00be564c56881af15b616ec551835915ce1f5c9b64007800e00c60688b51165620e453740078c7a00b400e853d0d521e3400f807d0c8623e40038a9b0335001e32188f9003e1964466888500fa045cac981ab1d5e088c0688af515e22b9c4948ac3045a569c0648111097a001c409817c805b00b462280690e1e00c40168749181101a6018809500d200b43208c3b182a493c2ce88c304e622a45ba81d511362c2a034c081037601a2089ce6116e9020601680311222007c626865b118620b44548081012b0d8c04a4081982a244461a8e6116ea4bc418b4031952200b61138095010200b401891f9210223049278dda80632bec016c227012a0c0404a8487072a00c40408af50c4e564c0cc81af15b600b4005865321661a0c3c996152646255a016caf10102189c04a84872b2606bc56d81ab03323abc0888113249e23143f688c710ee230c41688c1125200040098395285a29fc1b08ae7005a255a113c23f044e08bc69a80cf0c86189c32d88c5104a0924387801d165605dc211927b0af2348a124c0cf0c86189c32d88c3105a53645ce907b019e00740708b2a8483088409f423f8602089e561822f15a2089c57b870f0c9a14ac00e8a6f0c722bd4321911f00be230c53f88a9043608c6311859b1135089e243822714de4f6c3138af4844f007483d8226845f08bc118801f019e190c6968d39121a230c4168e61173a18f40cdc0cf0466066c69a423191f22a6a117c01f15ee190c568821f044f29fc02f8af4843f18f41198af5033705a40cd41efa41a12c20ecc53f0039075683d801c839b3dd47bd8ec7088d066e313819a803f007c00b801c839742c400141bb8e1e00720d6c64d0595020e0418a62833f1b7c1fe418989464e24231953482f319045ac4011a8aa1a140df801082df50fca6c8cf082cf0bec9c7415991c6506c01041558f3e35ea090cfbf177625345ba40e18c82447c31387912486550206dc57f00c1032e0798061804e007c0688b5900c2034401380cb02ce18a410c8b3a8197162c06580d1004e2d7c0708849004e036c034c01f00d1036e013806101a20484314821901b62cea090c02702cd036e2c580cb01a2009c314958b118620b45af80db01c32c7c1b495231631036e01380d101222cd49da8b0329b22d52055c4810155032e01380d1168a009c068806100262cd42378b510c520a0a055c46f0651018601380d11616009c00f80d12ad6076201ed4d91b95009e2c28026805b1e6406d4027807a00b40308027280a02aa013c01d00c2009c016858b007a36846168481019614c44c684111b01032e6e2837319210186016803d00c24a646c083d3185a028404080ab8196356a030c02d0b16368469183611b8900b62c5803d003a018417f802d22da501424594170e0e254400e82ff04a205bc3768fed1fb6081c41e8536805b162c32987db003a0184013803d044600b437680ab0cba230446188cd210220b444280e102421a447358db105fe25441288da90da636bc1f284b9035904863158d7b090256fc83c8373294e03340b48c7d096a3522070c06110920072055c01d004e00f4615865d119a22141b9869117ce14c460f402d8c5636dc62294410c861204ac9810b0792066420e8427005a35ba030c03d0b16038494c812102b218ac0bc86ed0cba23044619081105a018432184871d5e08fc0858199015605540668227108205a4104843d08820d7463b40ab81563aac383832f1f75018660f8189182a018401885ae8313213c61d4179807a31146cb80a1010205be1208d6e82b3033c094c9d11a6904861e980e18b16007432987db132a00f431582230cba230c46388cd105a1fbc44280e1024234746db8da91856045c75783310e361f343c686d31b5e0b0c0cf8178824300f4315801d08e6177406484992b7e41e4067842706c203340b48cab096a35ba070c55d0039032e4e88dbe81931774a53403d8b1600f204bc4330551) (q (ReplayFast.packedGroup 6 0x11f44b7401f80c2125c000812f003e1c3c145945f0d0e020441688c30cb2190c33b836b17f1007e03084970002194c00f8191007a2f3458181770242106c0e6403d9f7e00f200fc001025e190432c88c3105a018400f8007003a0bfc39f806920fe2102034c01d132a000409786410cb22334442800722c21c644cd8b7480c3314400f806900c2008c387800101022f345818baf171a19744618861068d0186000812f0c82015432c88c111862314840882d0fda39ac36980c900c2001c00e82ff21661cfca64811f217e30ea034cc51003e01a438780010da652ac03a80818e1e008c000812f28de05bc53740758002152453f40698002001c2d980c900620186581803d88322d52018c01d05fe42cc39f945b2992019490d86d70f2d007e0008bc301a2001c030801d004619040348659119a221401e8031125e015400f85b12c66012c1b891770dee01d202ac001175e10646c6401f80020344030802300d22f0c3208659118620b40188055003e41d4003407580022e0420c8c9e80ab27bc185403d800203440308023253200f200fc113186900060658081003e000402a800701a201d44bb808301fe0dac66440ff80ea007c02a800102d63552041c055003e0004568407580aa007c000808300e902be295918881072b441bb8d6e80eb015400f800101a2001c5688c151aaa35bc6b3864308a60a0403a911f1a92020c048c37518ed020e46090810c86007c06880af000d015600f809100a901de1b58cfa80bf0ddc1b68ab280ab032c041801f00be01dc070800701a2000402a40e1988a0ddc548405583a20152041c05f003e01f4070808281fb2a8c1bb8caa81c700040f88ada8107376c1bb8af480ef017c00f841b08de5394a4b40558c9e124c31d821b0a5615e448481270982188c02a81cf020e4cf407c859f22c61adc08e405f80be01dc0b5801e80ef007c02f80d1000e25dc66e865d1186218403b8d7b068e36ba03bc01f00be034421190f90f1a197446287ed0f761e64003897719ba038c003848f0cba231441288c310c211d400f943302d20d9c1d181ed19120e0442b405f81c6020c03b80070282007c068845301fa01f402f80ff183e2fe432e88c310c20d1c61d40ff8cba007c068863b0436230446190811152267c295864d0462363207ec01f0cba231441280ff034e0fc407e8dda81ff03846c64077828203fc03e805f003e000400380d108a60a040888c450c8619744609081015e32ac03b8dda8223050407f807d00be007c00380d108a6137c321801f0002001c0688453050219744609081015e19744628825003e03442118375193e05dc93d8579192103fe00f80fd01c2376a07ec01f000e034422980fd06de33c207ec0e1003d020e00f808301a1038e00f80d101c616440b58ae681c7007c06880f301c6007c5738adb081203f457b805f093e2a4207ec01f01a218ec0d3865d118a20942ba40e381c6032c5738af701fa017c54840fd81c6007c0008ae715f61c3c55982810c86007c06880070cba230484080af06d22a8a071c0cb003e038457a40838ca6228200fc083003e2c2c040c24b000d007e00f80830102001c2298b1f01c60dac5a240e38102020c003801f08a62c7ca55836f16bd02bea55848b086a0a4c17682ef07da1c4c28f90c2803f020c0408141003e01f45a886290c86196c46090811cd62cec0098007015e2c7c1b58b4506de2d7c3eb94fb06ce2c62057c1152a5102ae10d86d48107020c003801d0c3202ac83d8c348157020c003801d0c32008c31486410102196c46287ed015630ac4668885043618f405796330d5216c435f80e706e202cc5f38c1f124224bc60a40af8106001c00e8619004618a432080810cb623143f680ab18560ddc62240ab803a1864a029299182a30ec08f8c1e8107075404088f9015e020c01180ab0142001c10d801d0b62039cb19863d0d521afc0598d4912420dc463e40b385fe123c88280ff016502be0578082819f08646a440af8046001c24080af2b2606bc1bb8d9681670bfc2479105218a0a84059814f0649020e31e8023003a001c06794c12c661aa435f8083014235ea067c141019e50b401180071aaa276c07140cf803a005c01180072b16230446290810fda39ac06780af1b1a1e4440f8d96815f00748ba863d05fe194c2478115010608dc33e813b015e0adc3ed40cf803a001c05480fd282e31f2054d1750c7a0454041823708b204ec15b8c88810745d431e82ff0436123c08a910508da08dc11a829f02760a42040c0cb0102020c10d8007003a008c17f8619012b001c5688a910daa028456d408181b629bc0ec80230cee087a011c01d004e1c3a003c081019e008c003809502821c3c0958b2a812b008c0548094819f033c088808181a215f404041118046001c0ec8b2a819f008c00385b30456008c003811915fa106459240a9804e2caa04ac02303762982040c0070046046469f808102522e72040c0cb03b22b0c59580d121560ddc68e405f9c3205d2011c05f004602040688639000e04641ca81e1028202a410e86510a56188c2cd8aa9012a04bc41688a928de48cc5e640c99f7e03845e640a9891a18ec8688233110e048a040c05f0282020438781b88103017c0408023000e04647df835f177502560bb8171179902060408023012315f4068408180be) (ReplayFast.packedGroup 6 0x39c45a82b90f41023e0458031001601f422088f711aa25c2045c0310a7a022a046c2c52a0231d2045d07b001648e403e407f800232a202fc00b00fa00c4864943302fe22d4485853d1301016e0008c8d0e0e3fea02cc0011de100c6018808b2abe006402c816d00b20bfc018800b00fa18dc2f3808b038608cc10d93c50b024eac27381ad0f4a1e8c14f83e10dee072449d933700be072417f821b07c2016c03f9037084e107463b407f8dda1bc4655405f858a324202dc2ff04360f8402d805f206e02a42108d5480bf1bb489b405b858a31fa02cc00b00fa00c404581c30c6e08cc87385e7043625e429f93ab0de6167c02c801729e24a3c1cc4059801601f42f3808b038618dc83d93c521ce41cc379861d09ce4eac2c088170e26463c1a6806b2aa6571421c8ab88063008c0008031001601f417f91752c521d3439a96330ea6532449b86bf00b21e5c3c181588063000400f8023286605a483d853f207258a42c1835f1a3e03a469487df1a61002e005824b0002016ca0f808d00b6507c02f800b0062030427d405f8002016ca0f800b05fe1864055808d00630e54018806080b701fc2bd807f0b0e023c02d807f0c6e16cc10d94332192573c703817f2972031c32486232b0a168c3be86810f02024c1cc405b811e016c03f86370466022c00c90e700be080c10286691c3e50d4a2d92f9120a06a4064405f80fe002c17f82510b66017c3d580030f3e0282064d1a318ed02866c08d892682363203bc37700ed025632585be811f160403f405f8c92123c31b821b05fe022c882846d00320a7c09d85a30d760a4202dc05b0016085c03f405b80fe161c02f805b00fe002c42280e110d610742378d97292e363444087910b021fb46c086ed0f7d017e02d807f001621146158d7b024a36ba02dc07f273e017c622805f00b601fc9cf809528664324140816901922fe45f3808f18750256005848f273e18dc10d82ff011608cc04a8169187610743c880a111f62184065954a81431e4440f8be680bf016c20e846f0016123c03f85b30436191402f8ddb0f2250cc0b494970d9221f443f88810332420443088a90fda3a54aa596432766042c1c0862d0f321604324833d1ba6100470d92aa80bf016c02f800b00fe022c04a80a081970e0423640a186e603f202dc0a1219201fca19817f050251b400585b30192016c07c829f019608141008f091911032e247934b0382119c1c7914f13a5016e03f943302fe016c00540c9801616cc0db8439019203e404e934b03821e9c0c940c9801606dc02dc48f0c6e16cc10d805b1c0e441406385a31115028603f800b01160a7c24782ff02760d1204ac13b0ded01fe03a807f0b66024600085ee80ff4a6403f408f8f221712041c0011bb102060008cf880ff002c03f8619011d01fe000802329120004011800b04360bfc62196290e9a1cd4b1985b110d6532413680e701663652005c00b00fe507c682807f283e002c0408ad10562507c94c8c151d2e20ec45b823d1acd020603f800b01020d7ca0f8d54810301fca0f800b15a10076000801c80ff002ca168075800235b2034c001011901860008af2807b00046d5403780023592018c03100020234547899d15b100c60008d47133a304200ec5b31cbe17ba005c00b0062000469e801d001600c619c800b286605fc1ca8031219218dc32585b304361fa4ae78e0724de031c311818f006e168a018c6370c96086c864946d0faa4f1470f93ef2869007600e835f006100d600096288063002c018853f067250cc31e8ec5003e12343eb927703ee1282018c001003a002c50c943b03cd0076561800b0046192c31b8031286600749e286c11d8a07e2018c19d0016008c1588ae6803f00046da400b8016007c013c0011a79007e00f800b8b0e002a011c00115f1002e00580231a7e0ddc561402380160d7c0ce401f801600041af8af8803b1f54b284017a6ba38fa005c00b002e15ec0008dd92532007200bc00b000215ec6da400b8016005c3eb953f26da161c0008af9188634f4a418ca91b2a043c03f40178002161c6da400b801636bc00094330c7a37643ec93a88017002c00b9299286600743ec87fc803b00046ca81251885005e00986990b0236846d484b90fed004e0008db306c63462005c00115ce2be4548812528262b6a003c7d707b20622000c007049600740058013000e501432980270046190400b80010c56007c04b86830f5616c400180cd0cb20c3c0aa401f800218ac00e8013004619040138007280a007c00e8013004e002c0b080010c5600740058013000e5014013802305fe0e5404a887913de00d200fcc35152207ac6154001803a004c011800b0002001c5ba809701422eba00ec0db003e0074a608006803f000400f800715a22e9c6aa89ef0496305200ec01f15a200040978ba71ace007459a80d10cba1fc44618cc911521c3c859878d02c90076000812f003e35bc6b38ad1000e0074011801705fe167401e83771aaa00c4a9b8d49038e42fc60a403d8002007c5d380231bca230c41688c121021904003801d05fe005c5688d6f1ac646dc6aa848b02c2092c60a80cf220a10dc01e809080ab17c47bd401f81b6007a01ec48f07da453ca98401f80c2007c01e80230e1e0154040882d10fe24bc0718b3a80ab0004343403d88de0004097864100aa))) (q (ReplayFast.packedGroup 6 0x179ca29846301de5474046413384e60a9c22282a101123be4ac6950a823355c400885e7004503be01a80228187514c231945528be3864ab880110bce454c0df864f043a157c2b2806128b653c42f186110b3e0ab405e86bf064a0232030c0110bce55c4138401180c2161c03081bf045204e40fc80a50422100c0d5945504ca05a4061939f28a611ec008857b01de55c432785650bbe060436d95c502662f0457581191d2218bc6dc41f9a8aa06fc32781f8835708a409c945308c251540df820b283206aa114c58100c104e60309455273e55c48a981bf1c32193c3f1815b045218fc09c422984ca010c14441399c325154a298463037e082cac68323152504ce6bf837715a9030e8a981bf00c24e7ca2a81390e4204cca298461002215ec07795711c3208a410594190186056c15c80a505520a947dc825d2682320c1428d16854b31fc56e8d1313720a147a1425d8d363452114c1bf00c24e7ca2a80110af603bcab88e190c9e099411485810422100c12e815b00920aa41528b9f158e352c6a68d4f01aa12e47a242a99ae61d145d48ad301aa3d12152c3830b0215ec2b285df03021b6cae28d9b1b322b745d880d509fd0976a2a81bf0c9e1f8a114d455037e193c02181f98fc6056a0d5c0a502b5018670c957103f202a4030945f007901868a981ab00c2009a0d5ce192ae207e405480c080c311fc23981f91c3255c4139849910fe20b41af81ab29b20182113c35f004d07e60fc81bf28aa099410541f9a8aa3b7cab8915302b6029470c812a81df06fc25f80ee807b06740ac81e7109e00f2077d4550266056c077945f04ba3d7a095c23d03f2089c1ac812a841f445c2648047041d04662398229105a21fc497837702310a8611e812a853f10a4188429d8632467c597429ba61e5612148cf7b1dfe078c7c94289888a0842141d3d50992423c029415582aa36c2140c2bf0c6e0e2c86d427f9d261a7213ec47322e505460a893d6806710c4019427b84ae008a13cc24b031109de0b894ff04ed090610e824081b71d2c0698bc880e701cc4c9844880e718f43eb87d10e4a1f3c35b80732956086c00590c901b601f20bec36306aa05f213bc38302e253e2136c26d033509d620c803c84e7007c138841d00e909c6034802284db10a400f414384e2050a12ec98b24110006000951a8137000404d4039800200e212bc0011431093600094cc84930004ab4423f800239ba11ec0011d5908de0008ecc84630004760422f8002363a116c001160d08ae0008b1c844f000455f421f800232e210cc001180907e60008ae283ef000457741f1800234320f7c001175907b60008d4683d700046c341e9800235f20f3c0011aed07660008d9483ab00046e441d180022d4a0e6c0011b15072e0008d30839300045b841c7800230ca0e1c001183507060008c108377000461441b98002369a0d7c001198906b60008d5e8357000456741a980022cca0d3c0011ad106760008d50833700045ae419780022d6a0c9c0011601063e0008cce831300045fa4187800233a20bfc00119b105f60008cf682f30004677417580022c520b7c00118e905b60008c5482d7000463d4165800232120acc001176d053e0008bc6829b00045d1413b800229f209bc001193504be0008b7c8257000454f4129800234a2093c001173104960008d18824700046eb41218002310a08fc0011bc504760008dd08233092c1af8d02822f12fc26441159316430a089c1cb1fe5044678381e31f09030e061814d2a29042ea3e89f0820f18dc84b801681ff55dc2098ad281fb0d741ac8ae481f30e7c38340f585823cc2071c07109d103860a0805b001610fc258818700fa0e24a03955f01ce22d4471809d0411032e07a8002818300045e940778002162404d40738002161c04d4029801601f47629454802f002c03e946d0d0a02a42bd80a92866032c10081f50052432431b800b00fa086c323805b28da4454311859f121e179c360866b2b9e381c06280e1002e03e40d685d501fa030403987c500ee038a07ec78d117637f483040f98a0e0b2a070c05b001601f405486470bce1b04a1980cb03ea0804ae790c9297251b42c080f9016d030606080e081f353ac13140e195ba2b943768fec819702a402d80e10195038e6db8daf1b52368466e84b90e3e412a070c00b00fa179c2bd95cf237d032e054800b00fa179c323805b0d822b9c060cab301570db457d4029801601f4a19820303ea00a438980ab0ee6030474140ab8e2602ac06540dbac82573c06381e88153016c05440298e26387c31e800b00fa086ca2d931f0052510c15640d18002370a067c0010a5d032e0e490c313f903260008d510f2236aa060c7970b3e1dfc92540ab816209e2054c0012912008a050c00123ad0236046809380023b2a047c00119b252b4571408d80022b8c5578353157d022e0008d9f15d20d7c68f405b8062557c005807d00b60bfc2459417253222344ae80e711c609f4018805b22da0814a19405b8062002c03e805b00bf179c385405b8002024c047808b00be00c4aaf800b00fa086c29e897d286643244bc854b02fe039c01080a129e249844c593f91d06387c02d827f251e11b424d808c814310dc3d282112aa61d6403889348127023c045805f0062557c83d800b00fa4a644c584cf0a7a50cc864854b02fe) (q (ReplayFast.packedGroup 6 0xb641478348813311040a0843f002e100c08c80d9003e0d7c748812681171cd422081410b620cac17282e70ad2160c2b2808b04fe1312049c441028210fc00b80a100790246061811f27e20242022c141008902460a0827300d2005c0488093044e007a049c1410ea658cc2d8826b22ee0d247a982db0e5102460a08105008a3cc201fc0c3007e037408f80990126007c1b8835f01be033c0e181f1012205aa06fc069038203a40b78091812258ca067c47d0e6a037c12d80cf039204bc093809184d6245404840df88fa1cd4b19832b024e03341d640cf8706102423b85ff29aa09da049c093003e0dac13c4099813202041b5801e813318f4354878d013206ec0e18237286601a40b481c114ae42a42ac40a98c9e154c123409981520242047c0cf011d0116a588045030d00fe08f87d7013609c408f80dd007e14f4b1f96350f1a189404c928b0392070486581b08133047c01f853d2c6a1894b1f878d2956037406181c303d607b40f781cd1cc205c441788ab214602a4117403f807e037404c802d0181026608f80c32982037a01fc11f01ba030ca55809b042a088c082803f031207040e181c72b2211e473093951c1e20ac0b38218807f047c061803f03da52ac04c80a9045e0e5c0e6403f8102047c01f94ab035a38544178825006e27a405481a6807f026c08f94ab0446011408281e102e200fa06fc18906aa086206ec11f01ba026ca60802301be06840ec40df83b2121407580df047503ae20b883b104a4d0c09c40dd81360374138827303c253ca06fc023021e009a06ec0dd01360764139801f004601a403a846f090a069424c80230bf2180443f8069115201d4256808281bb1f5c08f40db805a00d206bc0690079018e17b93dd05d901763408966808b01140fb80dd0275011606b80d3029d00ae18680db0309003e054857b01be04f4007812325b61624931812d0b0e16043be864f0aee1244246849308c61184008802b22de01749d3898b022a018c01c804501d6013c15a891a81d7077422582af1235011600680bb12da4c7402282af01d60b7412287c50d26261c4da8cb081d73dfc7bc8f4b0a423dca031c4c70fd500ae054857b01be04f4091858924c6161c2c0800d092212340088039047216cc2e6866901d6000c01580871ec63c1c98e81451e8100ae015898f15f63d8c8048feb1faa1b3403189f9088e1374157839504de224c44a8fb521e6202c12f8357023504b687389431c0d03ae249848d01d5048e09e80df0922123424980a90af6090c2c0812302b602a409680110c9e08742c3855f0cca188c2e080eb0cd219940068039000606044c78f991fd63f547c281e31e36111c2258f0711260abc137931d008e43cc7da8f4126d63f8a0c0c233007206045dd8daf0ff636a20c0c58706ee374c5ea87fb1bb5056e09180a901be1604121812d027a00342488493002215ec01c87210522161c05d82af143e00e414880470bbe04543f541238152037c2c08243027a0034248848d092615ec0218051009e048c2ef87210b0e056c08a95c482b702a42c385df002200e408a913b1f920bc422541238152037c09e8051008616040968491091a124c008857b0b0e056c075c12301d636820adc6690cca00e40ad898f1296396c3e7415b943a00e209ec13d0152193c2bb85330d9504f6327815b015218d42af84c082472bec8638adc81bf02a49ab91f5027a02a42c3821d0abe048c2bd85890ce6092c2c08199002200e431a80df098e3a4c838413da8d602a2094c36306ee345a091c6650b85037e06f8da115d603ae1bb8dc481bf037c57d8dd301d603be5cd835f177103ae06a961905a63cda06fc0df06ee0d8c5c88d170ff6345206fc0df156e29cc13e8abc81bf0d84573401b8f9e1f4400d892681b3007c23f8026815302a401680c3006a160c054863d018600b401a81f3002217dc05480d9007200b413680c302820184a2d80df28be53c407581cf01a2021c26a8f1081d7004406c8039015200b413680c30282193c4848181063643747888f9f010e07a206fc061002202a401684aa81b302a40168123018502a606080ef00c202a40d6945f03d6213c0ea40a9825202a424680610022087431c90b30e7e0c8435f8579065617dc07d80eb01be03643b1412981de030c1258119024715f401a40e981d20d7c0ce411983720d7c09440a981de030c030821d0152034c0d781870c7202bc0bc859b0c4102a607780610022087405481af0456061c31c847702e202bc112813d02f102a6061836f015100de0b9803681530044054847900c2087408c857d1ade18e40b880af0246089409ec59b105e22ac3964119823a03be0778119027a030c013813386c6047a08cc0ef0186193c75b803481df018403a80ef01820464a2f853501860504082847712b220ac06a81328273160c068413388ee085412594ef03ce04940bf8e0f02cd0466a2f80ef003e030c00880c100c2193c29a803908ee256441788630fae58d4b1f84a50c221e34a788403036207343fd95e903d2066414b40ef802214d401c80c30496517c11880c108363a42061c09b004502a601c857d032d018604d8270802300442f385e901a2046470c91532ae200442f385e928be03bc061945308c65154030813302720234054826b21f21cd48bb8326827338648a995710022) (ReplayFast.packedGroup 6 0x2fc21c8006817f144477c80f5028e3d4c2668fc503025342044cefb1e0205ec77e4069803600bc044811f028209c4046827300d2001a044c36f06ee05fa034c439052651cc07a82ed0df2541a033c06902cd006e01781410036019c2f38089018e3c0c05f8ef901922a4c3d987b700063c044cb9278819305440d640bf8bce02fa063c08900ce179c05f808900ce006c3348147029205a40a08f631e8215ec40740bf886606b2044c06702d2179c00d802f017e031c0448f02818f31dc05f81410516031c06493c5018e0ddc0d489bf16fd031e64189bf16f102fe05f80c7019e1e4464140cf81924f143c881a881930dac62c40c798de0ddc1b58d6f278a312205fc37106ea0d9c05f8791019e32fa05fc36706e206a49e28cd680cf0504139827102ce006c01780671e063f440448205026e05bc7c0812e80cf03241b881370f2205ba00dc141003604ac047827105fe019c05ec7c52991019ea9a82568037019c2f380bd0c6a4f1401b82ff2a6e53240d680a30f8a123c00d40bd8076179c04b81ac80af15eca3e403b8b0e00da017c03b005e050402b8037278a2a4a02bc03b0bce00bc02b80678b0e06c202bc1411036123c0d6403b805e023c0a0812b04e2059c40d848f007d00be01780bf028209cc2d982af040e07f410181e11f1e3dd40458157078e015c06387a50b921e8c7e3803500ce02f40d98fcd10322074879885123ba3edc16d8fa900761a9a063c0a5013a05040a583fd011a004c16d8735147a0c92045c14104e2059c06b8377011502fe2f6802f814a027410381fd040605042f38169051604d433286690cc204fc2bd80a3005e02fc0a28f62817f3d040809527018e3facac28622805f028c0a0817b03aa05140178f391f2a0404a9385b5018e19ec001402f828a0abc0a0901905d200bc7958f8d1f16041418695f6805f05c42da8003068600bc7e68fb72c3e3ea2017c1451f6a00bc7be961f1ee500be0ab8141005e12dc05f810d107e54548458e291e5d07560bd82af1e9a3d2c7a98f5b20320ba47a88f4f251a423425b413f813a04d433086650282179c1458169014a07f42bd814101464ac47aa8f91028a3ccc0809527018e188c14d93fd2c5904d62f3809d040e007409f8587026a1db40df413f8282556c120813f0a66161c32486650cd2188c2d193fd0f021a0434486ff207d07468fb81a6839f2a4c88e958d25a5038621f8196803b00742c380e082ab1eac130800306be05520e3c3af0329038607081410022071c14541c99dfe052479b41c781c200749cf85b3037d070e5dc8363172100de0a085f5006d038612590bf0cbd0166130800306b6186a009c0590025007612581c3008a050409580e1003a0a2ca2f803e8387092c0408355004d05f608f817d06de087a0dfc14105161eac001815506ee06e63cf8d96836306c41b8837506ce336a0d8c1b106de0ddc62541b184b2321a0d6c14105161eac001815506e2186a0d5c1ab1fb606047f341ab830a02847eb41a983520ddc1b88c9c835336b41ba8c82834f386c1fe41758112021c0ba41a58c6e002c9d7807c833b0acc9c291a2832f03f400bc017040e1a5a0c7c16d15f506264b493ae82a72da406a8c22827b06247f640fd831e05041038153027a1c1c00b857b256203f40858fed031215947734193911e0caa0c7c017027a081c0a987070b122bec0b68fec83133f940bd8fd882a7161c00b413d8b02005a07ec017020e08040a991d8806f00dc09e8a9901fa2ada09ec13d06c6317201bcc87027a2bea00bc189086e026c2198017040e080401b8f7a8313030c0a08201286600fa0c3c141007d028627980a081130224050418589e202820c0c4ef014105ee27680a082e3134c050416d8dda0282015c74b005505ae28a910e811f050404741518866054207ec35b01f904b628f812c82d3050408341678282005a0aec21b02b9058e20d840f18d9056e18c829d162102e635980b8829f05c40d0814f0bf21aaa0a7c42305ad032e0658f92829b0bfc245846c810f021c050402b805633b209ec37106ea0d6c68d413b8426077401c413982be058c04cc20b013104b61758984824702841ce8fe282370dbc1ba816c82330a3457b411583b644b207fc0ff0856109c20a8b3681ff0a7cac440ebab8a0282068c75b03ae001a054c4b9014303442c38dc501a216240508da115d6085c1b18d22814302a457583770142034206fc5b901bb110c77c40d9a0d6418c3d8906c819f4f146b740a98b120342050c5871b8902661488038812303fc54c40738826350201bc075010605ec06040018322000401c8f75006e109420f819c806f059420d816e800300040c981a902f60742000c001006e0532018d3c3283e00c2025c21b0c9218d444c80a905e6248c2b98571024501160228077253200fa022c077285a016a01fc0c103b2008c0348075109e020a01ec62f1231001e01f819b0186047c0458091008a001c0618141023e022c0488069008a016c39a824d025616c4b1982ff019a51f4a93804b299245dc0ff86a908f6189401e8ee106e204ba022c141011e01fc0348073008a024c0c781af080e06bc0398b8d031e0e0c27f817881270d9c03f40738fae01cc25240918afa047a045c11f0afa030c08f80910882050421f80170126022ca3e952701321cd43a9963305fe)))) (q (q (ReplayFast.packedGroup 6 0xdd41b1821b004e01fc8ba9183029a40ac00d83910469006e49f8295004100263ec87d70036047a003d3cf0fa2223c3bf8952800b4a640248005000e022c0528439038a161c01e804f009a199c0048ffe809f001c0e285e70af6001421c820f027901362ad85d513ae11a2024c007009a041c002808b014a179c21c8e65013a15ec32681c50312177ca2189690aca1304129802122120e1c23193bb293100260038009038a179c2bd80050872083c7ec4009838a001421c80490b2611a4003808b014a179c732857b009a013c94c8107001206dc36a8194809f161c0034049800a001c2bd804d0526504c2c3800982da2bec6e980a90191001600385e70af601340e280050866507c19b91fb0422161c02194150216289c273806f28c624d4b0a95d5232e4acc5494005800e179c2bd804d038a00141088e65297e505431b80090ac1001600385e7009a071421b81970416161c01e85e70af6445c075855b09ca161c083956f0c9a18d49d78253009e012400280b30b3e064c0d88ab303a62bea026c589000f4a6404d8006807b1c1c21c8053006b008c0cf86fe806310e40cb40238e0e014c86140078046001c01a40298022005200fc0530e0d00563d581190005004e00989930b0e031a009c5870b16001a006c7d9020d0026a0f805a800f09c403a80090336020c063800904e2001c0bb800d0322517c02a400d81a2001a004c0130045001e1388007004609cc00980c1003e09240048c3b045a00f40e0400985fa46dc2be811c800f007c0118167286654b4004835f000d002631e87332c79000600080f30012008c06880da801315ec000c02d00020024018863700520a041194009800200b403380090045000600680610b1200349c9818b030616e48738039009a024c45a8255002a035c01682c900f200040488f531f6e0cbc54a82bb1df10246abb8090812700349c9818b21ce00b406f404d8b72033a006c02d001a4324016804d00ee008c0498a9901ba037c00a8a9506c24f1457d40df9526461c9ef40dd805a01dc86480f72b69024e066802d058e0b4406e80f70125037616882c7069e110c14394dd1f510136864803901be026c07891a101da092c0168637069e03742218ef9033a058c02640df807200b401180d70b72037cabb804c81bb0b3c93786c70465035e06b806d0a724c5c8ec40d7a4de01ac99340cf805a112a04ac0a50129014e35786b10732014a05fc18120b9014e35786b10df21bec04d80530b3102f698885f28167199c31140af8cd204f2049c44d23a5023e2198208811b0ffc0d3408b8bce093a042cf071fc606047f540739e3a412c0c0905480d306e46f0406582da3ffa020c0a91b5d001ea1a8041004e015c3eb801f024201843ad80070046059ca19946d091e18f410d8075007625343a9829905160fac0af80ae80af010408f801b00450106741821b00821d6c00390c901ce009cb1986bf016501065168027286a3a0c10d91ef05fe0184245814d017a1e0c03282351c2e009201dc0390af6066a01bc0871e0d0036125803b0479000601b8581008201cc02b823f028200047748ef9006e15e401c808502ca0ddc2c1811e80030504138808f00ae08fc01b800d000201a407a400181f60002006c00d028203dc99380f480e7010402b823f006e3d4c0a38ef900d314747e440578026160401b40418282004c1388442806f00dc225803700d200e4043805700823be2034c057008200dc0a0857b02ea09c406e4057806e03fa026c15b009a31e42048c6e809b467c0394041828202ec01bc04100260114005804d00ae161c0d8803700d204f417f89bd1422214c1a482cd0645015e0208056811302a478a40698aca01a202bc00b039101362bd8587036200dc17f82508083004c31a8045002605a40a0804100ae15948bb804d0c92002c09e89850cd5015e2bd80128083004c0228169028202240208057016d022600591be80d3483c2b1834880b3022400140458026011422087d909490116009805f0026022c022805900d1022e009805f0f55022685a8ff28103000c7e487b51fd9011610b801280370dbc04040138026006c04980450101006e0098441003645b4013401b802601141aa808080270074005801b02820234009823d044e1d6c0a081bb024a043c0038735211210e413992291ea5006e00f80890036022a044c37100fd006e1bb811f06d6002c84481b701020bfc37b8735051d002e0a0801b0bd617a400580c1003617ac0a0827100ea006c2f581410bd2002c044828b003a033c05f837706e2047c20c813718763a6c43581cc819f050413880e9017e0d7c0938419039502fe13a81588113050400d85e9001617ac02280891326061a044c14104ae047c3a3836f02f22e341388419035d006e00d8089008a02fc08f817d282e046a05fc01b132602fa063c75b000d02fe3ad80070113006c0448669094902262f3801b088210dc03490e3042e0162034c1410e8e1294a958441091619d2005c00b00f900be0d58088803701a42c3801b005e031c21f80bf019e0c741348e57132e018a063c02f003601a40b481410bce0a2c06381bf019f10e4149947301f21b6c36c845e818f033c1bb80c6819f35bc07784190193099c6d640c786c604a467e8419038502fe03485e7037d01a601a875b003600bc0a0806904e6) (q (ReplayFast.packedGroup 6 0x16026800b09a2001470d83ff003e005c038915d00063fb4009816d00d1007e01883fc8017004c005802300ee005c00485df01960a2a005c00b002e015408b80ae802f01fc005c04d00aa002c00b8ff7014e048a00bc025002e0fec071400b804a1434009807700120a2c011803d0016032a00bc07700ba015c0048013002e009414580750092158c065801f009a0082024c0170092017403a800901fa08340269415260201c496d405d80ba034200fc51f0db6007c381405d8026005c01280930e0e017c8fb805d228a024c091405f802e024c101800901fa017c1fe8c8f2be21a2433e92970f2e03e202fc0250015012600480170122151493184630092033c0e74049a4c601ac00b8e5f001203f4012828b00ea0834a0a85070f56032a00bc017004b030c00280f509a2169a00bc0b1004a10e40468025002602c401e80170872083409e93070e11009600b8009051602c413087ab0196386c2b18565188d005e1038009016200940e88016804b02c40248025024501260048013007a005e0aa80148013005c00484a4808b00b436e8084804b0154053400980fe002200bc009018e01fc03a8013012611043838017087a037406b80db263e516c35b866f08ca0094892855b010500be337802e80434ac409e40098012005c04584a480134a64004805f0f550026010805f0012013403b8081008a0462004c05500920024105804d222d0026004856523890026024805500be013400440498042017c024811b00ce01e402a804d0ab6159407080b90c464714108813900f64a640ef411b809a129405cc013004201dc21b8045031e017c871811920c1008694c811b023a110402a804d00ee004c05280b900410476009804d0e0d046e282810e804300840228afa809f013c7f6407d80ee01f2028c21b00a250ca089d433008625b4aee9262813f027c7aa400b80160052085cf331e6a05ec79c410996360142072c077051503866fc8ed701423af2064c07f1e0d014603a80c7222e01442a885472636188c34080c902be030c2d140b9817204ea064c05121b64d7a062c0550f59026602a88e9222e026205fc09b0ab6188a05bc0550d4102ce01c80c30d4102b603a80c72362156c8ac8622814f145c95840738dba00b2037c06f24f9008601f802700e61d7c01040a58db200b204fcf5702f63d6a04ecf2320c602848274021a0ae008482640839fd6020c0bd81851e2d020e792818120a100fe82780bf1e45009e03f8013004e3a4c01f80831fda028477f40838106156c0338e7b01661f1403886e50225020e749813c81033c84830818520b5009e01686dd0f5e009a02cc5672259009e03f8059025a009a02cc07f0f8a1abc8618058809f3bfc0c28fe48043060478f401186ee0d845414005800a020405880a50505001604f8081016202740618077014e008404180050dca175c10680550026156c16f804f0192098c0b080ac800b032403b8021010602c404e8005014a02dc07082df13e6039430f85a100260044027849511a6098a05bc0c3014a083447182210ba203242ad80ac8107030c22084a51a56083403c90fa8043017c00880a5019202dc30e8611018601dc07d82530106173c2d0861f018601dc07d80a5013a00840fa82010162158c002805509ca1594084804f060a0d2c16d89dd018904268e784950776050c18481c6816f027405280c90ab602dc010805b098102de06180c90ab60884056c0b31fed029e04f80810162030c09e409f8026020402980b101861bfc36e9047010202c402986ff0dba008c36c80c3020207d417182eb05d20abc812903320363e1c82b905b096e42341e5408181020424061806d00e2027c00280ad027902060618197016e010c10680a70216175c040810f8dba0436009802c8217030c7f240b780ee013405b4109821601dc08481971f8d042e1be80c300ee042402390530a26423c3db90588213011c0388501016d02b62ef86db01590316af88721018a4fea083c0c9005a008c1514101805a008c4fe40c5820a0314192400982121322003c007001100360068008816702cc0044095812a0022057c0af001103fe0d2800881f7041c00440f9a79e0022025c04b001103dea35800880bf017c00440f5a75e0022079c169001103c610b800881df211400440ed8fee0022075c6fd001103a61cc800881cf4f7c00440dfa03a002206ed5790011036ea95800881af500c00440d1a74e0022067d199001103263238008818f198400440c38bce0022060c5e50011026e3248008812717ac00440918c960022045c7d90011020e335800880ff19a400440798cce002203ac6650011019e331800880c318dc004405b8c6a002202bc633001101562bd8008809f158c8d7404d8b020022024c52301d500fe3f98008805b1c1c02986fe804f3bfc7f281811fb1002606180130012050413d87db023e0dd4a91807e8013050413d87db001200fa00dd46d219250cc31e80090f9e050410d84a5094616342448027034a006a013c0c704f5006e324866b0b024d9405e88ff0be653c40af85e28013050400d80090fb2018402d815c80371f643eb811f0282006c3e2836300ad006e3ec802d0282006c31e87d3004e050400d863d219215547624027a866018402d86a4803705043ec87d7003604cc02b401b80121cec3ec87d7023e) (ReplayFast.packedGroup 6 0x13404380550446078461d81730026001c053801f1e52017c008400b80fa02146764005821a1b7c0118049000a3c1c02c80a900da0064174849107f225d4761400980f610a40058069001201e2005c07904fa4524040819908fa00dc0378033009500264519148800f0134003800d0076001c00d8008800f01340058015000e021c00b8029011601dc783402982da00a200bc16d002e00a60148ffe802f01548878bcd002e017c5d9402982da01fc7f6400b802a00ec026816d001601547f68ff7013600a43af8ff0802b001c00a803b001a019a00ac00700ce006c0268009810e078400982bd007e023c051800500e2015426480610dd6026c3be807f0011004e0648efe801300540528fec800f001c0268055044601d40098009005600b60418f408027004c02f806519b9001e02a804d005a03743d6804d005a002401c80870116088c11c80071e0e002411c80590009001e06b809d0e7603c406e808b006200bc02e800680630024024810d28b610ec1349135003e018a017c009005e029c0498030805b013402d802d0016034401380e9009e00f403e8f3706060104076402d809e01341118da900fa00b4041c039010e01fc79b80a71dfd013e041804f0822107402f8069006e025c037404f8902025402f804e8107120401c8429012a185a01ac03501bd01de00c84a48063042c041809e800f139402d90fb000d004e0098030803f01dc00f40a980ee045202cc07700b1029600981068137004c052401182a60042003c09b000d006e00d8010814f01dc386401d803a0042015c0770055028e03b95dc810f021c00840638026018a050c013063a004204ec0a30021026604d83148047004c01140959d220042049c07725f5024604d80ce811f01dc05a408d80ee02ea042c0d30021020e0a2801081030dc4008407d81aa004203dc0131b6d01e60098dda80eb01dc082407380ee040a037c0131b2d01ae0098c4480d3004c6b7406780262f52032c36f0021017e1bb8010809f004c6e94047809a25fc00b4043813601ac0368246807f004403b8047057a44b200ac077002a0a2a01bc011002627ea016c077002200e47a0804d0e1a00da014c02700fe3fba012c01100ee011c01c807d0042021c00a8c3b02263bfa00ac01100ee021c11c81a31dfe01647c940118022022c00895050136004c03b801101ee2a4402a800900722b6c0d0804315f6009406e80d715e203ac33780c115ea05b4054801515a2516c0a7802d14fe014c7d14015802601dc57d816d00223f6c7e2843b0091004603b8ae700ee2bd400a801300ee2bec014824b002601dc24b80fb14fe2bec1b68ab300222a4401f82ff06e60c8c551826915a2266c43f882d29b22bd201fc01300ee2bec014c36115850046009807700aa125c07d8105019a2bec578802900ca00fc02788f506e60d84201841100be397c04b801080bf01dc0058a87156a2a5c04a805e80cb013c00980770902015424b8029019a2bec57888f506c2104456d807700aa03ec0828077012e2b0a014c07700aa033457880290902013c47a841d15a1013e03b849701f629fa014c077019a125c07d805515e200fc02788f514e2397c014404f80ee104420e8a851cbe2b1201fc49708fa01dc0da803e802b015400a8699009a01dc02a8af1002f02a40764015802a015400b8038802b005402a8039049601dc2cb914914fd005603b804f1566075c0228014809f004c03b80aa806b01dc0098034805f00bc0274061815e048a02fc13101cd017603a931080a700342a94051801a54a2025c013195500f60048da88033006401e404980261c1a023c00901e5003603b800d01fd011629f804a807f01dc01f848115cd005e03b8a9114fe005c57a404380ee005201fc077152100c603b803115f500f603b87f8806b030401e401789024522002c005002e01dc022803f1f32078405d8035008e0b7c0f080bb055e048c2b1807112ea3ffc7e18fb520120aac7a0403583c2005c03b8045007e00d40218859024500d60248f98802f01dc01f8f99002e00140f080bb05d60122002c03f000a00ea00bc03f002e00ec01f8077002e02ec175805305d2010c42c95dd00de004c02284a51faa3f8c7f58fc31ec63ed4afb80351af20dbc4c740499faa07947c2404780320b9405d4045807e011c141403f807e002c024801300a201147ff4051807e01d400586eb00a2020c70280bc80a302840764049821200ec0888f98807f00fc04e906300923c8c0c2809920b9012606280d8807f0144268803f009244fc4b1404980a2004c03b805f00ba0124011906c80bf004c080405d8516015e004803a80a3004c039905c809316d47d2403d8016044c03f805100c2086c988800f014a020a018ccfb06d636da012c4030949008600585f2803f2c5c908401983f6001200bc1f50009002e03f80930016005c0f0801f002e024c042400b8016024c0618e1b0cda02b2005c0930016004c0398055221e005c03f80848017024c00b800b004200c4061807f00ea004c05f8019000600940328068804b024c005801700420094018cdeb1cfe0284739402580ea01fc061800b0fa21f3c35b855b018e005c89280bf2642023c3cb40218126030c05b400b80fe005c049800b1e0d005e0fe801680331b9400c93fc803f0154783816b0166002e7ff81851fd5))) (q (ReplayFast.packedGroup 3 0x1fc00280550d32002c00481d7001e50cc0c18971008622643d5804d0006021c01280890379003e002800b01de0282005c007187601540028047000e30d2000ce1f00b6000401a80df2866163401083bb0122146c17b4009800e002c004800d80be01aa005c0071856002602a805b03c200140eb9433219251b402980512a5a01cc93180990ade011407287ab074a111c17a818d1f8d001600580050011002e0028bba8013017c0334005809a021c00981e1001200340438055011a088c053802905d200141118027005a0cac0054005844600a4016800500150036004804d00520134006810f0136003a006c0070012) (q (ReplayFast.packedGroup 1 0x401d4005800e0032001c057000301340438001019201340438eff0003013400380030002022c035800100ee00a2001c0f700030024002800b0002) (ReplayFast.packedGroup 0 0x801d0006001c0028c2a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40566 : (runProg 6 (evenMask 217) (s40566,get4 s40566 0) p40566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h94 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z7480 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z605,Z4494,Z605,Z605⟩,⟨Z1412,(R Z5228 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6018,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z934,Z4768,Z934,Z934⟩,⟨(R u29 Z1556 29),Z5364,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R u93 Z1076 93),Z4916,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5516,Z1848,Z1848⟩,⟨(R Z2676 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z488,Z4218,Z488,Z488⟩,⟨Z1254,(R (R Z5087 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5671 u63 63) u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2927 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,(R Z7581 u44 44),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4549 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),Z5258,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3672,Z178,Z178⟩,⟨Z980,Z4795,Z980,Z980⟩,⟨(R (R Z1655 u80 80) u94 94),Z5403,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),Z6394,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z4010,Z329,Z329⟩,⟨Z1140,Z4968,Z1140,Z1140⟩,⟨Z1864,Z5547,Z1864,Z1864⟩,⟨(R Z2756 u62 62),(R Z6867 u44 44),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z518,Z4296,Z518,Z518⟩,⟨Z1329,Z5117,Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R Z5716 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3025 u63 63),Z7351,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z7729 u64 64),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4670 u63 63) u106 106) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1456,Z5303,Z1456,Z1456⟩,⟨(R u45 Z2383 45),Z6158,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,Z4822,Z998,Z998⟩,⟨Z1736,Z5434,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6550,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,(R Z4095 u106 106),Z353,Z353⟩,⟨Z1191,Z5006,Z1191,Z1191⟩,⟨(R Z1947 u40 40),Z5587,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2783,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z546,Z4354,Z546,Z546⟩,⟨(R Z1356 u94 94),(R (R Z5156 u63 63) u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2218,Z5779,Z2218,Z2218⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7421 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R Z7821 u44 44),(R u1 Z100 1)⟩,⟨Z905,Z4737,Z905,Z905⟩,⟨(R u93 Z1489 93),Z5331,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2466 104),Z6258,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z270,Z3813,Z270,Z270⟩,⟨Z1024,(R Z4852 u106 106),Z1024,Z1024⟩,⟨Z1799,Z5469,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6666,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1210 24),Z5057,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5621,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u24 Z2847 24),(R (R Z7080 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z565,Z4406,Z565,Z565⟩,⟨Z1390,Z5199,Z1390,Z1390⟩,⟨Z2240,(R (R Z5859 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3319,(R (R Z7451 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R Z612 u80 80),(R (R Z4511 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,(R (R Z5234 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z6034,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z957,Z4773,Z957,Z957⟩,⟨(R u93 Z1580 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z299,Z3875,Z299,Z299⟩,⟨(R u93 Z1088 93),Z4933,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,Z5523,Z1852,Z1852⟩,⟨(R Z2680 u124 124),(R Z6799 u44 44),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z499,(R (R Z4251 u63 63) u127 127),Z499,Z499⟩,⟨(R u93 Z1286 93),Z5093,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5679 u63 63) u127 127),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u113 Z2939 113),(R (R Z7277 u44 44) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R Z7614 u44 44),(R u65 Z34 65)⟩,⟨(R Z694 u16 16),Z4576,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1432 60),Z5263,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z183,Z3708,Z183,Z183⟩,⟨Z985,Z4802,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5411 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6414,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4045 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1146 u94 94),Z4975,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1880 45),Z5554,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u126 Z2768 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z524,(R (R Z4312 u63 63) u127 127),Z524,Z524⟩,⟨Z1335,Z5127,Z1335,Z1335⟩,⟨(R Z2157 u44 44),(R (R Z5724 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7400 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R Z7748 u44 44),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R (R Z4691 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1463 u124 124),Z5314,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6190,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1002 24),Z4828,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1760 u106 106),(R (R Z5442 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6566 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4118 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1197 u88 88),(R (R Z5020 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1954 104),(R (R Z5597 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2810 u39 39),(R Z7036 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,(R (R Z4367 u63 63) u127 127),Z551,Z551⟩,⟨Z1368,(R (R Z5164 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2223,(R Z5797 u106 106),Z2223,Z2223⟩,⟨(R u126 Z3198 126),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7830 u44 44),(R u1 Z104 1)⟩,⟨Z920,Z4741,Z920,Z920⟩,⟨(R u93 Z1494 93),Z5336,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2478 104),(R (R Z6295 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z282,Z3821,Z282,Z282⟩,⟨Z1031,Z4863,Z1031,Z1031⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z6698 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R Z4162 u106 106),Z459,Z459⟩,⟨(R u24 Z1214 24),Z5062,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5638,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2868,(R Z7106 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z579,(R (R Z4418 u63 63) u127 127),Z579,Z579⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2277,Z5962,Z2277,Z2277⟩,⟨Z3325,(R (R Z7459 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3403,Z7490,(R u65 Z21 65)⟩,⟨(R Z616 u80 80),Z4516,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1420 60),Z5242,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z165,Z3642,Z165,Z165⟩,⟨Z962,(R (R Z4783 u63 63) u127 127),Z962,Z962⟩,⟨(R u93 Z1591 93),(R (R Z5381 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3986,Z314,Z314⟩,⟨(R u24 Z1107 24),Z4941,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1856 104),(R (R Z5531 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2708 113),(R Z6832 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4257,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1299 93),Z5104,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2072 104),(R (R Z5697 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u60 Z2962 60),(R (R Z7297 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R Z7696 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R Z4596 u106 106),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1441,Z5279,Z1441,Z1441⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨(R u24 Z990 24),Z4809,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5421,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z4062,Z340,Z340⟩,⟨(R u24 Z1155 24),Z4981,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5567 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,(R (R Z6935 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z534,Z4317,Z534,Z534⟩,⟨Z1342,Z5138,Z1342,Z1342⟩,⟨(R Z2162 u44 44),(R (R Z5742 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3054 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z7758 u64 64),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4707 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),(R Z5320 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6210,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨(R u24 Z1006 24),(R (R Z4837 u63 63) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1765,(R (R Z5453 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4126,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1202 24),(R (R Z5028 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1963 104),Z5603,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2820,(R (R Z7069 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z557,Z4378,Z557,Z557⟩,⟨Z1380,Z5183,Z1380,Z1380⟩,⟨Z2230,(R (R Z5810 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u126 (R (R Z3208 u94 94) u125 125) 126),(R (R Z7441 u16 16) u80 80),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R Z7842 u64 64),(R u65 Z118 65)⟩,⟨Z924,Z4751,Z924,Z924⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z287,Z3829,Z287,Z287⟩,⟨(R Z1038 u88 88),(R (R Z4875 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1828,Z1828⟩,⟨(R u60 Z2648 60),Z6742,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z471,(R (R Z4186 u63 63) u127 127),Z471,Z471⟩,⟨(R u24 Z1218 24),Z5068,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2019 103),Z5653,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u104 Z2874 104),(R (R Z7188 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4432,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1402,Z5213,Z1402,Z1402⟩,⟨(R (R Z2291 u106 106) u124 124),Z5978,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3339,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7516,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4534,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1424,Z5249,Z1424,Z1424⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z173,Z3649,Z173,Z173⟩,⟨Z970,Z4788,Z970,Z970⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5397 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6374 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3994,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1120,(R (R Z4951 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨(R Z2731 u125 125),(R Z6849 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z512,Z4276,Z512,Z512⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨(R u104 Z2082 104),Z5708,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2999,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z7715 u44 44),(R u1 Z42 1)⟩,⟨Z724,(R (R Z4618 u63 63) u127 127),Z724,Z724⟩,⟨Z1447,(R Z5294 u106 106),Z1447,Z1447⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6142 u44 44),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z191,Z3722,Z191,Z191⟩,⟨(R u24 Z994 24),Z4816,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1723,Z5426,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6518,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4074,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨Z1943,(R (R Z5576 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u126 Z2777 126),(R (R Z6940 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z542,Z4333,Z542,Z542⟩,⟨Z1349,Z5144,Z1349,Z1349⟩,⟨(R Z2211 u44 44),(R Z5754 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R Z7779 u44 44),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4719 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),(R (R Z5326 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6235 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z264,Z3800,Z264,Z264⟩,⟨Z1017,Z4844,Z1017,Z1017⟩,⟨(R Z1788 u39 39),Z5459,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6638 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,⟨(R u24 Z1206 24),(R (R Z5046 u63 63) u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1975,Z5613,Z1975,Z1975⟩,⟨(R Z2835 u127 127),(R (R (R Z7075 u16 16) u44 44) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z561,(R Z4394 u106 106),Z561,Z561⟩,⟨Z1384,Z5194,Z1384,Z1384⟩,⟨Z2236,(R (R (R Z5846 u63 63) u106 106) u127 127),Z2236,Z2236⟩,⟨(R u126 Z3306 126),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z930,Z4759,Z930,Z930⟩,⟨(R u29 Z1508 29),Z5352,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z291,Z3857,Z291,Z291⟩,⟨Z1042,(R (R Z4897 u63 63) u127 127),Z1042,Z1042⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5502 u63 63) u127 127),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2667,(R (R Z6782 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z477,Z4194,Z477,Z477⟩,⟨(R u24 Z1222 24),Z5077,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5659,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u104 Z2883 104),(R (R Z7193 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z595,(R (R Z4466 u63 63) u127 127),Z595,Z595⟩,⟨Z1408,(R (R Z5221 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R Z6002 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,(R (R Z7475 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R Z7481 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z606,Z4498,Z606,Z606⟩,⟨Z1413,Z5229,Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6022,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z146,Z3618,Z146,Z146⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨(R u29 Z1564 29),(R Z5366 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R u93 Z1077 93),(R (R Z4920 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1849 104),Z5517,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2677,(R (R Z6790 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z491,(R Z4226 u106 106),Z491,Z491⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5673 u106 106),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2928 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,Z7582,(R u65 Z30 65)⟩,⟨Z671,(R (R Z4550 u63 63) u127 127),Z671,Z671⟩,⟨(R u60 Z1429 60),Z5259,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6090,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z179,Z3674,Z179,Z179⟩,⟨Z982,(R (R Z4798 u63 63) u127 127),Z982,Z982⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5404,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2526 49),(R Z6398 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4012,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4969,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1868,(R (R Z5550 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2757,(R (R Z6868 u44 44) u64 64),Z2757,Z2757⟩⟩,⟨⟨Z519,Z4298,Z519,Z519⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R Z2133 u106 106),(R Z5718 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3041,Z7356,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7731 u64 64),(R u65 Z63 65)⟩,⟨Z767,(R (R (R Z4671 u63 63) u106 106) u127 127),Z767,Z767⟩,⟨Z1460,(R (R Z5306 u63 63) u127 127),Z1460,Z1460⟩,⟨(R u45 Z2386 45),Z6170,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z999,(R (R Z4825 u63 63) u127 127),Z999,Z999⟩,⟨Z1737,(R Z5436 u106 106),Z1737,Z1737⟩,⟨Z2575,Z6554,Z2575,Z2575⟩⟩,⟨⟨Z354,Z4102,Z354,Z354⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨(R Z1948 u40 40),Z5588,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2791,(R Z6964 u44 44),Z2791,Z2791⟩⟩,⟨⟨Z547,Z4356,Z547,Z547⟩,⟨(R Z1358 u94 94),(R Z5158 u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2219,(R (R Z5782 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R (R Z7822 u44 44) u64 64),(R u1 Z101 1)⟩,⟨Z906,Z4738,Z906,Z906⟩,⟨(R u93 Z1490 93),(R Z5333 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2469 104),Z6270,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z275,Z3816,Z275,Z275⟩,⟨Z1025,Z4854,Z1025,Z1025⟩,⟨Z1800,(R (R Z5472 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1211 24),Z5058,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5624 u63 63) u127 127),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u24 Z2853 24),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z567,Z4407,Z567,Z567⟩,⟨Z1391,(R Z5201 u106 106),Z1391,Z1391⟩,⟨Z2241,(R (R Z5865 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3320,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R (R Z7486 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),(R (R Z4512 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1417 60),Z5236,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2308 45),Z6038,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z162,Z3633,Z162,Z162⟩,⟨Z958,Z4775,Z958,Z958⟩,⟨(R u93 Z1581 93),(R Z5375 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1091,(R (R Z4936 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1853,Z5526,Z1853,Z1853⟩,⟨Z2681,(R Z6805 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z502,(R (R Z4252 u63 63) u127 127),Z502,Z502⟩,⟨(R u93 Z1287 93),Z5098,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5688 u106 106),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R Z2942 u125 125),(R (R Z7293 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R (R Z7617 u44 44) u64 64),Z35⟩,⟨(R Z695 u16 16),(R (R Z4587 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2333 45),Z6106,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z184,Z3710,Z184,Z184⟩,⟨Z986,Z4803,Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5414 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6422 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z334,(R (R Z4046 u63 63) u127 127),Z334,Z334⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4978 u63 63) u127 127),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5555,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2769 126),(R (R Z6917 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z525,Z4313,Z525,Z525⟩,⟨Z1336,(R Z5131 u106 106),Z1336,Z1336⟩,⟨(R Z2158 u44 44),(R Z5733 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7404 u16 16) u44 44) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R Z7749 u44 44),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),(R (R Z4692 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1464 u124 124),Z5316,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2412 109),Z6194,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1003,Z4829,Z1003,Z1003⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z6574 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4119 u63 63) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1198 u88 88),(R Z5022 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z5598,Z1957,Z1957⟩,⟨(R u103 Z2816 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,(R (R Z4368 u63 63) u127 127),Z554,Z554⟩,⟨Z1369,(R Z5173 u106 106),Z1369,Z1369⟩,⟨Z2224,(R (R (R Z5801 u63 63) u106 106) u127 127),Z2224,Z2224⟩,⟨(R u126 Z3201 126),(R (R Z7438 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R (R Z7831 u44 44) u64 64),(R u65 Z115 65)⟩,⟨Z921,(R Z4744 u106 106),Z921,Z921⟩,⟨(R u93 Z1496 93),(R (R Z5339 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),(R (R Z6298 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨Z1035,(R (R Z4867 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨Z2628,(R (R Z6716 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z460,(R Z4163 u106 106),Z460,Z460⟩,⟨(R u24 Z1215 24),Z5064,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5642 u63 63) u127 127),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2869 104),(R Z7154 u44 44),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4419 u63 63) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨Z2286,(R (R Z5970 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3328,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7494 u44 44),(R u65 Z22 65)⟩,⟨(R Z617 u80 80),Z4518,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1421,Z5243,Z1421,Z1421⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z166,Z3644,Z166,Z166⟩,⟨Z967,Z4784,Z967,Z967⟩,⟨(R u93 Z1593 93),(R Z5383 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z317,Z3988,Z317,Z317⟩,⟨(R u24 Z1108 24),Z4942,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1857 104),Z5532,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2713 113),(R Z6838 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4258,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1304,Z5106,Z1304,Z1304⟩,⟨(R u104 Z2074 104),Z5698,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z2979 126),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7698 u44 44),(R u1 Z39 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z4597,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1442,Z5280,Z1442,Z1442⟩,⟨(R u109 Z2357 109),Z6126,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z991,(R (R Z4812 u63 63) u127 127),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5422,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4064,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1157 24),Z4986,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5568 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2774 126),(R (R Z6936 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z536,Z4318,Z536,Z536⟩,⟨Z1343,Z5139,Z1343,Z1343⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R u60 Z3056 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R Z7776 u44 44),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1471 29),Z5321,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,Z6214,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u24 Z1007 24),Z4838,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1774,Z5454,Z1774,Z1774⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4128,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1203 24),(R Z5037 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z1965 104),Z5604,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u103 Z2823 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z558,Z4384,Z558,Z558⟩,⟨Z1381,(R (R Z5186 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2231,(R (R Z5813 u63 63) u127 127),Z2231,Z2231⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R Z7442 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R Z7852 u64 64),(R u65 Z125 65)⟩,⟨Z926,Z4754,Z926,Z926⟩,⟨(R u29 Z1503 29),(R Z5345 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,⟨Z1039,(R Z4884 u106 106),Z1039,Z1039⟩,⟨Z1834,Z5495,Z1834,Z1834⟩,⟨Z2651,(R (R Z6749 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z472,(R (R Z4187 u63 63) u127 127),Z472,Z472⟩,⟨(R u24 Z1219 24),Z5069,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 Z2021 103),Z5654,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2877,(R (R Z7189 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4434,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1404,(R Z5215 u106 106),Z1404,Z1404⟩,⟨(R (R Z2292 u106 106) u124 124),Z5986,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3351,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R Z7532 u44 44),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z5253,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6074 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z174,Z3651,Z174,Z174⟩,⟨Z971,Z4789,Z971,Z971⟩,⟨Z1639,(R Z5398 u106 106),Z1639,Z1639⟩,⟨Z2522,Z6378,Z2522,Z2522⟩⟩,⟨⟨(R Z324 u39 39),Z3996,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1127,Z4957,Z1127,Z1127⟩,⟨(R u104 Z1861 104),Z5538,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2734,(R Z6863 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z513,Z4278,Z513,Z513⟩,⟨Z1323,Z5111,Z1323,Z1323⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R u60 Z3003 60),Z7309,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7716 u44 44),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),(R (R Z4619 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1450,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2364 109),Z6146,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z192,Z3733,Z192,Z192⟩,⟨(R u24 Z995 24),Z4817,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1729,Z5427,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4084,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,(R (R Z5001 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1944,Z5577,Z1944,Z1944⟩,⟨(R u126 Z2778 126),(R (R Z6941 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z543,Z4334,Z543,Z543⟩,⟨Z1353,(R (R Z5147 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z5757,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R Z7780 u44 44),(R u1 Z91 1)⟩,⟨Z883,(R (R Z4720 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1475 29),Z5328,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6238,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z265,Z3801,Z265,Z265⟩,⟨Z1018,(R (R Z4848 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6654,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1207 24),Z5047,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5616 u63 63) u127 127),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2840,(R (R Z7076 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z562,Z4400,Z562,Z562⟩,⟨Z1385,Z5195,Z1385,Z1385⟩,⟨Z2237,(R (R (R Z5849 u63 63) u106 106) u127 127),Z2237,Z2237⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7447 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z931,(R Z4761 u106 106),Z931,Z931⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3859,Z292,Z292⟩,⟨(R u29 Z1044 29),(R (R Z4900 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1845 104),(R (R Z5505 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2670,(R (R Z6783 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z478,Z4198,Z478,Z478⟩,⟨(R u24 Z1223 24),Z5079,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5662 u63 63) u127 127),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2888 u88 88),(R (R (R Z7195 u16 16) u44 44) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z599,(R (R Z4467 u63 63) u127 127),Z599,Z599⟩,⟨Z1409,Z5222,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R (R Z7476 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z607,(R (R Z4509 u63 63) u127 127),Z607,Z607⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨(R u45 Z2304 45),(R Z6026 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z158,Z3619,Z158,Z158⟩,⟨Z941,Z4771,Z941,Z941⟩,⟨(R u29 Z1565 29),Z5368,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨(R u93 Z1082 93),Z4923,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1850 104),(R (R Z5520 u63 63) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2678 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z496,Z4232,Z496,Z496⟩,⟨(R u29 Z1266 29),Z5089,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5674,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u113 Z2933 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7598 u44 44),(R u65 Z31 65)⟩,⟨(R Z692 u16 16),(R (R Z4551 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1430,(R Z5261 u106 106),Z1430,Z1430⟩,⟨Z2329,Z6094,Z2329,Z2329⟩⟩,⟨⟨Z181,Z3675,Z181,Z181⟩,⟨Z983,Z4799,Z983,Z983⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R Z5407 u63 63) u127 127),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2528 49),Z6406,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,(R Z4024 u106 106),Z331,Z331⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4972 u106 106),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1871,(R Z5552 u106 106),Z1871,Z1871⟩,⟨(R u126 Z2762 126),(R Z6873 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z520,(R (R Z4309 u63 63) u127 127),Z520,Z520⟩,⟨Z1331,Z5123,Z1331,Z1331⟩,⟨Z2145,Z5719,Z2145,Z2145⟩,⟨Z3045,(R (R Z7382 u44 44) u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R Z7732 u64 64),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R (R (R Z4672 u63 63) u106 106) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5309 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2395 45),Z6178,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1000 24),Z4826,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1757,Z5438,Z1757,Z1757⟩,⟨(R u49 Z2576 49),Z6558,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4106,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1195 u88 88),(R (R Z5011 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1950 u40 40),(R Z5591 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6994 u44 44),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z548,(R (R Z4365 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1359 u94 94),Z5159,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2220,(R (R Z5785 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u126 Z3195 126),(R (R Z7434 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,(R (R Z7826 u44 44) u64 64),(R u1 Z102 1)⟩,⟨Z907,Z4739,Z907,Z907⟩,⟨(R u93 Z1491 93),Z5334,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2472 104),Z6278,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z276,Z3817,Z276,Z276⟩,⟨Z1029,Z4855,Z1029,Z1029⟩,⟨(R u103 Z1808 103),(R Z5474 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6678,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1212 24),Z5059,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5633 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7100 u44 44),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z568,Z4408,Z568,Z568⟩,⟨Z1392,Z5202,Z1392,Z1392⟩,⟨Z2273,Z5954,Z2273,Z2273⟩,⟨Z3321,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z4514,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1418,Z5237,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z163,Z3635,Z163,Z163⟩,⟨Z959,(R Z4777 u106 106),Z959,Z959⟩,⟨(R u93 Z1582 93),Z5377,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z303,Z3922,Z303,Z303⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R Z6811 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,Z4254,Z506,Z506⟩,⟨(R u93 Z1292 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2068 104),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2946,(R (R Z7294 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R Z7622 u64 64),(R u1 Z36 1)⟩,⟨Z696,(R (R Z4588 u63 63) u127 127),Z696,Z696⟩,⟨Z1434,(R (R Z5276 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u45 Z2334 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,Z3712,Z185,Z185⟩,⟨Z988,Z4804,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4047 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5558 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R Z6932 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z530,Z4314,Z530,Z530⟩,⟨Z1337,Z5133,Z1337,Z1337⟩,⟨(R Z2159 u44 44),(R Z5734 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3049 u124 124),(R (R Z7405 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z7750 u44 44),(R u65 Z68 65)⟩,⟨Z776,(R (R Z4705 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1465 u124 124),Z5317,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6198,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1004,(R Z4831 u106 106),Z1004,Z1004⟩,⟨(R Z1762 u106 106),Z5448,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),Z6578,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,(R (R Z4120 u63 63) u127 127),Z380,Z380⟩,⟨(R Z1199 u88 88),Z5023,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1961 104),Z5599,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2817,(R (R Z7053 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z555,Z4370,Z555,Z555⟩,⟨Z1370,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1370,Z1370⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z7439 u16 16) u80 80),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R (R Z7832 u44 44) u64 64),(R u65 Z116 65)⟩,⟨Z922,Z4747,Z922,Z922⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5340,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u49 Z2490 49),(R (R Z6299 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z284,Z3824,Z284,Z284⟩,⟨(R Z1036 u88 88),(R Z4869 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,(R (R Z5480 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u60 Z2645 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z465,(R Z4164 u106 106),Z465,Z465⟩,⟨(R u24 Z1216 24),(R Z5066 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2015 103),(R (R Z5646 u63 63) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2871,(R (R Z7157 u44 44) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4420 u63 63) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1400,Z5210,Z1400,Z1400⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5971 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3333,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7495,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4526 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1422 60),(R (R Z5246 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2317 109),Z6058,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z167,Z3645,Z167,Z167⟩,⟨Z968,Z4785,Z968,Z968⟩,⟨(R Z1604 u127 127),Z5384,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z321,Z3990,Z321,Z321⟩,⟨(R u24 Z1111 24),Z4947,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,Z5533,Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z6841 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4265,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1307,(R Z5108 u106 106),Z1307,Z1307⟩,⟨(R u104 Z2075 104),(R (R Z5701 u63 63) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z2990 126),(R (R Z7301 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7704 u64 64),(R u1 Z40 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z4602,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1444,(R (R Z5284 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6130,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z992,Z4814,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6498,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4066,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1158 24),(R (R Z4990 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1924,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1924,Z1924⟩,⟨(R u126 Z2775 126),(R (R Z6937 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z539,Z4326,Z539,Z539⟩,⟨Z1347,(R Z5141 u106 106),Z1347,Z1347⟩,⟨Z2209,(R (R Z5746 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z7777 u44 44),Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4717 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1472 29),Z5322,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6218,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨(R u24 Z1008 24),Z4839,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1786 u39 39),Z5455,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4130,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1204 24),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z1966 104),(R (R Z5607 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2829 103),(R (R Z7072 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z559,Z4386,Z559,Z559⟩,⟨Z1382,(R (R Z5189 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2232,(R (R (R Z5842 u63 63) u106 106) u127 127),Z2232,Z2232⟩,⟨(R u126 Z3304 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,Z4755,Z927,Z927⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R Z1040 u88 88),(R (R (R Z4888 u63 63) u106 106) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5498 u63 63) u127 127),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2661,(R (R Z6779 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z473,(R (R Z4188 u63 63) u127 127),Z473,Z473⟩,⟨(R u24 Z1220 24),(R (R Z5072 u63 63) u127 127),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u103 Z2022 103),(R Z5656 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u104 Z2878 104),(R (R Z7191 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z593,Z4450,Z593,Z593⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨(R Z2293 u124 124),Z5990,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3428,(R (R Z7551 u44 44) u64 64),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4538,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1426 60),Z5254,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z175,Z3653,Z175,Z175⟩,⟨Z972,Z4790,Z972,Z972⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5399 u106 106),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2523 49),Z6382,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4004,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1128,Z4961,Z1128,Z1128⟩,⟨(R u104 Z1862 104),(R (R Z5541 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2737,(R Z6864 u44 44),Z2737,Z2737⟩⟩,⟨⟨Z515,(R Z4286 u106 106),Z515,Z515⟩,⟨Z1327,(R (R Z5114 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3008 60),Z7321,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R (R Z7717 u44 44) u64 64),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R (R Z4620 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1451,Z5299,Z1451,Z1451⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6150,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z193,Z3735,Z193,Z193⟩,⟨(R u24 Z996 24),(R Z4819 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1730,(R (R Z5430 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2556 113),(R Z6542 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4086,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,Z5002,Z1187,Z1187⟩,⟨(R Z1945 u40 40),(R (R Z5580 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2779,(R (R Z6943 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z544,Z4336,Z544,Z544⟩,⟨(R Z1354 u94 94),(R Z5150 u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z5760 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,(R (R Z7781 u44 44) u64 64),(R u1 Z92 1)⟩,⟨Z894,Z4733,Z894,Z894⟩,⟨(R u29 Z1476 29),Z5329,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z6251,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z267,Z3810,Z267,Z267⟩,⟨Z1019,Z4849,Z1019,Z1019⟩,⟨(R Z1791 u39 39),(R (R Z5463 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1208 24),(R (R Z5050 u63 63) u127 127),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5619,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2841,(R (R Z7078 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z563,Z4402,Z563,Z563⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨Z3317,(R (R Z7448 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,Z4763,Z932,Z932⟩,⟨(R u29 Z1554 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u29 Z1057 29),Z4907,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,Z5510,Z1846,Z1846⟩,⟨Z2673,(R (R Z6784 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z480,Z4202,Z480,Z480⟩,⟨(R u24 Z1224 24),Z5083,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5667,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2893,(R (R Z7197 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z600,(R (R Z4468 u63 63) u127 127),Z600,Z600⟩,⟨Z1410,Z5223,Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z6010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R Z7477 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R (R Z7484 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z611,(R (R Z4510 u63 63) u127 127),Z611,Z611⟩,⟨Z1415,Z5231,Z1415,Z1415⟩,⟨(R u45 Z2305 45),Z6030,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z954,Z4772,Z954,Z954⟩,⟨(R u29 Z1567 29),Z5369,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R u93 Z1083 93),Z4932,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1851 104),Z5521,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2679 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z497,(R (R Z4250 u63 63) u127 127),Z497,Z497⟩,⟨(R u93 Z1281 93),Z5091,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5675,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u113 Z2934 113),(R Z7258 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z7612 u44 44),(R u65 Z32 65)⟩,⟨(R Z693 u16 16),(R (R Z4552 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1431 60),Z5262,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2330 45),(R Z6098 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3677,Z182,Z182⟩,⟨Z984,Z4801,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5408,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6410,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,⟨(R (R Z1145 u88 88) u94 94),Z4973,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 Z1879 45),Z5553,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2764,(R (R Z6886 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z522,(R (R Z4310 u63 63) u127 127),Z522,Z522⟩,⟨Z1333,(R (R Z5126 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2156,Z5720,Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7398 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z7734 u44 44),(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R (R Z4690 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1462 u124 124),Z5313,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2409 109),Z6182,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1001 24),Z4827,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1759 u106 106),Z5439,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2577 49),Z6562,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4108,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1196 u88 88),(R Z5014 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1951 104),Z5593,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2809 u63 63),(R Z7000 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z550,(R (R Z4366 u63 63) u127 127),Z550,Z550⟩,⟨Z1360,Z5160,Z1360,Z1360⟩,⟨Z2222,(R Z5796 u106 106),Z2222,Z2222⟩,⟨(R u126 Z3196 126),(R (R Z7435 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R (R Z7829 u44 44) u64 64),(R u1 Z103 1)⟩,⟨Z908,Z4740,Z908,Z908⟩,⟨(R u93 Z1493 93),Z5335,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2475 104),(R (R Z6294 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z281,Z3818,Z281,Z281⟩,⟨Z1030,(R (R Z4858 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u103 Z1809 103),Z5475,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z6690,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,⟨(R u24 Z1213 24),Z5061,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2867,Z7101,Z2867,Z2867⟩⟩,⟨⟨Z573,(R (R Z4417 u63 63) u127 127),Z573,Z573⟩,⟨Z1393,(R (R Z5207 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2275,Z5958,Z2275,Z2275⟩,⟨Z3323,(R (R Z7455 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z615,Z4515,Z615,Z615⟩,⟨Z1419,Z5238,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z164,Z3639,Z164,Z164⟩,⟨Z960,Z4779,Z960,Z960⟩,⟨(R u93 Z1590 93),Z5378,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3976,Z308,Z308⟩,⟨(R u24 Z1106 24),Z4940,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1855 104),Z5528,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2705,(R Z6817 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R Z507 u106 106),Z4256,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1293 93),Z5103,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2069 104),Z5693,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 Z2949 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R Z7629 u64 64),(R u1 Z37 1)⟩,⟨Z715,(R Z4595 u106 106),Z715,Z715⟩,⟨Z1440,(R Z5278 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6114,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z989,Z4808,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4048 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1154 24),Z4980,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),(R Z5566 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2771 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨Z1341,(R (R Z5137 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2160 u44 44),(R (R (R Z5737 u63 63) u106 106) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7406 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R (R Z7753 u44 44) u64 64),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4706 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5318,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2421 109),(R Z6206 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨Z1005,Z4833,Z1005,Z1005⟩,⟨(R Z1763 u106 106),Z5449,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),Z6582,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4122,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1200,Z5024,Z1200,Z1200⟩,⟨(R u104 Z1962 104),(R Z5601 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u103 Z2819 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,Z4374,Z556,Z556⟩,⟨Z1375,(R (R Z5182 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2229,(R (R Z5806 u63 63) u127 127),Z2229,Z2229⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (R Z7440 u16 16) u80 80),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7841 u64 64),(R u65 Z117 65)⟩,⟨Z923,(R (R Z4750 u63 63) u127 127),Z923,Z923⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,⟨(R Z1037 u88 88),Z4871,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,(R Z5489 u106 106),Z1822,Z1822⟩,⟨(R u60 Z2646 60),Z6735,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z466,Z4170,Z466,Z466⟩,⟨(R u24 Z1217 24),Z5067,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2016 103),(R (R Z5649 u63 63) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u104 Z2872 104),(R Z7169 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z589 u44 44),Z4426,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1401,Z5211,Z1401,Z1401⟩,⟨(R Z2290 u106 106),Z5974,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3335,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R Z7500 u64 64),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4529,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1423 60),Z5247,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z172,Z3647,Z172,Z172⟩,⟨Z969,Z4787,Z969,Z969⟩,⟨Z1606,(R (R Z5389 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z6366,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3992,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1114,Z4948,Z1114,Z1114⟩,⟨Z1859,(R Z5535 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z6847 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4274,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨(R u104 Z2076 104),(R (R Z5704 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7305 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7712 u44 44),(R u1 Z41 1)⟩,⟨(R Z722 u94 94),Z4604,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1445,(R Z5293 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z190,Z3719,Z190,Z190⟩,⟨Z993,Z4815,Z993,Z993⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6510,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,⟨Z1160,Z4991,Z1160,Z1160⟩,⟨Z1930,Z5573,Z1930,Z1930⟩,⟨Z2776,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z541,Z4332,Z541,Z541⟩,⟨Z1348,Z5143,Z1348,Z1348⟩,⟨(R Z2210 u44 44),(R (R Z5749 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3067 60),(R (R Z7412 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R Z7778 u44 44),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4718 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),Z5323,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6226,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨Z1009,Z4840,Z1009,Z1009⟩,⟨(R Z1787 u39 39),(R Z5457 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6630 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1205 24),Z5043,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1969,(R Z5610 u106 106),Z1969,Z1969⟩,⟨(R u103 Z2832 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z560,Z4388,Z560,Z560⟩,⟨Z1383,Z5193,Z1383,Z1383⟩,⟨Z2235,(R Z5843 u106 106),Z2235,Z2235⟩,⟨(R u126 Z3305 126),(R (R Z7444 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,Z4757,Z928,Z928⟩,⟨(R u29 Z1506 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2498 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z290,Z3856,Z290,Z290⟩,⟨(R Z1041 u88 88),(R (R Z4893 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5499,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2664,(R (R Z6780 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z475,Z4190,Z475,Z475⟩,⟨(R u24 Z1221 24),Z5074,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2029 103),Z5658,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2880 104),(R (R Z7192 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z594,Z4454,Z594,Z594⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨(R (R Z2294 u106 106) u124 124),Z5994,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3353,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4539,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,(R (R Z5257 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3656,Z176,Z176⟩,⟨Z979,Z4794,Z979,Z979⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z5402 u63 63) u106 106) u127 127),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z4006,Z328,Z328⟩,⟨Z1131,(R (R Z4965 u63 63) u127 127),Z1131,Z1131⟩,⟨(R u104 Z1863 104),Z5546,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2750,(R Z6865 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z517,Z4294,Z517,Z517⟩,⟨Z1328,Z5116,Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),(R Z7346 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7722 u64 64),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R Z4654 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1453,(R (R Z5302 u63 63) u127 127),Z1453,Z1453⟩,⟨Z2382,Z6154,Z2382,Z2382⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z997,Z4821,Z997,Z997⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6546,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z4087,Z347,Z347⟩,⟨Z1190,(R Z5005 u106 106),Z1190,Z1190⟩,⟨(R Z1946 u40 40),(R (R Z5583 u63 63) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 Z2780 126),(R (R Z6944 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨(R Z1355 u94 94),Z5153,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2217,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7420 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R Z7820 u44 44),(R u1 Z99 1)⟩,⟨Z904,Z4735,Z904,Z904⟩,⟨(R u29 Z1483 29),Z5330,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6254,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z268,Z3811,Z268,Z268⟩,⟨Z1023,Z4850,Z1023,Z1023⟩,⟨(R u103 Z1796 103),Z5464,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),Z6662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1209 24),(R (R Z5053 u63 63) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5620,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u24 Z2844 24),(R (R Z7079 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z564,Z4405,Z564,Z564⟩,⟨Z1389,Z5197,Z1389,Z1389⟩,⟨Z2239,(R (R Z5856 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3318,(R (R Z7450 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z933,(R (R Z4767 u63 63) u127 127),Z933,Z933⟩,⟨(R u29 Z1555 29),Z5363,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z5514 u106 106),Z1847,Z1847⟩,⟨(R Z2675 u124 124),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z486,Z4206,Z486,Z486⟩,⟨(R u24 Z1226 24),Z5084,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5668,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u113 Z2921 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z601,Z4470,Z601,Z601⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨(R u45 Z2300 45),Z6014,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40566 ok40566)
