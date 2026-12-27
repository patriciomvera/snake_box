import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32012 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195235) (lf 891820483057057840) (lf 90119)) (node (lf 466993) (lf 1179760) (lf 466993) (lf 466993)) (node (lf 57729796874311) (lf 11543363628) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 138004279394352) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 878307490923020316) (lf 9076897063737167347768) (lf 95118293049477)) (node (lf 3691421747) (lf 954846689524023320) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 12080234548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992464) (lf 1130537660848177232) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 30238650343447) (lf 5235081283) (lf 9003083079038570184784) (lf 30238650343447)) (node (lf 35737953558553) (lf 85769423749148) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 7516831816) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224653533) (lf 7969669061156398088212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282651873428) (lf 783713206245113886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 86866519457822) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 9003074039953478221846) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3424633) (lf 1098992666072973360) (lf 106501)) (node (lf 59926672416805) (lf 711652308840333336) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 98967723868206) (lf 7181279307) (lf 7181279307)) (node (lf 15638249700) (lf 1130531062167699512) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938911367) (lf 86866519416862) (lf 1153035866970128452) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 1008889886931681304) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 1135007169977581622) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 140754334580840) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 117653516173379) (lf 1153056759033544792) (lf 118208171532435)) (node (lf 106115288703129) (lf 8265105201110486532124) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 7516831820) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443))) (node (node (lf 6509813785) (lf 1008900884195442732) (lf 6509813785) (lf 6509813785)) (node (lf 864796144030826654) (lf 8265105202209998159902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517712) (lf 1130537656821645332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227973) (lf 1044925280483147812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 86871082819614) (lf 140753326932016) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 94568200896536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 11677564974) (lf 44535523106831) (lf 44535523106831)) (node (lf 59930162339885) (lf 1062957274601717828) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161207443) (lf 107213927055404) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 86871887822876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 105560633049152) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 1153022669072302092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972893719) (lf 15033172035) (lf 5972893719) (lf 5972893719)) (node (lf 1548467) (lf 774706004842872862) (lf 1548467) (lf 1548467)) (node (lf 1007699) (lf 15033172046) (lf 1007699) (lf 1007699)) (node (lf 3391773) (lf 738672805482364950) (lf 3391773) (lf 3391773))) (node (node (lf 29140078338053) (lf 1008906381753581622) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 3490125) (lf 9003074047650059616292) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11476787339) (lf 1179715) (lf 8781587028970692018232) (lf 11476787339)) (node (lf 1071961176664260774) (lf 8264961083723387158552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 864790089333997620) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040935654) (lf 1071965571220619334) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516339658901) (lf 12080144436) (lf 1153051260267364422) (lf 99516339658901)) (node (lf 101717107859607) (lf 98966515908636) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 9298113881832055013440) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825528) (lf 140747018207246) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118757524684948) (lf 954846693550620696) (lf 118757524684948) (lf 118757524684948)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 138552827412566) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457325) (lf 9076680872263355498518) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981061849222) (lf 116557896908876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 94563100852268) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 3473751) (lf 8560262118987189125158) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1071964470836232240) (lf 1138821)) (node (lf 1400875) (lf 6420169582758764707864) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 9298113870836938735660) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 130850138996784) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 107212853329948) (lf 7969885260326791331908) (lf 774704907278172292)) (node (lf 12148170899) (lf 10201169944) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 117659824472116) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312604388730732592) (lf 1130534362850115672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47832447049751) (lf 589891) (lf 8707908156658962727000) (lf 47832447049751)) (node (lf 4362543157) (lf 954848888547278876) (lf 4362543157) (lf 4362543157)) (node (lf 48934106505241) (lf 1135023662652096584) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513899808129212) (lf 9076545763175022510100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080563215) (lf 86871082893342) (lf 2080563215) (lf 2080563215)) (node (lf 4362592311) (lf 963857187447865374) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 1071941932995690510) (lf 6510338127) (lf 6510338127)) (node (lf 3391803) (lf 1153056754604359702) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1062968266563715120) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 7895918115857467949080) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 864786791067549742) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 891820486613844036) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908614) (lf 1008893184392585246) (lf 9002983993249698086980) (lf 783713206245908614)) (node (lf 134702591025331) (lf 138548666662936) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 954863184077553718) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 1108016358472204398) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 639043) (lf 1153051262549065832) (lf 118209782210711)) (node (lf 101717040857240) (lf 123155772080156) (lf 101717040857240) (lf 101717040857240)) (node (lf 123159866687700) (lf 14227767372) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 8560262109091584475156) (lf 3514795) (lf 3514795))) (node (node (lf 6510092317) (lf 819750799357165614) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744825) (lf 1008893185466564638) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 85222217875478) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211591) (lf 140748494602276) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 9664266275) (lf 140753998102576) (lf 13355835527)) (node (lf 26941189316623) (lf 95667712540696) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 954858786031042606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801122323) (lf 94565516730412) (lf 1153035867104346182) (lf 46732801122323)) (node (lf 1499191) (lf 774704905331245084) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 954868679756578880) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 9003056020057410568204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825410069) (lf 16912449603) (lf 3825410069) (lf 3825410069)) (node (lf 1564851) (lf 783713201681711134) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 963886876006727764) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 1062931982679670806) (lf 3522845) (lf 3522845))) (node (node (lf 810742502000967812) (lf 105562780581952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 819749695013699628) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1098968479434702884) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 828753594659766310) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155085) (lf 878288798956634136) (lf 8560262128882793775160) (lf 1155085)) (node (lf 3288719405) (lf 864774696439644184) (lf 3288719405) (lf 3288719405)) (node (lf 15034097808) (lf 864790092018352180) (lf 15034097808) (lf 15034097808)) (node (lf 16040902830) (lf 1107994368239648838) (lf 16040902830) (lf 16040902830))) (node (node (lf 117110136316053) (lf 1135007169977540662) (lf 1153055658313941062) (lf 117110136316053)) (node (lf 135801968320663) (lf 9297978754052024352796) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 117660629778496) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 9076626824669780443150) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 10201727000) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 7084369466302363254814) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 16912449648) (lf 8389402717) (lf 8389402717)) (node (lf 3408175) (lf 1153030366324899862) (lf 3408175) (lf 3408175))) (node (node (lf 7046750245) (lf 116557896908878) (lf 7046750245) (lf 7046750245)) (node (lf 98531217785703672605851654) (lf 1008900880974020652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 3440987) (lf 9003056034351061729318) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 972886377069330480) (lf 1138823)) (node (lf 15772000427) (lf 702645109988229144) (lf 15772000427) (lf 15772000427)) (node (lf 5973286981) (lf 117659287601196) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 138005219033136) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 10469531676) (lf 9076689904751377694788) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 7896161310237346398232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 12080513076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 116561319460940) (lf 1153049062452035672) (lf 118207768879251)) (node (lf 466997) (lf 10469605404) (lf 466997) (lf 466997)) (node (lf 53332287332377) (lf 14362001480) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249042624) (lf 1107966880112836628) (lf 17249042624) (lf 17249042624))) (node (node (lf 999886538786652302) (lf 86871083188254) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 954849988058923038) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1130494775867523092) (lf 6375989279) (lf 6375989279)) (node (lf 3408193) (lf 8560036937906308562980) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 140751984590896) (lf 13221798021)) (node (lf 130303739125901) (lf 6715389545532692463640) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 864786793483468846) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 972885277557686299) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237388) (lf 13087522846) (lf 9003056050843736145988) (lf 114358941237388)) (node (lf 103916265447573) (lf 711654507863588892) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 123157516910646) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513849524) (lf 140754334695542) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551489900690) (lf 1135023662652096579) (lf 1153055660595642472) (lf 7896026205551489900690)) (node (lf 499739) (lf 6420241643651337650206) (lf 499739) (lf 499739)) (node (lf 123159866671256) (lf 15033172044) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227913) (lf 1153040261795479572) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 95667176210478) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 138549069316126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 1107967979960582166) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375433) (lf 9002839860469435924516) (lf 3375433) (lf 3375433)))) (node (node (node (lf 891803995751956615) (lf 9664299075) (lf 8560172056890246201400) (lf 891803995751956615)) (node (lf 91276186993368266130636814) (lf 810731500911099928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 117659421818926) (lf 44535523156041) (lf 44535523156041)) (node (lf 138554371817644) (lf 140754334285892) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 46732801187861) (lf 1008901980485607470) (lf 9076770970644182138950) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 783712104586002460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 12885524544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913337) (lf 6125057700878335901710) (lf 7986913337) (lf 7986913337))) (node (node (lf 466969) (lf 774702708455473176) (lf 466969) (lf 466969)) (node (lf 1466539) (lf 783713204097630238) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 123159530176596) (lf 1827027) (lf 1827027)) (node (lf 3178785) (lf 7969822184643240591382) (lf 3178785) (lf 3178785))) (node (node (lf 8412526040113556504708) (lf 1135012668878323776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 864785691287486508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 91269867372582) (lf 1892515) (lf 1892515)) (node (lf 3375445) (lf 1098969576328527910) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887797112474035109892) (lf 107212584845336) (lf 9076770962947600744504) (lf 9887797112474035109892)) (node (lf 7583703087) (lf 8265006119719660945432) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1008905279020531764) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 140754334302278) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 105558217089088) (lf 1153040265822011472) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 864776895597117468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 12885819456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 8781623034677966864398) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 85771571232796) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 864777994974527518) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 85221546786828) (lf 6241820701) (lf 6241820701)) (node (lf 3326257) (lf 1153035863883120662) (lf 3326257) (lf 3326257))) (node (node (lf 466983) (lf 1008922874427998292) (lf 466983) (lf 466983)) (node (lf 117661100425350) (lf 954857684640301100) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443547813) (lf 107762541953072) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 1153052357631524902) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3539313) (lf 972891874627551280) (lf 1597579)) (node (lf 8633859947400709554314) (lf 85772107743256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047159881) (lf 1135001672419770412) (lf 7047159881) (lf 7047159881)) (node (lf 925801) (lf 1130512370469748792) (lf 925801) (lf 925801))) (node (node (lf 87420906365063) (lf 810734798842003486) (lf 8707800059272789360708) (lf 87420906365063)) (node (lf 64325255864357) (lf 116558433779736) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 8265006136212335362102) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 1108013062084804712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 138546787221571) (lf 9076870059731589120088) (lf 100615582834823)) (node (lf 466969) (lf 7896161312436369653788) (lf 466969) (lf 466969)) (node (lf 6510288969) (lf 138546787516488) (lf 6510288969) (lf 6510288969)) (node (lf 141304157438144) (lf 7674728321559367811092) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 2080612377) (lf 819749699845537836) (lf 2080612377) (lf 2080612377)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 123160269340830) (lf 1130522263658627092) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522881) (lf 1153012775078117412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3539325) (lf 1108013059601662000) (lf 319495)) (node (lf 846771849111306380) (lf 7895981166252251250712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 1008901980485648430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 1044942872669356059) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10134659219) (lf 819749694678155308) (lf 9076870048736472842308) (lf 10134659219)) (node (lf 134702591025301) (lf 7895918118056491204636) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 105558217130048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896983) (lf 1098955282677366796) (lf 7986896983) (lf 7986896983))) (node (node (lf 1253401) (lf 14362001475) (lf 9076897093423981297774) (lf 1253401)) (node (lf 417835) (lf 774706002561171486) (lf 417835) (lf 417835)) (node (lf 761883) (lf 14227767374) (lf 761883) (lf 761883)) (node (lf 3162383) (lf 1153051256911921172) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 1135006071808557108) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 783720900679024684) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 137999715532836) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375437) (lf 8707908128071660404772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 80396297311661228071944203) (lf 123154966773827) (lf 8560181064089500958776) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 9297969744653746339864) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 11677859886) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 1044943973456347206) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339626131) (lf 954870335466537012) (lf 9003056051943247773766) (lf 99516339626131)) (node (lf 135802102669491) (lf 810733700068573212) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 1135012667535769664) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597337) (lf 1153012773601722382) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507029) (lf 864774701003046936) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056363) (lf 810734799445983262) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 9298167937122211463254) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 7674728322658879438870) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 117657408553032) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561454579844) (lf 7896071249239915102252) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990851) (lf 1130512369261789222) (lf 1990851) (lf 1990851)) (node (lf 3539285) (lf 7969876236634862157862) (lf 3539285) (lf 3539285)))) (node (node (node (lf 95118293049483) (lf 10201096216) (lf 9003056044246666379320) (lf 95118293049483)) (node (lf 62126769446957) (lf 1008889885857742872) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309199059) (lf 954862082686812212) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 1130531063778312272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 1135012667535679552) (lf 9076843033735778336848) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 864776897878818844) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 123151745384520) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050138345532) (lf 9003083042754686468110) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663780156267462668) (lf 1008892088102420508) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 8265006123018195828766) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1071941932861472780) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 1153040261929697302) (lf 3506485) (lf 3506485))) (node (node (lf 7046832165) (lf 123154966904928) (lf 7046832165) (lf 7046832165)) (node (lf 44535120453701) (lf 1135001672419475500) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 138002668585008) (lf 7449927751) (lf 7449927751)) (node (lf 3490145) (lf 1062950674377408560) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 936856480001851440) (lf 155659)) (node (lf 7046897713) (lf 16912613500) (lf 7046897713) (lf 7046897713)) (node (lf 5436416071) (lf 7896161321232462676012) (lf 5436416071) (lf 5436416071)) (node (lf 15638257863) (lf 129752774836272) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 85766739353628) (lf 1153055657374416952) (lf 702640716170477700)) (node (lf 3557187603) (lf 963853888912982040) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992432) (lf 1044953871208480856) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47830836387863) (lf 116553870278723) (lf 9076870055333542608976) (lf 47830836387863)) (node (lf 4362543159) (lf 1134992876326420508) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 639048) (lf 6510288983) (lf 6510288983)) (node (lf 141304224653501) (lf 8707538824106122330132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873420) (lf 819742003264143390) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091053) (lf 86868935376926) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 882783600545136654) (lf 16980353181) (lf 16980353181)) (node (lf 3506487) (lf 9076870023447705403414) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1107999865461932080) (lf 4630618117)) (node (lf 59926672416781) (lf 711652309108768792) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 7896026214343152943150) (lf 5167996939) (lf 5167996939)) (node (lf 15638249700) (lf 1071957876786708536) (lf 15638249700) (lf 15638249700))) (node (node (lf 711647915559436422) (lf 86866653634590) (lf 8560262135479863541828) (lf 711647915559436422)) (node (lf 93091568025198314593222676) (lf 123155503644696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 12214403126) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 1071986461069115419) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 13087146062) (lf 8781713156148537688168) (lf 118209782145171)) (node (lf 864792845495992472) (lf 963856089681149980) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441764505) (lf 639052) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 8560226080294565445652) (lf 3416479) (lf 3416479))) (node (node (lf 6510092319) (lf 94567664582700) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 963857189192777758) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 140754333892628) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293509) (lf 1062939679261065252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 94567664214060) (lf 1108016358136594480) (lf 4765048839)) (node (lf 1062952877763625100) (lf 7084333434206809341976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232104501263) (lf 963865983540903982) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792233005) (lf 1130533261996294212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 107213927071788) (lf 8707800060372300988486) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 774704902646890524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1135012667535720512) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 8560172032700990390284) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825410071) (lf 15033983072) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 9297933719155262193694) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 138546787516494) (lf 614427) (lf 614427)) (node (lf 3440925) (lf 8560027923010472411158) (lf 3440925) (lf 3440925))) (node (node (lf 55528894341157) (lf 12214992950) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 810742498443296812) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349)) (node (lf 3539277) (lf 9076861023945032040484) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13624270987) (lf 1597584) (lf 9002947957855609290808) (lf 13624270987)) (node (lf 1071952929991475342) (lf 9297978751853001097240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 864790089602433076) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 1130534361642156102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525703317) (lf 13087703092) (lf 9076870049835984470086) (lf 117108525703317)) (node (lf 135802102669479) (lf 819740898920677404) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 116561118134336) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862694456) (lf 7969822180245194080270) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118759605084310) (lf 1008889889079164952) (lf 118759605084310) (lf 118759605084310)) (node (lf 4362575901) (lf 810734801861902366) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1135030259722092640) (lf 1810525) (lf 1810525)) (node (lf 3506477) (lf 1153029266813255702) (lf 3506477) (lf 3506477))) (node (node (lf 8486322024707295297670) (lf 9664593996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 94563235069996) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645)) (node (lf 3490135) (lf 8781623047872106397734) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1098986069003108400) (lf 1204357)) (node (lf 3154485291) (lf 7084252369413516525592) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 116559775957036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 138004682096688) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523460) (lf 954848888547205148) (lf 8560181070686570725444) (lf 774704907479523460)) (node (lf 16308936883) (lf 963853888912998424) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1130537661385048152) (lf 1990771) (lf 1990771))) (node (node (lf 84022336846697872777953286) (lf 1597512) (lf 8781695132953935151192) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 963856087936237596) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 14227767368) (lf 5973401625) (lf 5973401625)) (node (lf 9335178535360133824700) (lf 1044916484390125588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572064459407374) (lf 86871082909726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 86868935409694) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1071934784895041550) (lf 6510338079) (lf 6510338079)) (node (lf 3522875) (lf 747687701318516772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1071975465952673840) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 8264852997332330070040) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 864786791201767470) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 1134993975837745182) (lf 1153040265016705092) (lf 783713206178758790)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 116560447045686) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 140754334629998) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145159) (lf 1597518) (lf 9076870068527682142312) (lf 118209782145159)) (node (lf 105565532897432) (lf 1134992876326748188) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627905638552) (lf 14362001484) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3547567) (lf 8707836061681529323540) (lf 3547567) (lf 3547567))) (node (node (lf 6510092313) (lf 864786795630952494) (lf 6510092313) (lf 6510092313)) (node (lf 141300197728441) (lf 123155906297886) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474265) (lf 882787998591647766) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227975) (lf 8560118002699601379364) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 10939924552) (lf 7305793459875714990136) (lf 11208417415)) (node (lf 61026184060967) (lf 6715425574329711493144) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 116559910174766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817700) (lf 1130538759554515012) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 29139004497941) (lf 107213927350316) (lf 8560262136579375169606) (lf 29139004497941)) (node (lf 31339772698647) (lf 94568469331996) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 963875879145537600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805122822326) (lf 9076842996352382992396) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5972893717) (lf 16913031292) (lf 5972893717) (lf 5972893717)) (node (lf 1564843) (lf 783713201815928862) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 117661971955796) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 1071939182068629526) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631049378) (lf 954868683783176256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1107975678689460260) (lf 1925351) (lf 1925351)) (node (lf 3490127) (lf 972868784883105830) (lf 3490127) (lf 3490127)))) (node (node (node (lf 42334217674763) (lf 864774695835664408) (lf 8707836081472738623544) (lf 42334217674763)) (node (lf 35737416622125) (lf 864774696573861912) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712272) (lf 9298023803242437673012) (lf 1712272) (lf 1712272)) (node (lf 131407344877742) (lf 1130538759688732742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 12214362166) (lf 8560262142076933308496) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1008911877164236864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 8560172033800502018062) (lf 2072827) (lf 2072827))) (node (node (lf 221195) (lf 711654512695427100) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 7822239229252087496734) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 698136016963354636) (lf 6510321693) (lf 6510321693)) (node (lf 3457327) (lf 8560226081394077073430) (lf 3457327) (lf 3457327))) (node (node (lf 3825606695) (lf 123154966773838) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 94565516771372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 140754334040102) (lf 15906676933) (lf 15906676933)) (node (lf 3473755) (lf 1153049059096592422) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1044943972181000240) (lf 1204359)) (node (lf 11745452171) (lf 7895909108658213191704) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 1008900882047959084) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 17181925424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105863866925062) (lf 13087506460) (lf 1153030369411907652) (lf 9961593105863866925062)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 138550545711156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 123151745384515) (lf 8781713147352444665944) (lf 87421443301511)) (node (lf 3825639449) (lf 954848888547295260) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 123152819290184) (lf 5973385289) (lf 5973385289)) (node (lf 141304157438144) (lf 7969822183543728963604) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459926) (lf 1134993977180651550) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 86868935426078) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 85222083657748) (lf 15101321431) (lf 15101321431)) (node (lf 3440961) (lf 8781397866791225835556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882795696851353733) (lf 3441021) (lf 1062977062656868400) (lf 882795696851353733)) (node (lf 130304812884133) (lf 7084324427007554584600) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 9298023799943902789678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 972885282054144068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13959831694) (lf 783720904101576748) (lf 9076843027138708570180) (lf 13959831694)) (node (lf 134702859493557) (lf 711654508132024348) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 1135007169977909302) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 9076545758776975998988) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026202252887867526) (lf 1135023667417153620) (lf 1153056760107286632) (lf 7896026202252887867526)) (node (lf 1007677) (lf 6641602572536254922782) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 917580) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 8781695095570539806740) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 11678122030) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 7084333445201925619756) (lf 140750441922748) (lf 140750441922748)) (node (lf 1013431976714764496) (lf 747687708499165220) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408201) (lf 8560181053094384680996) (lf 3408201) (lf 3408201)))) (node (node (node (lf 598041) (lf 9664315459) (lf 1153029269094957112) (lf 598041)) (node (lf 91277957943850287122169894) (lf 810731501045317656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1008901981559586862) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598572) (lf 936857584546742342) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657363) (lf 11677491246) (lf 1153040265150922822) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 95667980976156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 954868679756595264) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 8560027918612425900046) (lf 7986815065) (lf 7986815065))) (node (node (lf 729113) (lf 783709907710230552) (lf 729113) (lf 729113)) (node (lf 1466523) (lf 9297942726354516951070) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1135023662652325972) (lf 1827019) (lf 1827019)) (node (lf 3244321) (lf 9076626829067826954262) (lf 3244321) (lf 3244321))) (node (node (lf 3691372583) (lf 12886081600) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115941660810297348) (lf 864785691555921964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 137999849750566) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 140748628820006) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121270128132100) (lf 83567984533528) (lf 1153040264211398712) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 864774698855563288) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 98963563282484) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 972891874627551259) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 107215269249088) (lf 8707908152260916215888) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 138551351017536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347548) (lf 9002983963562884136974) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 85771571265564) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 864777995108745246) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 828747552983023628) (lf 8389369933) (lf 8389369933)) (node (lf 3375413) (lf 8560262110191096102934) (lf 3375413) (lf 3375413))) (node (node (lf 860199) (lf 1135023663994601556) (lf 860199) (lf 860199)) (node (lf 126457193447558) (lf 963864884029259820) (lf 126457193447558) (lf 126457193447558)) (node (lf 15369543845) (lf 138001863180336) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 9076897053841562697766) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1044949469739221040) (lf 1597587)) (node (lf 26941055131685) (lf 6346391613663047041048) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 11543642156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584161865) (lf 1130517868027969592) (lf 7584161865) (lf 7584161865))) (node (node (lf 96216999387271) (lf 864777994370547742) (lf 8781587035567761784900) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 963853890657894424) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771155) (lf 105565330604086) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 622659) (lf 1153052360986968152) (lf 118207768879239)) (node (lf 106115288719541) (lf 954848890426392604) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 917576) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075))) (node (node (lf 4362330141) (lf 864785696119324716) (lf 4362330141) (lf 4362330141)) (node (lf 12819292335) (lf 954849989938020382) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 828752495148138532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3383707) (lf 140753058463792) (lf 581639)) (node (lf 1062952877763674276) (lf 8264916047727113371672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 11677532206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 1044942876092203076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 864785690951942188) (lf 1153052359644790852) (lf 12013707411)) (node (lf 134702322458773) (lf 8264852999531353325596) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 954868679756546112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798679) (lf 1107962482066325516) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 14362894422) (lf 1153055660998295662) (lf 1677910037)) (node (lf 1007667) (lf 7822194193255813709854) (lf 1007667) (lf 1007667)) (node (lf 778323) (lf 117655261069390) (lf 778323) (lf 778323)) (node (lf 3211535) (lf 9076870022348193775636) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 12080775220) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 95669054717996) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 828752501791981604) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391821) (lf 8781695104366632828964) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597722763) (lf 9664593987) (lf 9076689898154307928120) (lf 9597722763)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 138550143057966) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076637231) (lf 1130531063107223622) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108525670547) (lf 1008905279020490804) (lf 9076843028238220197958) (lf 117108525670547)) (node (lf 105015777091751) (lf 8264952078723155656732) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 12885540928) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 828740400520232974) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007063) (lf 83572547977240) (lf 119309428007063) (lf 119309428007063)) (node (lf 9224227824150015983770) (lf 810734799580200990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 123159664394326) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 8560172038198548529174) (lf 3375405) (lf 3375405))) (node (node (lf 819750800901554310) (lf 123154966773832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125357547602052) (lf 8265006130714777223212) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 1130517866820010022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359063) (lf 8560181054193896308774) (lf 3359063) (lf 3359063)))) (node (node (node (lf 86321394720901) (lf 13087473688) (lf 9076843020541638803512) (lf 86321394720901)) (node (lf 7583834161) (lf 83570400493592) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 98963563315252) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 1062963868517138459) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 12885450816) (lf 1153049061915164752) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 105563585773596) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 7516815432) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852565098911132447113276) (lf 1153052356020912142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 1134992877669023772) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 864777997390446622) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1098955282677194764) (lf 16980386013) (lf 16980386013)) (node (lf 3522869) (lf 8781695096670051434518) (lf 3522869) (lf 3522869))) (node (node (lf 466981) (lf 1135030261064368224) (lf 466981) (lf 466981)) (node (lf 48933166964805) (lf 11543347244) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 118757658394672) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 1071957873766367280) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 972885277557686320) (lf 77978150488493595035746308)) (node (lf 860209) (lf 5829873772398985314328) (lf 860209) (lf 860209)) (node (lf 57730333745223) (lf 8265096202707324796972) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 138004547862576) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 85767007789084) (lf 1153056756886061112) (lf 774698310208405636)) (node (lf 7717953587) (lf 83570400526360) (lf 7717953587) (lf 7717953587)) (node (lf 48933972369477) (lf 116560312827956) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510795824) (lf 1130531064315183192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47832447000599) (lf 123158389325896) (lf 1153052360450097232) (lf 47832447000599)) (node (lf 466999) (lf 10469572636) (lf 466999) (lf 466999)) (node (lf 53332287348761) (lf 1008922871206674504) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131228) (lf 1153003977911222292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 864777999537930270) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 10603790366) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 1130511268139532302) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 9076897045045469675542) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 140751447654448) (lf 4630683653)) (node (lf 59926403915789) (lf 711652309242986520) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 100067235512366) (lf 15772246155) (lf 15772246155)) (node (lf 1908966) (lf 140754334187576) (lf 1908966) (lf 1908966))) (node (node (lf 783705509597364358) (lf 107212987547678) (lf 8707836088069808390212) (lf 783705509597364358)) (node (lf 101716973740197) (lf 1134990677303492632) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007239381) (lf 12214435894) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329169461) (lf 1071986464089030764) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 138546787237955) (lf 9003074085033454960744) (lf 100615985488007)) (node (lf 105565532897460) (lf 117658213859356) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509721) (lf 116555749425228) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 8707800032884510294036) (lf 3449251) (lf 3449251))) (node (node (lf 4362313753) (lf 1135001673762045996) (lf 4362313753) (lf 4362313753)) (node (lf 4362543153) (lf 9298122870339612098590) (lf 4362543153) (lf 4362543153)) (node (lf 141302345490649) (lf 738675561106538518) (lf 141302345490649) (lf 141302345490649)) (node (lf 3342661) (lf 1071946878650023972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 98965710725172) (lf 140753461166128) (lf 10134610055)) (node (lf 1433647) (lf 783709903281045528) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 95665028448302) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 1071964473856475204) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 954857684640227372) (lf 8781587036667273412678) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 774704902915325980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 12885491776) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 8560262104693537964044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5972893719) (lf 138546787516483) (lf 5972893719) (lf 5972893719)) (node (lf 1548443) (lf 94568603549726) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 917582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 882787994900496406) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 105562780532800) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1071946881670430756) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 1153051257985663012) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624500363) (lf 878287699444989976) (lf 9076734934150581715000) (lf 13624500363)) (node (lf 1071961176664260750) (lf 100065759117336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771784) (lf 864790089736650804) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131407344877742) (lf 1130537660177088582) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 100060658950198) (lf 1153052359779008582) (lf 99516071190661)) (node (lf 135802102669463) (lf 819740899323330588) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 963875880890449984) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338057388088) (lf 8781478919489890746382) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118759605084308) (lf 83572548304920) (lf 118759605084308) (lf 118759605084308)) (node (lf 8389140541) (lf 9297969747952281223198) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 15033303136) (lf 6510321749) (lf 6510321749)) (node (lf 3522861) (lf 7674737329858134196246) (lf 3522861) (lf 3522861))) (node (node (lf 3288653861) (lf 138548129792076) (lf 3288653861) (lf 3288653861)) (node (lf 43435608825863) (lf 954857684640268332) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 9002983976757023670310) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 140750642249776) (lf 1335429)) (node (lf 11745468587) (lf 702645109585575960) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 8265105209906579554348) (lf 5436416069) (lf 5436416069)) (node (lf 16577781959) (lf 134150821412912) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 85769423708188) (lf 8707755023276515573828) (lf 1171471)) (node (lf 12282388627) (lf 83570400542744) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 123157382692916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 1130538760896692312) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 13086867532) (lf 9003056061838852423768) (lf 87421443301523)) (node (lf 4362543157) (lf 85769423781916) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 117655261069384) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224555201) (lf 1071938082557001748) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 105014031999119) (lf 954849992085504030) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 1134993975838081054) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 1130534357884059662) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 1098997064119550000) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 711652311524687896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 7822284274044454305838) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 936856485035114564) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 1134993975838007326) (lf 8707908145663846449220) (lf 114908697059469)) (node (lf 134702322573461) (lf 6420178592157042720796) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 8265105215404137693238) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 1130538762775740532) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6715326495144419672198) (lf 1008922871206674499) (lf 1153052362060709992) (lf 6715326495144419672198)) (node (lf 105565532881048) (lf 10469900316) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311374647448) (lf 123152819290188) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178761) (lf 8781623037976501747732) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471254331416) (lf 95667175882798) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 106115624304824) (lf 1134993975838375966) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474257) (lf 1044920335768289302) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293511) (lf 8707691955289546227748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 9664266307) (lf 7674728341350577111096) (lf 13355901063)) (node (lf 61026184060943) (lf 7084360455804573614104) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 8265105211006091182126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 140750642962500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46731190542357) (lf 1135001672419401772) (lf 8707836089169320017990) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 7084333436405832597532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 105560633081920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 1153051256375050252) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410069) (lf 702645114417414168) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 7822203200455068467230) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1008922872280514644) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 1107967979624464406) (lf 3440927) (lf 3440927))) (node (node (lf 1026915284114751620) (lf 1008911879311720512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 819749697698054188) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1107975676541976612) (lf 1990887) (lf 1990887)) (node (lf 3539279) (lf 1044926379994775590) (lf 3539279) (lf 3539279)))) (node (node (node (lf 42334217674757) (lf 878307490654584856) (lf 8781623057767711047736) (lf 42334217674757)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 15034097808) (lf 105565196386356) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946281) (lf 140750777180230) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 13087719478) (lf 8707836094666878156880) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 864776895194464284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 8560181040999756775438) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 783712106733486108) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 100066161770526) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 738675560435449868) (lf 6241820749) (lf 6241820749)) (node (lf 3506479) (lf 8781587010278994346006) (lf 3506479) (lf 3506479))) (node (node (lf 401447) (lf 138548129792078) (lf 401447) (lf 401447)) (node (lf 127008023044231) (lf 1135001672419442732) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 101165472088112) (lf 15906676901) (lf 15906676901)) (node (lf 3490139) (lf 9076861025044543668262) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1071965570347876400) (lf 1597575)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 5973352521) (lf 9298167914032467279916) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 882806692436803640) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 774706001822973982) (lf 7969930296323065118788) (lf 87420906365067)) (node (lf 31339638579237) (lf 954846691403137048) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 864791188845625398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 7516815427) (lf 9003074076237361938520) (lf 100615985504407)) (node (lf 532537) (lf 85769423798300) (lf 532537) (lf 532537)) (node (lf 48933972287513) (lf 1135030259721961544) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304157438144) (lf 1153022669609173012) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459918) (lf 10604380190) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 1134993975838097438) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1130512368053829652) (lf 15101321375) (lf 15101321375)) (node (lf 3473729) (lf 9002758795676143108132) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3473789) (lf 1071984262045827120) (lf 1105927)) (node (lf 130303739076749) (lf 774702703892070424) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 105564793733166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 972885279906660420) (lf 1941613) (lf 1941613))) (node (node (lf 13959831692) (lf 878297596391964716) (lf 1153049061109858372) (lf 13959831692)) (node (lf 101716973625493) (lf 711654508266242076) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 12214730806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 1044912086343614476) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026205551489900678) (lf 14227767363) (lf 1153052362329145452) (lf 7896026205551489900678)) (node (lf 516147) (lf 7084324430306089467934) (lf 516147) (lf 516147)) (node (lf 761939) (lf 16912449612) (lf 761939) (lf 761939)) (node (lf 3391755) (lf 9076843000750429503508) (lf 3391755) (lf 3391755))) (node (node (lf 1368227) (lf 98965710766132) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 783720898263105580) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 1130494776941264932) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424585) (lf 8560226089090658467876) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188989885655072772) (lf 116557896908867) (lf 7674737348549831868472) (lf 1188989885655072772)) (node (lf 91277957943850287122169870) (lf 7822230218754297856024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 123156980039726) (lf 62127843434573) (lf 62127843434573)) (node (lf 138554371768492) (lf 972886381565771846) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 99516071190675) (lf 864790088998453300) (lf 8707908146763358076998) (lf 99516071190675)) (node (lf 101717107957927) (lf 7084360458003596869660) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 963875879145553984) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 7969741115451901263886) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155865) (lf 810731505474502680) (lf 5973155865) (lf 5973155865)) (node (lf 2056371) (lf 95668115193886) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 14227996756) (lf 2056415) (lf 2056415)) (node (lf 3162407) (lf 1153022669743390742) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 9664299080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 864785691690139692) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 882796796832153638) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 8560118003799113007142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 86321394720907) (lf 107212584894488) (lf 8707908139066776682552) (lf 86321394720907)) (node (lf 4362477613) (lf 105563317338136) (lf 4362477613) (lf 4362477613)) (node (lf 7718215763) (lf 1135006070465953844) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913457) (lf 972891876976427088) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822122132367603810436) (lf 954868679756505152) (lf 8781695128555888640080) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 5235114056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 9076770939857856561166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 85771571281948) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7822284265248361283614) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1044920335097200652) (lf 6241755165) (lf 6241755165)) (node (lf 3391797) (lf 8781623039076013375510) (lf 3391797) (lf 3391797))) (node (node (lf 3825606693) (lf 14228258900) (lf 3825606693) (lf 3825606693)) (node (lf 1035945575395639430) (lf 1008900880974053420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 108862053597232) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1153055656166457382) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 1062963868517138480) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 138550008840236) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 1130522266074546232) (lf 860233) (lf 860233))) (node (node (lf 96217938927759) (lf 878307491057238046) (lf 9002947964452679057476) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 9298122867041077215256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 1008906378532159542) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566579) (lf 140753058881640) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782161559) (lf 1597516) (lf 9076897081329353392216) (lf 118209782161559)) (node (lf 101717107974297) (lf 9298113862040845713436) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 16912449608) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 6509813789) (lf 94567664287788) (lf 6509813789) (lf 6509813789)) (node (lf 12819292319) (lf 9298113863140357341214) (lf 12819292319) (lf 12819292319)) (node (lf 6510338137) (lf 1130531059751780372) (lf 6510338137) (lf 6510338137)) (node (lf 3178821) (lf 936838887815643172) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 116561319460899) (lf 1071986461069115440) (lf 1543626759)) (node (lf 1062944631225090188) (lf 774702706307989528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 963865983540887598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1044942873944719428) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 94563100622883) (lf 1153055658179723332) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 711654510547943452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 963875879145504832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 8560117989505461846028) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 123152819290147) (lf 1153056760509939822) (lf 1677910037)) (node (lf 94905178124558540946620442) (lf 7895981169550786134046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 14362001486) (lf 778315) (lf 778315)) (node (lf 3244303) (lf 1153055654958497812) (lf 3244303) (lf 3244303))) (node (node (lf 3557138469) (lf 100065222393910) (lf 3557138469) (lf 3557138469)) (node (lf 614467) (lf 810742495758942252) (lf 614467) (lf 614467)) (node (lf 843811) (lf 882795697320525860) (lf 843811) (lf 843811)) (node (lf 3440973) (lf 9003056033251550101540) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11476770955) (lf 138548129792067) (lf 1153030368606601272) (lf 11476770955)) (node (lf 131404458745999) (lf 7084369463003828371480) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 7084369478396991160372) (lf 53331750395977) (lf 53331750395977)) (node (lf 61029808201775) (lf 1062958374113345606) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117110136283283) (lf 1135006070465912884) (lf 1153049061244076102) (lf 117110136283283)) (node (lf 105015777091735) (lf 810733702350274588) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 7896161332227578953792) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 972855590743572494) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 83572548010008) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 7822230222052832739358) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1135024762163953750) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 8707745990788493377558) (lf 3391789) (lf 3391789))) (node (node (lf 1035927981531652258) (lf 9664593992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276495052932) (lf 864785693971841068) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1130522264866586662) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 9076689888258703278118) (lf 3408215) (lf 3408215)))) (node (node (node (lf 95117487743109) (lf 878288799225069596) (lf 1153049060304551992) (lf 95117487743109)) (node (lf 11216124835161333678124) (lf 10201137176) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16309215443) (lf 1135006070465986612) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 1130533262801600592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957885309060) (lf 13087801408) (lf 8781713142954398154832) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 954848888547246108) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 138546787221576) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 9076897040647423164430) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846763051944411276) (lf 10470162460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 9298023791147809767454) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 747682759824424974) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 9076843001849941131286) (lf 3359031) (lf 3359031))) (node (node (lf 7046897701) (lf 15033565280) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 1008900880974069804) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 138003205521456) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 1098979471933243440) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1106053) (lf 3309933) (lf 1044942872669356080) (lf 1106053)) (node (lf 860217) (lf 6346382606463792283672) (lf 860217) (lf 860217)) (node (lf 5973286983) (lf 954857686519414828) (lf 5973286983) (lf 5973286983)) (node (lf 16577847527) (lf 130852286480432) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907479523466) (lf 85767142006812) (lf 7674737355146901635140) (lf 774704907479523466)) (node (lf 12282405043) (lf 1134990677303197720) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 8265105214304626065460) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488242360368) (lf 1130533263338471512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47830836371463) (lf 138546787188803) (lf 1153055658985029712) (lf 47830836371463)) (node (lf 3825655833) (lf 85767142080540) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 116555749425224) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 8781397857995132813332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 86871082860574) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 954849988058906654) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1044920335231418382) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 1153055655092715542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 1044953867785797680) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 7822131139562495524888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128656485138570) (lf 864786790799114286) (lf 128656485138570) (lf 128656485138570)) (node (lf 1908964) (lf 891820488761327684) (lf 1908964) (lf 1908964))) (node (node (lf 783713206245908618) (lf 954849988058832926) (lf 8781623064364780814404) (lf 783713206245908618)) (node (lf 101716973740181) (lf 10201464856) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 12214452278) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576181) (lf 1130534364192292972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 138551552344142) (lf 9076861061328427384936) (lf 118208171532423)) (node (lf 864792845495992472) (lf 1008892085954936860) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622493337) (lf 1135023662652096588) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 9002947938064399990804) (lf 3482023) (lf 3482023))) (node (node (lf 6509797401) (lf 11543904300) (lf 6509797401) (lf 6509797401)) (node (lf 11806208975238779568176) (lf 117658348077086) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 1130494776001740822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162439) (lf 1098968476816900132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 105562780491840) (lf 140753863868464) (lf 11208351879)) (node (lf 26941189349415) (lf 783709905562746904) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 11677581358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 1130534361507938372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 1008900880973979692) (lf 9076734941847163109446) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8264916049926136627228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 105558351380544) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 8707908114877520871436) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 204821) (lf 917571) (lf 204821) (lf 204821)) (node (lf 2056381) (lf 7084333437505344225310) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 16912449614) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 1044917583901753366) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436549) (lf 105562780565568) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 98967589650476) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130534359360454692) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 1153055656032239652) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7453250302387237781643) (lf 711652308504789016) (lf 1153035866164822072) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 864774696171208728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1835217) (lf 7822284277342989189172) (lf 1835217) (lf 1835217)) (node (lf 16040935598) (lf 1107994370387132486) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108257235077) (lf 954863182198366262) (lf 9076897071433748742214) (lf 117108257235077)) (node (lf 135801968418967) (lf 819740901605031964) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 9298122889031309770816) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693417238545760312) (lf 9002839848374808018958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 237595) (lf 1134990678645768216) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 98966650126366) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 138553498501216) (lf 6510321741) (lf 6510321741)) (node (lf 3359023) (lf 8560181045397803286550) (lf 3359023) (lf 3359023))) (node (node (lf 319525) (lf 1179724) (lf 319525) (lf 319525)) (node (lf 98530627489893313900199942) (lf 963864884029227052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241445) (lf 1071947981182058534) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 8781695105466144456742) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 936857579513495600) (lf 1597573)) (node (lf 11611234443) (lf 702645109854011416) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 963864885774172204) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 135250333057072) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 1134992876326379548) (lf 9002902928456405270596) (lf 43433863667727)) (node (lf 16308953267) (lf 10201186328) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 1135006070466281524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1062977065811017832) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 116553870311491) (lf 9076843038133824847960) (lf 100615582834835)) (node (lf 3825639449) (lf 1134992876326453276) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 1135024762163740744) (lf 6510288981) (lf 6510288981)) (node (lf 17249042656) (lf 1098959680723877908) (lf 17249042656) (lf 17249042656))) (node (node (lf 855771350710796430) (lf 1008893187614048286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 10603823134) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 698140415546802196) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 7969741127546529169444) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 1108004263508508720) (lf 13221666949)) (node (lf 130303739125925) (lf 86871619387416) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 8265006131814288850990) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1130517868833275972) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 10603749406) (lf 8781695121958818873412) (lf 9731948684)) (node (lf 103916265447589) (lf 7084261378811794538524) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 117659958689846) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 140754334679156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7895918115861830975622) (lf 116555749425219) (lf 9076897090125446414440) (lf 7895918115861830975622)) (node (lf 499763) (lf 138548935098396) (lf 499763) (lf 499763)) (node (lf 123159866687640) (lf 1135030259721961548) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529))) (node (node (lf 1297089473536049176) (lf 1008901983707070510) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1153027620231151800) (lf 10604118046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 1130537656955863062) (lf 141302345441489) (lf 141302345441489)) (node (lf 3342663) (lf 8781478931584518651940) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 13087408200) (lf 7969876246530466807864) (lf 13356032135)) (node (lf 61026049777679) (lf 810731500642664472) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 9298122879135705120814) (lf 1712209) (lf 1712209)) (node (lf 130307833233580) (lf 140750642700356) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 11543273516) (lf 8781623065464292442182) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 7895990175650529263644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1135012667535753280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 1153055654421626892) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972893717) (lf 711652313672171544) (lf 5972893717) (lf 5972893717)) (node (lf 2056383) (lf 8264925058224903012382) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 9298167936022699835476) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 7305739397988488773654) (lf 3473695) (lf 3473695))) (node (node (lf 1026919682161262724) (lf 105562780860480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128261) (lf 100067101294636) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 140754334023716) (lf 1892547) (lf 1892547)) (node (lf 3178833) (lf 1071947978161651750) (lf 3178833) (lf 3178833)))) (node (node (node (lf 42334217805837) (lf 83567716098072) (lf 9002983986652628320312) (lf 42334217805837)) (node (lf 4362477615) (lf 7896071238244798824472) (lf 4362477615) (lf 4362477615)) (node (lf 15034097808) (lf 954862082686779444) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946257) (lf 140750776918086) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 107215269199936) (lf 8781623070961850581072) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 864776895462899740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1135012667536048192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 8560262105793049591822) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 864776900026302492) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 864777994706092062) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 747682759690207244) (lf 8389369941) (lf 8389369941)) (node (lf 3522863) (lf 9076734915458884042774) (lf 3522863) (lf 3522863))) (node (node (lf 7046832167) (lf 1179726) (lf 7046832167) (lf 7046832167)) (node (lf 126458200121538) (lf 11543314476) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443547845) (lf 138001057775664) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 9076870032243798425638) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 140750776483888) (lf 1204363)) (node (lf 15771984011) (lf 702645112269930520) (lf 15771984011) (lf 15771984011)) (node (lf 7047094345) (lf 123156845821996) (lf 7047094345) (lf 7047094345)) (node (lf 7584161865) (lf 1130511270958104632) (lf 7584161865) (lf 7584161865))) (node (node (lf 96216999387275) (lf 878296495940796446) (lf 8560226106682844512324) (lf 96216999387275)) (node (lf 29140480991253) (lf 9298113859841822457880) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 864791189248278582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 13087146060) (lf 1153051261475323992) (lf 118208171548823)) (node (lf 4362543129) (lf 10469621788) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 15033172040) (lf 5973385241) (lf 5973385241)) (node (lf 17248813248) (lf 7305793440084505690132) (lf 17248813248) (lf 17248813248))) (node (node (lf 8191210140077751713934) (lf 783720902826508332) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 10603839518) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1130517865612050452) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 9076545771971115532324) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 3506557) (lf 1099005860212703280) (lf 188423)) (node (lf 130304812884109) (lf 774702704026288152) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 954858784151896110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 1130522266879852612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 810742495423397932) (lf 1153051260133146692) (lf 1543675923)) (node (lf 134702591025317) (lf 7822131141761518780444) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 138550679928886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1071933684510490636) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 1153055660864077932) (lf 7896026205551422750854)) (node (lf 516139) (lf 774706002426953758) (lf 516139) (lf 516139)) (node (lf 761931) (lf 116555749425230) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 9003074038853966594068) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 954862086713409588) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 8264925065921484406828) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942032) (lf 90170355744804) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457353) (lf 8560262117887677497380) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006739467) (lf 123154966773795) (lf 7969885253729721565240) (lf 1006739467)) (node (lf 96218744414351) (lf 810731503327019032) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 1135002771931398190) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 98961147322420) (lf 8781695123058330501190) (lf 117108257235091)) (node (lf 101717107957911) (lf 810733699665920028) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 105560633098304) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 8560036925811680657422) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462613) (lf 819738704729260056) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 7084360459103108497438) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 138552693194836) (lf 1826971) (lf 1826971)) (node (lf 3211559) (lf 7305793441184017317910) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 116557896908872) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358554259650) (lf 7822284272944942678060) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925283) (lf 1130511269750145062) (lf 1925283) (lf 1925283)) (node (lf 3473749) (lf 1153022670817132582) (lf 3473749) (lf 3473749)))) (node (node (node (lf 95117487743115) (lf 1134990677303123992) (lf 8781695115361749106744) (lf 95117487743115)) (node (lf 7583703085) (lf 954846689523990552) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 12080185396) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 1044949473161969744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 1008911876090257472) (lf 9003056057440805912656) (lf 7822230220957885309074)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 116553870311496) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 8781695092272004923406) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1946329101) (lf 954848892573876252) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 1062934733606715404) (lf 8389369885) (lf 8389369885)) (node (lf 3424565) (lf 9076770944255903072278) (lf 3424565) (lf 3424565))) (node (node (lf 401445) (lf 14362476630) (lf 401445) (lf 401445)) (node (lf 1035945575395639430) (lf 94565516804140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 138001997414448) (lf 7047274567) (lf 7047274567)) (node (lf 3473761) (lf 1044936275599491120) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1071971067906097200) (lf 1089541)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 8264952088618760306734) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 1044936279022436408) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938911371) (lf 86866250981406) (lf 9076734940747651481668) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 117657945423896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 100063074910262) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566549) (lf 140753058619496) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 116553870327875) (lf 1153055659521900632) (lf 100615985488019)) (node (lf 106115288719513) (lf 116558702215196) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 123151745400908) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 7674737328758622568468) (lf 3219847) (lf 3219847))) (node (node (lf 4362330137) (lf 954857688666898476) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 116558836432926) (lf 12819226783) (lf 12819226783)) (node (lf 6510288977) (lf 1098963531162615828) (lf 6510288977) (lf 6510288977)) (node (lf 3195205) (lf 972867685371478052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 85771571191836) (lf 1108015258624950320) (lf 4764852231)) (node (lf 1062952877763674252) (lf 9297933715856727310360) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806791) (lf 95665028431918) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 94568939356204) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9297870667660967264284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1008911876090298432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 8707691942095406694412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 204823) (lf 1135030259721961539) (lf 1153056760912593012) (lf 204823)) (node (lf 1564861) (lf 8264916051025648255006) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 123152819290190) (lf 680011) (lf 680011)) (node (lf 3162391) (lf 6125057705276382412822) (lf 3162391) (lf 3162391))) (node (node (lf 3557072901) (lf 100065222443062) (lf 3557072901) (lf 3557072901)) (node (lf 680003) (lf 810742496027377708) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457357) (lf 1153049058962374692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624254603) (lf 1179683) (lf 8560226100085774745656) (lf 13624254603)) (node (lf 855780147877691534) (lf 819738700300075032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 100067638165556) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 1130533262130511942) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657349) (lf 1135014320561684532) (lf 8781713137456840015942) (lf 86321931657349)) (node (lf 135802505339063) (lf 9297969746852769595420) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 954868681635692608) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 1071934784022118414) (lf 7047159865) (lf 7047159865))) (node (node (lf 101165338640532) (lf 83572548026392) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 7896017198347805163550) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 14362214486) (lf 1663131) (lf 1663131)) (node (lf 3440941) (lf 9002893895968383074326) (lf 3440941) (lf 3440941))) (node (node (lf 1035923583015338118) (lf 1179720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 105564659515436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 1044926383417786406) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 8560226090190170095654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293082253) (lf 864776894858919964) (lf 9076870042139403075640) (lf 95118293082253)) (node (lf 1466419) (lf 83568118824984) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 12080218164) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1130534362313244752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 5100863555) (lf 1153051260938453072) (lf 1237015)) (node (lf 3825655861) (lf 1008892084880998428) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 622664) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719037) (lf 6789077440436839301140) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990878240020267148) (lf 774706006990356510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091061) (lf 105563719991326) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 85221681004558) (lf 16980353237) (lf 16980353237)) (node (lf 3408183) (lf 1153049058022850582) (lf 3408183) (lf 3408183))) (node (node (lf 860197) (lf 138548129792112) (lf 860197) (lf 860197)) (node (lf 4899528773) (lf 94565516820524) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 127553751547952) (lf 16040927463) (lf 16040927463)) (node (lf 3162467) (lf 140749836845104) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p32012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c02a52878c56193a942c24b0cbd4a0e17181e0a3ff055c8ff528180d202d293ec3c124f913ce279864a8f9f08541ad479f8f9e1e7a0bdc17b01f549fe34786c2a4fb00bc1ee47358c0a481a02cc73500b149ee302861ea4f30f042f283dca4ef47043d45275895a0ae407c44d98ba619aa26ac4d909aa1582279c5d30d5913c6278855109e549ce017815ea4e3013c8ee526f88ee13ba334c3c10cd10bce2fd84c907d50bc6178834905e51cf640d873ca4db002c003812c87e7001c09743ef87860fba163c04907e50b0e1638341058549ae2bc85930b6546fe02791bea4d3045c2cb84eea4cf038c2c084b8a4cb136c1f752638bca187a09ac36506be0d845e24131826a004c0985261836600a40e446b586320c5452646b1817203ca32ac6b50b8a1ac2328c6550b86194292fc8350ec320543b0525d8d421a8c670525b8e2216e292cc83922e61d963cd8764a4af082c12a52558be60742929c4a10ac149463158662832b0d1419f85950329493e2bd8710a49b02e4097524b8b82170c33152498bd61952923c7bb10621f1a921c0b901f1407602d80848d971bac38946c78d8e1734365501ba03a407c336901aa30705bc8c18560a043036c9215019872e47422ddd02120361b6480c45b98b76151c2dc478b867a1e6c3c5478190461e02922c6bd14c90f7e1e085ef07be16042599144a48716048a252418d8a1b0c17484eca47f0b94276418382da060a91ec05b010548ee02d80a2a047408c80d5239836e083c00e52378bfe198291ac397075948ce2fe83e88ccb182c33243e987760fa2918d2310db61b648385231a1021b7c88e522f8776010c1f5522d850e0d6a915c6d10d9e41a2914c1b50c16176a4dcc0c109aa12024dbd22913721a7c4db52298d421a8c4f947cf90561cba3d3d21b0f9d1cb63d388290e59489e106825ea44b1234911c8330fab208c3ea51538dd2454a811d0210d9a408a910c38b074d487e30e8a7a904320cc37187258e4a208290ec5690de50f461dc83d0a43720a43d34ab195da2ac40cf8a0c8deb1ba437a4eff828e04fc0a88efea433253c0cd89588de71ba43794d8f828e04fc6c752178dd20dac37a52158bfe187a909c6ed0d221582908c6ab0e0d483e0c9839f0151022e20f85670869021e043800901151ffe1ce87fea41b0dbc32186f8887b1fe43fd8796832705bc0c94437886e14dc21e47098aca14342d043b78ae618ec8a940fd8dd61c1c384868f0bd2176a07bc0f7001603f21dac3b7067e0ed238fc02f07b1006e23f801b002613bc276860d07e51c76002871f0e39482e318842687ef01341e184e90c1a0fda904c5e507ad481e0da82e103c147de1e191f6895f12b4295449f893e12bc2b0428f851e0d6a1fac3c30c060fd2902c28705d9480e01780f8a403005c09751ff817204ca1f8c3c307e147f61e081b3006200726c6c20d047136266c68d890ac147ee2f9803107b51e8e3f787a28d931a3c36443f189ba0fc28fcc60323dd47de26e83f4a3eb02ec1ad51f3805a0aec07c406782e6019a8f8c3c307e147be1e183f2a3db18248f5c61104c147761e191dca3d315dc2b58c1497fb162c2c88bfca3cf005c09b474f88921c9c3a751e5802e04b28f1c62b0cc1478622491dfa38a20b28eec61107e5476e30781e083c706d40f151d9817204b23a3c57d0e8d475e1c081808f8b1f1441d87f0a3ab03b406d801ca3a7035c073801ca3a3083413241818b0206028e7c3c307ed47361e1861107ed472e0da861103c547261bb83b2a38f1e8439bc81b0e6d46ce0b691b2a38b20ec3e2477b8d1e1ab2395c72b0ef5470e3758708a38320ac3cf51bf8c2207823edc7f10f9320ec3ed47278e4e1f228dec7f30ebb20c43ae51bba29e1fca8dcc7db107620b23f1c7fb0fc546de39287dea36b1f8c3fd8782a35b05b48d651b386ee060a8d8c37523211d0e3bb88230e8546b62c191aca35f186481a51ad870a060a8d5c6a106d61bda8d4c619037a3e828d3c777104620ca8d2c20d04c1468e300861ea343178c35785cd0c3d467e2e086c48c4f145c68346258c4a1704313519d8b9a174c330519b8b82170c330482f8e5220da391c82f0c7a1c8c4088688a33317fc31248138e4e204a8b8c36d22e1465e1ba83aca3130da48c45195864245228c9c1b703720d6a8c8c20d047d463e08e8160a31b0c3463b518b8c321a1a8afc6e922bd462637485770d421bda8c3c38922c11d064188740a30b45a41d351838182064a8c0c7910eeb20c43ba517f878a0f1c2b0517d85020a7a8bdc4fd08e612428bcc473099d45468a88688a2ef09e48bac63d22d545ce31e822aa2e315dc31e86f8a2df0a1c8b6c20d06f60d6a8b5c6e9061a1a841d386f522d3453c3c8516786fa03848a2516586f608fa8b1c18302fe0df407c516185020b3a8afc5770ded457607481648fff05bc08a81928eab178c30f46698bde0f72333c8290ea902a633385cb0cd1029e053801101511e6639587988edf1cac3b7471b8e361ffc2df515b8232058a3b5c8150ed51d9e41d8766a2b302e400e515782de06528aac4770971454e34286f922a320448a7c831105d1d2e41d874aa29b0d04176514b8a6e112a8a4c3730759451e19b822a8e8f0e040c147298e521d1a0c0c16d01c606028a2c16d0301450e13986590d0d450631983570ac1) (ReplayFast.packedGroup 6 0x3afa75ec61d1d7a01bc60d533796022c5456e8b23062218741f19058a66b4cf499b933506222b7299ad33d266e4cfc0299334a67f0c44639533da67a4cd41b6805317d54cf6564836715b94cee992839507660ed41ae837306ea0de417b831f0ca24cde99b93399602014c50b53378aea4cd40298c7317d6346435080cb037a01bc0bc874305454cd651e8aa5243e3b1a999c02d03914cc60378b2ca65f190c60d532d8c8615cc3f788350f7e10e4219806f07962c6a995c61d19f54ca630e8beaa64f179c0e553258afa46ca991cbff1a4201bc58a4ec780de190c7635321a43e18740cc8b00a63f15f40c1531d809a47c298dc395063e0ec28acc04522b13ed635986ad050e3ed298cc7e50fa2125298bc0bb0521078e02381e2a3e712b48f9527d808a49f409b5315817a03ca989c04925790f4e24583d28fcf1c9c3f34829808e20a2988c02702f603ec8c99172a61f174c359530d86ee0eb23adc7870eb608aa985c02903994c268da84cea5d300b497453078b2e455a349c69305214c162f3921482f7009c0bd40038312000a903c04b240d4c0e01685f10576073a980ca8d08a62a8297fc7dd09954bf601583d8a5ef16bc23345f38be64bda97dc39523294be62e985c30d654bde01883dc89af135c2698560a5eb12ac38f52f38be64a42978c5e5252112ce01784b2a5df10e4976c7bf0fcd4bae01783daa5d3179c972c2b5039d4b8e02691f8a24f0a1c177503f8c060b1a7e1d2e51f86449a7f6c5e70c453f0e9718fc30bce40fc0f6927b1fd94b9e30881dea5cb081481f52e383ee40fa396c72d00a94b863ea8544a5bf17c40e752dd8c0a1d5296dc54709dd1cfe2e091ee8e7303a48aa40918222031201ec5e70399000e01e87390e7e000c04852d98aa216ca96bc5f3039d4b561a5823ea5a717cc0e64a158efe0b3a0f1c25b0c16078a414c25b1429129e2538828a5a30c7c1d652cf84624b36317805c875f0e541d752cb850e0af2964c2150bb5471e2e5864a80bb017410c407387320eca011c5dd00ae008c1118073238e0f42963c57b0e094b161a18182a55b0b5c09952778af212da1e9c5df07a549d619f82f4a48317941ed522b86ee4512908c399031d483614480c49f1b3e340f78f9aa41749dc1f546698b2a0642259c4b30cd146ae02f920a8f4f17dc1f444658f4e11928c3c5eb07b545ce03a801ca2e3467495a51638b2a455a8a0c5ff23c529c62be817e94573e840f58f90942b182c0ef483b94e228ac0cd8a14906345fc95648238c1e49021dbc6e9076d206e0b6916289b3181c26c48158dde4502401c36f22e51fee0ae92748c8b19c432242f387760bca3fcc6cd24551fbe374920c8fdb1bac908408b88a6022a37dc6e90df505e60b381788fd70be48c3418b82d2062a0eac1b103a90fae1dd83ea8fd31ba48b8479b8dd246aa37bc6e90ded0f9e1dd83e68df31ba437c47858f361e123a4c79b0e911e263fd87888f971fec3fc47c18ff61f2a3c6c7fb0f811dc63c687708e671e3439940058fde00123d6c7ef0f591efe40a87be8f6f20543db47b590461ed23bbc8230eed1c864188720867b20c419e4059906201623ddc8310f751f9641d87e48efb20ec3be475390361d4a2dfc8030b7d15163f485448fcf1fac2a247e58fca15123c4c7ed0a891c863f38544867b1e2419e40058e42001294fc16d253d4b0e30483eea4d7148493542c787860b1a92ac1b324a926e61e389b8a467010c919520b878a482a38fc3c10e3d465e1cb919687e301341f85209878248228fbc04d23ed1d1e0b68746818b05c406246998dda1a6210cc1b70431077e0da81de83bb06d40ee4427878a109a0bec16d02f905fe0b6817e830b05b40c241d1836607420e7c1b3039d072e0d981ca839b06cc0e641db836a076a1ecc3c107b118ce37786328e0f1bac38347058dd61c12148c1b9052112061e38480839306cc0e4419182de06420cbc16f032d063e0b7818e8e171bac385515f86e2457a1edc3c107b50f5e1e083d6a3b7012c8ed473580961cd28e5c04f239547ee1e091faa5830ca41b9832aa57f11dc2754243821a007211ec23d0686090a95ec60923dd4aee315864aa57317ac948516f873645ba3acc78d0eb14ade16a835a80e305dc03852b58c0e1b0a959c0630149476e0da82e923b54ac60da82e30c1e0772941c1b5250549963069264a55f1fcc3e9c8310fa54ab69098561018212028e6c04f2399494e05e856089b3136436144b18962494a1e9c3b907a53ed61bf835a9f3b3ed47ce51bf836a46fa955c4cb0fbf15143ef88230fd146fe17091bea553017c2b052a78092473a941c60f25054a9630786c2a51f18b42b04fb5840a3ed2273c4e7251d4a5e0269296905312742b0473990521ce2405c81b1015191611185dd0862191293ec0170155042e2f2927c8007000c085527d895649f23c3c83b0f0e0cf27dac6251f694a8e2f09286a5431a3c36244bf836a46fa25dc4bb0a9212fa1eec3c107b94a7e2c0817ea53b15642a984eaa5370d4412f5299872a0bac1a083ac8e7f20a439f529187824a42158c2b9095a1aca153c2b1054e0d6a322c6290c894a5e30191f6a52b173c2e8801ca5270b5c1ad529180560f6a947c4e10ac14a3608e8162a5171a4c1ad482b8c06187a400c82b100216fa0f0c1b503c14a2630192628f3f)) (q (ReplayFast.packedGroup 6 0x11dc0748d0d1abe16341f186bd0995341e20f85730f76453c6838cb322be163434d8d5f08ee12d2659c3c9196618d42194d07a29e1eec2b986e902ce0dc48af87210df21a6c2388635096a32ce1e491fb086a01a411e4bcd80d205e2573c41d089e399c57385af0e1a16b43288d69179a34ca5ffc56f0d3e1bda5e6c3730ae62f346548c1b0fde20d43df8d450c8615cc20f9330979b2ffc0c1914500d21c7c070862719662f345f58c07147a0f2c34f830721520ae48274cb38ae6190c3f790a5106a1efc21c841f1a020f2c69b4bff97fe107c60d932d1a352ffe5ff8d372646190c1b78cb298331a7c8af4ae79cce0dcc57385790fda34cc60c8d68995303bc8a24c1995ce15e473383730fda1944892841d0d8e357c60d8cb50c861af47e14ae79cce0dcc57385a90afa15ec6998073076a0c8431386250ca24ca48848ca918322a5654a8199173532a63289109183232a479480cd154a190c51e4ca98e3e0ae4851910d07964cfa60ccac9181f190c5954ae79a664cbc227841d1cce0dcc99d865118322b9c8a280e1076a14b431382b9056a341c3128fb695cf113c20e8e6726764cbc60c85730dd21944607836f0c862b9c6598ca91a921af43638fc2981f2f345f58bff181e301c56484fb083e163435e83e308e6059c9554cb38ae61a7c37d88350f7e10e421b841f07963402573d32300de107c5808ae716462c6c1e584fb0b1a1af41f184730866132c3e487b89833350c68c8cb31832354c6ae841f079613ec2b6858d0d7a0f8c23984cb26aa1f72997c44f083a399c99d8d691aaa399c22783730b2616d429284f71a661a7c9979350a6ab1eec21a806900de4c94595533b86e61c1c8e186a70d521a6c31a864f07ae172c362933b26a7164c2da84f70a4a4d4668d8d451a663554553841f0ada0f2c21987bd0faa125c06380cd228a2cb299dc3ef1a3632d46a28d331aaa357c1e586bd07c64242733c41d196a107499d857b0e1a0de438391c30bd2193c2e9862d0b961bac35986c5224a351468d8d5f07de1af4733534f8faa12329a6c3e321c54d1e1cb83b29ccf0f8c73393470b464d2e28390d0a6930e5c13253478b6a4d1624d8560a6774cec69953418afa48aa99dd33b1ad14cf608282cea677351460d8c9106de190c2b9841f089e4cec35086fb106a1efc998d33108714cee1b786430ae6113c2be8377030601a421c87bf106a1a8437d51258b26449299cc3670ada01bc99ac0d102f14c8604e9162a527149c2bc85b4a24b14842da4eef813a09923e6c60503b91dbe3b787cc8e8b1c94419441d872a189475f874522c610742d783b3076a0dd41bb8379063e4494328929326523bbc586819917153bbe7779128a5272b24835c19916813bbe3218bad03322caa20ec44f072a18943a29163266a1c342d685a71dde0eb41a2834706ea0ddc699841d0ca235a460d864320d644241019028883b4a4c20e93211a322a94283928d1ab94c8660d85730c861fbc90f9320883b107420f85611a02141c2898d3b08ee34da990c43900d202ba777c6250e8a4cd42d6870d072a458c75f844f063e0eac7779321224a147c9498cfb1a022fac68c81830ae6190c20f80691d7a1fba90fc78d106d44963288a57150a2a9490f8a3d0d4206f432191251f724cae2f881caa64329ec55392938a3e4c82777c6250e8a4cd41d5831f05ee16b4386839522c63afc9498a7b26724ca48138eef157a2d8c8c486a1222b20cc7f0c7250dcd3bbe7778f73222a0b841068fe104922b440cc8a46a653487c30e9321960206645c152938c4a1d1499a83ab063e16b4386839522c63afc3289293030649847db932926564c8430e8d18a643190c10290289f6f409c0fb8fb6a527194499c933d2642409c7b982e103da3f8288ace851d064a4c7b94d07a652341c321869f22294cd61ca916307660ed41ba837706f20c7c99a85b50af2189c99d9339a6722eb299dc65126764cf27b9ceef03123dca99ecb8b17062d0430e864322114cd632891630b26343499d8b8b266a2eb299dc65126724cd46995339965606645525335a222445c3219328a62b109c2b04ebd906a1efc21c4a7b80fe060a3a2cebf0c4a0e5422780ad264a34cc99d85af0e1a16b42d38ebd06ea0eb418f8ec726721d1453d9315266a4cf49a2934102ee3ca29a2d1fb0bd64d0e11c82110c954d0625d8ec91a0e03341e58f2f267f1a7c68c4d078c3a341a99ed31501ee3c6c25a8f2b08f608e4079820d0422001c32585c103be4cdc30e8d1aa66f3f847db81e5204d4cd652b8aa5243e1a8488653159a1a189c23b9149897212d478dc02f230d29ee11f823d06ae0d64030821123f6109c2b08f2b09763c6c313c62714f6144c54a46278a3e189a795c02d26293c6e764843102ee3caa686cd0d14f6141c54d4d0d8a16147c6864ec982ee3c6a763cec5047e08f403082110be20d5c21392130d5d3b162f486af1d87174c3254745a6723b0c31a8ec514f631cc06587449d8b3b143a280cb0c3a2a943508ec89d8708f48fd8ec29d8b014c52b47458aea0da40bc87450e921efc41c84392312107c6a14ec39a36187476184111d893af631280ad1a664cec2d78ebd1d7f0e5418d91489d7b4cec3868651264a4cd418f8163023a4c7499b8ebd267e0c4430e8bc31d8e323a75ec6511d7a2fac68c806f0c86) (ReplayFast.packedGroup 6 0x456e256852c9a931cac4134ab18faa12420dfc1bf170927661ca92d093ab1a849ac49bd8b4226d63e58824930f186434446e185020bfc9a841bf8dc206fc662490580fa2412184c30904f60e9a482c0770039212e27e865520dd1e263c48836837f3274482838115ce299c2be89871096213c4ea914523ae26d49ad80c713ae0d7c2b686a3037e26f414082f91a920a7c07f811b0ee62764424c77d0e5f1af43f541bf956224145738a67130e26d41c0857d228a475c4eb86a313aa15b4425884f26b600d41af80c7109a21240b481191a920cec141915b09ee14944ec858f08e60c3424887d10fb21f943958423054606fc38e872f00a9456e8ad8986a65b461437b4d4982c60d7c27b852513b211cc351830d09220a7c68ac72b0fb12b9e0d18d16920b1b8455882f7120a35240cd81a326d62b9c9968a790702475c0c191ad02fa34142b18d15018e0384638828126e31a949a8536f8ade1b8c3a286f6936b0e04533857d228a03844da536d8c760e9c8b486f8a6d735244ef8a6719394da62bd8706a6cf487c2195365883e10ca9b1c6190dc94d862be935aa6bf13dc2928527197a32ec2c781090d7a45e29adc747228a009c03c80d300394d66140935186d64d423c0c3910b1e042435e818b059e1e043a653538a4a16e2816c5ef07b5276e2be914492e3011c13249058dc2331448282f70336261c1c681a312e2475c4ed89bd070215f44eb831d228a26d40ae835f0d46277413d8619074e1e4c39286e709fa27642c98cbf88d616ca533c38114cd28865108ae3063a2b5a482c6e1120a33141c08c9c920b1b845588905197e3522805c47b01893f960f38fcc9d93075c04d825e9a931b846624cf98e921f6265fca67193b066c5824aff8f32209a533c57d14f524165738381120a299c0d18a7895cf2b9c57681a315fd24165738905193a068c64a8cbf15d9327664e8aff197f0c743bc490595ce08344828c9d197e2bfc9968c39063a0e340c091ad02fa31c46828cf90caa345438f826f06be1a7c75c900b086245aa482c90515ce068c64a8aed063a060453d807f18c232ec2c1817d24ba143c32a80df01a605748169239015e07b40238fe4920b23bc0d189048ef301fc0be823f0472037c9aa46e193be3b240b493531a3a4d6c68b8d4926be0c7c6518391064231dc350831f19460a0417b857706e21ba41ba91891a3620b441986190f0e1ddc39286e10dce08249ac829d0d7a13dc3bc80c703763444685823b047211dc2bc92b9096d4d7e1ba9197075a30ec1ca93239946346c3129322a6bb1644047818aa6b74d4c68e8375033a15a4582818100fe342c0be80c701c231dc1b586a50dee20cc3bb9359075a0d2c1ca8239194606ec14082a0a6b30bdc18f829f0502328a9abc23926ab17b40e75353a6a6345c0ce933116094d4e386933f1876346c312861904e240ea9a8c29f0eee20cc37b533f86ea4d1a99dc47709d94cc603f91ac859b074c166532f80fe05f2996caff00fe276a683c5771a0d4ca62c985250b694c8e30c8271060a3fda990c41f08954aae07482c0a1531864370504f808e0072761c5c51d853ede23585b89e531a7c3508c6e848f091c1664ec9956229f2763c8371b5f1f2c2d04ab18272067c0cc81a113be36bc5584e678ade1e6a558ca21156215f465f4daf9a2e3526582807f26492dbe09f8dae95632ac45108a7b138a261e4c3819f12b52ac61ba838114432ac45b781a5033628825b7ca6703322dba659c5950ffd2b9e0ce819b197d1d3e1bc93468c4f0e7c990441d8c1a0fba1c3c41d196a35246aa8ae706ea189c6598e67089e4d1c03983b3070e34cc8928d45083e2ebc3a7808f18b11d3e68d874f1abd352657383750c4e35241d98e678e1a35a26a4c4831966189c5738375089e0e1c1cb83991a6635a468d8d45175e316420f870d0e0e470c047869b0c6a1d3c9a98d5e9a6f484c3594cb38c4e15ec6b4462795ce0dd420e8cb30ac616b42bc857d076a0ecc17b834b0c4e32445968cb51aaa341e140877986d61a94068829f0ef21ddc394883302f21bec0348635047d189e5738cb30b5a0ed41ba80730afa15e42d483210c4e34da659c6f115ce0dd420e844f14f6341c6a48e670b5e169c7648c911a662cb465a8d45175e0dac140879b05fe1a8420f8399106620d48b187770f7e02b4763829f1966031c06884bb1aa93b260b48d490dd232446998b2d196a35141b582810f36107c2c882ff0d4220b441988350fca1ddc3df8471053e32cc06380d1096e3552733cae706ea29ec20e844f268e01cc1d983871a662cb468d8cb51a8a31645d7841f011e1d3c6af85930b6a14940cc8aa68e9f164408483e30e9e062a6aec5cb0c3d35262b985771619350e8a7879a9a0f2b9c1ba8a7b1a0e0ed41908aa715ce0dd40398b2d03322eba69bc62526524442683cd3315ce0dd453d844f083a16bc2d38d071a8a107c2b98b2d1aaa346c1e585130d3e457c41988350faa1efc24b8cb3086a031c7644d079a0e3512686c2c506a208ea683ccb5083e15cc1ba8a7b0dd22cb40b383711a0e1f74686869b22be20b441a87bf196634dc25b847108ee1f942c68d5e9a6f03a415c8aa7075a06641cc8bae9a1b107c2b98d0d23f632cc3df88350df218d411e823b00ee0d441ab83590422109c25882c49a1b346c25a84bb08e2))) (q (q (ReplayFast.packedGroup 6 0x1c9c3f04d198b2e045c0c94d0f873a04940c74cfd8ab2154c2774be38a462f8a4b7c96f033a2612650d09707fe430264fc1a310d132762e685cf0ba21acc810801c98e7428420b90b4944345ac10f82a2826b2e14510819f026a29f23c4c6e90f1112462b786a50df6488c2484c618c5a109a573c3850e0d124623984ff09211dbe2b98ebd270504d63b78b85026a2b9c6624c278b064e025e4c58317912fb6186937a90970d84135884a9607469c15142678b062c0a131c2670696098a5dec0e3253d2bb61be93ba8fdf159c76387ee826b1dbc5c28c9d0269212e105822a885309dc4c341358ede04d466241bf88e61f9209ac1bf170a2c142be8bbd279a2f440b48bed17de31dc68883610b1e04d41c28bc90302031c67f8d0b0ada1a8c23984fd09221f443ec872b053e0cec3f2841f1a0504d62be8bbd279a34445e88c77026a2fb468e86a108522bb4071884b1a1510a60df8135170a2ef45e88c771a3a1a849cf857d279a34442c78bef06c22fb40b484f70a4e342c32a856f08e62ffc831882d10661f943ea848d085233fa5f6cbd123192ef6681844f170a0e345e881bf17de31dc68d8bbd19fe0d84186863f074e107c8b587911a3a1eec1c291ad030201a4685856d08711e263c486f897cf02340c54be381c612da242c4850fc92bb60b281358ede2e1409a8aed17a315f48b34b0381c22f2209ac76f170a06fc09a8b0317de33fc31f8d1a96072c0c6624bc9870a4512581c19b0af631dc5818bbd9a3609e45f74b0386be0e3417b8b0517de0e148d68181228a0e9c0348d0b018e1e44351935a826b1dbc09a8cc494431dbc662421b8d420dbc31e86f5106620d43bb8761273104d617b81bf026a086c68e81bf17de2e141c68a21158709d41d34a2198ee1e448a786a1270633ea10dc1bf026a2e141c6819b04360b2417b876f04f62ef45108ac322ea2c0a5dec27b026a2ef430c8c7517da0e9c3ca879310261c945e4925b09ee149c68486e69793113c9c98688977b09ec09a83a70f22453c5e48bbd0f3615cc5f04bc9826a18f461386f501c6149c34d925b09764924630421b8ede2e140df917704362f4409a838d0afa0bdc5f3925b089e194468e8c6117922ef45f08be305021a8431d8573083e485c9a88835018e1efc0bf80690871318622782790c7a0e9c3c88795229e204c37a86890db240a25f3c13505ee149c292815b0caa19445f38c7517da32846878cfd1a12042431f8f8097cf0e346138bc9177a2f945f38be10d46042431d8f80984f09e431e83a70f22453c79486f497a306fc5c2876f043604d41c682f702d22fac6398d19193e1ba414093cb19f5086e8bb8bd118c2325414083911982330c31e86e906de15f417b81690d42485c4168833106a1f243c3877710264d7c104820b04360a7c92d8c27018e113c8a28685067e195c132808d0f0232f42c987110b6945de662819b071a04d45618b0115ae45dc58153cd8b2614942d953cb8d42190c9c1916b105a20cc3c3877704352bb65768c9d83363312576cc9d15d9342635086a31a111dce3be8772a75315ec9d4476f8ede346a9e4c60f03b94f1e034817ca78b15a43cd53ad8d4a0a7a9c7c47f01891dbe3b789de9dbf0de4386931a8edf3b7c5c281bf0ede2fba991c04703b51dbe9c7876f268e4c8c9d653bd84da082c31f806f04554eb631280a90c3244b2991d3bd18751dbe3b7870d1a3a18f499183210c4a4eb463b93a123514c8e9c7923526452ac65588832a77b1964681532393b24c8c61d4bcd979a02d29c9c63f19f94e3e9c78373272631da968c61904ee46a40e49261005a3ad40bb8f0a97d31944820476f8ede0ddc5f492d1271f0eac312861904ee40ea968c37918e31c3c1da476f8ede2fba61cc6190dcd1dbe968876f19fd30de6a486e68edf1dbc9de8c370b0645140708c76986f06049e280691a3a0dbc2b987ef106a20dc3b087cb270a30e49c78c6f277230da61ccc39277231c29c7c58b08c24e3a9e2c18102fa060c070856318ea31bc638836f17fe162c230850f1d8d4ef69e2817d01be4ef29e2c07b27794f0e3879136a7831a8c9dfc367037a0c4415153bd852618940e491a8a77703840be4be997d20674561476f960a067468b4255811e09543b7844aa7730e5c8ca53b78e1a1c1c8e1930f8bd24c3c32753a98e1a470a76fd3a9037e2e1468d8a7d03423b7a9dac39507594ece2b986f8a35309dc8d453b183ae0ca276fcedf275f2fbc968c63f19fd3b7e68b89df06ee15f48a2932517de3b7c32893ae9dbf1c34383934725a2340c0548c3b015a1964047826d1dbd4ebe5f793ad8c4a09dc30c9032a7570b8402591d8a7532e14582819914f94e9e410915ea74b023c3c053a380d24e529d0c5ed03954e7e3748d1c905f4e0c4178178a73b1a8415151258af244929cdc4390a7a16829ccc277037a08a49cbc33905394e56063817ca72709dc30c83110c4a3fda9c8c565271f143c2d0538d83964e2e2f885ed0e154e26054912ca70f143c2485385841609b411553838c8615cc37d5381870a470a9bfc5730fdd4df61c28180a6f71a8c3afc36126b61e441d38337066a08ac14f87770ebd4d6e3ae877526b5086e19c821b05394de619a829ca6ef031c2475375883e10e29b9c47309fa133a9b5c5930b6d4d6e1158339053d4b462db85b90b26) (ReplayFast.packedGroup 6 0x19163228e76839b17b411a81cc8c8b1dc472b4071a4322532011c4c9188500060008de303da380a000c0230c8a3904000804f1cba10240388e8e8c8b05bc09a841307fe3a3c72e8645000200540038d6d1bc6079c6e140019ad600026b7c5ef0e6d35ae6b78e8f06ae05c41a2816d02e605bc09a84131c8247f40158d6a81070d5c1a2816d02e6020c0438029047535ce1ff83e89adf47e472e816f003e4bc472083ff026935b60b88173036a013c00e4d6b847602226aec52507dd31e663c8b73033229aa63cc1a5033628925fcc00701552fce0ce8b7097c3011c05549b1931e06644bc49978aee0dc437c48c39bfe10246fa48bf809e4b9a45ec7610f2922ce4598dd1040a377a459c1ed03e637fa44bc8b3112e0ff42078e549167389c71d84051c65225e72b83fb1d052026200840b1c4d1e8e20581348923033c248477187f238ea00fc01f0f46189440483570ee20d343d0826503da4b9c6ef48098f46189400f817102e6202472b8e3b10570ffc01148158402387a404d1fd0d15201e1a2834d075920164028807133609b44e7480784d609cc4d14805932e26c413c89aa8f4b17846ae864e8ee300043d1801f0f4a478c30587708f4b450400047a3840a007a3d0c357069a05cc0b780ab23d60b1a3cfc5eb250d1cde25483d68e5b18248f142f38c5648a200fc01f0c4a37fc0b78419026909f617186c4803f18946ff8dfb04fa1cdc6fa801f03fe081c20481f3007636dc6f68dd1005a4a0c6c98e0f0f3e04e40ad8da90e5a0bca3cfc03b003e05bc45f8da905e604f439647378c4a37fc0f991dd1ba1175e2e5864e8abf071411c4039807600e401b8df51ba246fc6d4454f83fe36da1e8c20703fe37b49728db684fb18946ff8001230e37c40b9817104fa00741e18df507fa008a13ec6251bfe06cc0da8db703d23742111c17102e64a52006c5cb0ca500062eb800d000237c40188db703fe079c6ff8dd100e3179493d4001801a35c470185d7068a0d5c11f85dd0862088c1128db7005a364c1e4801f02da153c2ae807104fa0f443d087a50e6e1ccc0e585f11c1a12f42458c791612032c000427d88260ffc2af8dfe80e3071c038841307fe37fc4158df480e300b46c9801f07a21e843d287370e6609f4000c055000201c213ec02d028e364a111c00d1ae2380c21885d7068a0d5c11f8223005a09f43cf8ded040e07c46ff92dd1ba11e7e13e85f1273109f66c983c90a9e157470684bd04f9088e1e4800d1ae2380c2eb801f068a0d5c11f8033044636dc0fd8dec8abf47e46fa422388621774111813902ba055c6fd8da9082200dc3cf83d0844710c451a805317c1008e0b78134801b003401182051d1d008e0fb8dc30bce07b493d8de2801b008c00682051aea17fc6ba81f71fda35b2011c00d0bae088c2af8023040a361c6c0825b0ee307b46ef4023840a008c71d80310d1707dc6df402387fe008a2afd2bd040a395a111c1f7001a175c9828223068a0d5c11f854f0d161c2c6e4855f0bfe2fe493186a10d3e00cc5df80f117e11a2e2f192148abf17fc21892631b7909f62458bf0804710c4011400d8bae0034007834506ae08fc2af8557069a153c1a9855d102a225c13081f7040a08043b8827d1b8a3a4c3458e228ee30d4c2ae8d6d1aea35cc345c5e70c0a4a0c6b5427d8a9e157c2eb85570aba20541ab834d112e09840fb82050402230c132801f001a003c1a2823f04461a2c3d1827d086240fc713427d84fa36f471386458bce20aa13ec22302de2cdc0b68ac50ce21914404877104f91e8e0b68dbf1c7600b421888b31b351a2e3458e3b0bba191421883ff100e1e8c1e8468b8bf20eec11186290c0a2fcc6dd8e150bce177432284310bb6201445e868b0e352fce30283530aba1cd49418bf30bce35ae2ed93990d312fce2ab83e10aba13d46de8da51b9610c42648bf29187003400783530aba00c46df8dbb0c0a179494185db0eaa1a6213ec245033609f245fc2e124d9225e44b81f7277608140ef86051b7d22ce0bb8ac4912f05cc0b891fd068a0d5c11f889703da35bc0ef8605040a35d244bc223112e10c45fd489783da37540ef8605040a38ea2ebc34506ae08fc46185d7068a0d5c11f8171069a05cc6b58d77117e225c13081b5003a22cc6be8d790ce2232a6bec4311b1122ce0fb8dc2912f35dc0b881731166225c752824b1bc606d400e85cf03bd225e459817302de02ac0b881731afa06d400e83c1112d36261e088cb0ce239126bbcd89273e35da6c4c21f0446370a6becd7d049a09246f34d7d8abe155c2a7855d1afa092c6c44d8182e605bc0554d6b868a0d5c11f8e031ae236dc112817102e622fc2188df1078200742e483da918705c40b981cd0366171c00e45d782e205cc2eb801d116b173c45a45d78ba2175c33048bf82e205cc45f88c10039225e0b788c31182225c0478d81086235aa9ddc1f703da36ca0f2c1e503f207bc6d941e59b7e07946ef48b58baa1982459c17102e622d4459801ca73f08846b647ed8afe0dfc3f65399856e072a9c9c5eb0bd212d29c0c6ef0c6215829bdc58100c6016c2b0834703054d7e8d6802717914d6e0908127003949261098264a34f159c9ba46a78d4e1aa42ed518d873a165c0948192a2ef161c67451758b9a17043595063873a04540c74f298b2e045c0c84d1d8892)) (q (ReplayFast.packedGroup 6 0x305431f8d6297eb4fa431d8bf4a7d34fa4609542587060d6a123c2470f0d508e2f6864aa8431af427e86e2a83f170c3574d4f8d46353aa0ec69708fe0a42a0dc281053950661cd91a4a6a31a942b780cf26a1505e387933ea82b148c25c541386d63752a04d40918a950460688742a81f0e641ba83b2a81b0344351829ea817180c2ed5409a5a635929ffc69b27fd04a61ce81288f171e2c41c86f4a80f075c12f5405851a0d6aa01c20d232208ec01494018bce073a9ffc1bb05394eb606893aca6e315dc0689370a7fb170435753fb817e0a4296bc03125ad1d0e3a1829ea7f315dc9a853f7847e08ec9fac02925bd4fce014802705794fae65892c98d7a356a817c6bd205d02169f592c901094fc61b0822aa7df001c07a523b84ca0984023923aa7d7004400380849a0b0dfc3558a938afe1c2a160c37d01c20b045764a7994f2147c28b8d0494f32a4c2898a7897ff18649f58bfe993310dc90f937e94c34fbc5308c98a7df33b41808aa2a7db0dcc91a53eb8a2e1a7c88a53e98c8634b29f3c535099d1e163c28826836f06dc0da82608f9f1bbc3e753e58eca20629f1c5e1001a1882092c125023e00729f0d3df0096097a70fc6ed1c3d4f7e132825f0c1607829eeccb103a6315234ec69d0e354f6e347919f0d594cf635e933ca7b311dc9ebd2b909794c2e23f856085830b0498582bca7ab20b45ff42c1857a17c416053d3809a04ca6f6c36f0456497c37d475b850e37b22a1c22b0eb61d8c2a1878d08714f4631f8d30a79f011409653c98a7e133a094c5970252065a9d9c38f19614eae35e847309fa042426753a98732465276dc1d31db54e7e2ad854d096d3f9638b91c29f43160c5e482b90e153e2e7c58fe51f413e2e0f981ff1f150aae1a882ab04754dee7e981e71f510a961bd82a526f54e6600881daa72f154c03c8066a70f080410281ed1fa938b69038e2d031d4e0e14382eaa6f708bc1ad536f832601148ab536186f603ac040817c9bdf37bc1038e00a60b074c1828fc8a5cf0d4411c52dd89021582969c6591a81050e83981431ef13b6e1828edaa593002c0995029a056409c33690289be316046f852ad800e076a278d3c92396076c02584f0a52b049c0c8528386ca1bda07ed17f01f91f363e68ff6a4cb00ac25b5263808a058292ac15b032548f630b8688a46349c427841b98372390290cc6ef04220d6a8fec78d086d090e0898242a3d718f41058228a3bb043480551a78a4611dc933516d82e20a248b64e55814239528bcc69f0a2e4dba76dcedb26463f228b5c1bb0579413e0e2923c9fdb455c02d8e0e9d4b1f043cb4e9981b203ac00e4a61862e0c0c5304e8f87160e345a74e83a6b6064a73bc069109539761a8834306ae38ca72bc35106860afa72ac09f0039394e06a801c9c8b204c3ca4bf58c7a2fd2720c289003938ee1308e2d04c9389e8a28e27030538ce8c992c906b538b602381e09c4f009c0424e2383064514013901c9c3f0a2c1ad4dd19ba20b1270ac35b232608442ed4dfb86f637ea707c19322ae01140524e0d80560f72703c0170265380e0e2823c9bf708ec6fac2a506b537c607781849ae716046b94ded873a0d6a6f3c7611095378e10886329bbf0c547ff4ca986fa32a26eac63b276537461a882409b9710e46e4c78d0ec537161be91449b8705b49bd4dbf8aca4e1a39dc5ef07ad19162c3873a827b04f4322449186d612425f1c47717c536f604d80b287a7114c8d3421b8622086a0b5c0bf255901660b58058804b00941e94dbb82ae4eaa6dbc36f270529ee1c08a7a995316046544db3878649926d6c39922c536a61b2916a8cbf461490b4445888a19c42fc824d0c52197a6d2d2310d9a1b54369906e8d270ddc0c042d38bda0b4a156c2ad0d25366e01892d29b270de49d44ae78b062b9a6c4c03124a9361e1cc8d189b034e5c1134d7f8b2a149c2da4d7da3f64ae411c4d7583064d7c0424d73a28a060c02d91d49ae303b40c24d1d86fe03a435582c092e30e049b048c380fe2bb240ac34b067e08ea404c37d03011cf613992208e7713e48bc4737a2ae04d2399c26104ca016c827471d86ca2ffa169c029046a0742168c2d3066a0b4234cc58d08e63474266469381761a4a01cc17102e600e2279c5e909e51a2e2d7870e8b7b06640d089788aaf10242098e268a9f17ac39b43d1808a02aa09ec8091ca60ff471640b78352068c5024057833a282a01cc1b300520072011c0010c4a22cc04981cd003e013c3128093039a007c40a88b3008e012c1ab8557069a157401c82051cae36b46c380b700ae25c41328e9309ea3a641268022816f395c22280b71d2500e631288b30126073400f8047009637d46bf8039088a381c05bc60b23c5024e049854f1bfd024e102868a80af18ac31283530aba22cc3058815240e00e410281f71cae361c6d68dbf077600ec2f681cd003e35d400a80070042015c91481cf056a0adc6cd8699016e4ac412280930e761cf438e87ab0b7a35cc8fd8e3a8073189440a88c31b5237d46ff803903fe17dc6db83e90bda07343d7801f1ae21ccc003802100aa0f4409e8d92902b205410382051bd9205640a8dfe839b00a40e6497186ae0d349588971250535e69dd8dd103ce36da6bbc6731a0135b630e81349ad735ac6ef81e71b7d35ae0f981ff1b651dc672b83ff1c75) (q (ReplayFast.packedGroup 6 0x104c0188e2a9c2f502ca5d8e1723f638fa70bd40b083200c43768e371c2e38747254e178daa1b3470b86c91c9100c60188d9aa817104ca0547598eb20752a05d40b297706cc2f38b78a817104474283f1281612fca5ccde103da3802a05d40b069e0d5493882f4a3b71bbc37683c323b54a9637692a4a8171bb470e52f387fa009270ec60d09b61b0a018c03106b20d1c70e46c98dda1bac15b86c89c3b4bcc8c3823e96f31bbc37683c328151a2e375868b1c392bde20484131c552aee1ff8e5092f30eb4388496f92de263c4e6819b12f120ee02b883b1576067c0cc8af695772de40d28aba9c4b389436a8eb0a96f18341634e1d8daa1b4c70e54b58b821b0aa59ce5b07fe38faa52c379294952c62d484d693ff52c44ff864313c552c631f863d13c952be1bb817ca95b064c09a53f58b2a0e640c94f31856e4fd20f5d04703d63fd202ac055295905360aa814d1e6152b6849841121a5015620383ff215500860108054a45f17f491754ab86ee5112692cc070c863492a54c5932675529e5428a3d00de285a9f7c01327dd35c61cc8d708cbf0d7c13c863d0cbd52963868706a72715f40c251558af214848aa528fa726192c377928ea9470de438683b2a943186418286e6a93f0c8463852ab850e0c74955528390424a0aa4ec50f0d3e15cc37484730b0e4e443f887f30fa6453c24686f70de60cc421587e4a9370dd44ec549990261fdaa4bc279074d525617c83a6a9271f8c41254858c060fba558ce670d4a2ac2a33d4850826102480054558392072c00385c103c14eae2c793aa8f434c4c3d053cb872251528eec0d723b935fe2bc8d7ea76f0d5c0118635068a08fa7cfc36f279532762e08c9c8e6715ec9db41b7836e1cca6c0c3671b011e261b287888ef30e043bc4f8f9f1e3e7a7e5c0c109d53b761c5838918493b560d0889c849f093c76a8ef104963b72127d467049e3f2aa48c36f0ded523e00880070111024606a8090a91b162c2c38ba6a917162c4ca5489a6fe266aa43c3a106b5476e30885da92b7147428c8a7c8a37146c4ad4633a3b613aa10bc2170c65521680383ff2025416682883ff20b125364a683d8a90715642a584b8a9030dfc385547f81c20592a3ec0bd01e9413e1bd823b209e08faa3dc5830e15516e0f98dd29bdf51ec6f74df186fa37c22dec59b0b79425620990948eb705bc3ad495ba8b6256aa3dc201040a38829c3ce9922893f269c38fc8a8f30f1c2ec85cf0d8a13d2844d08921460ffc86550898812104c84454778ace1594664451b8a3614344b0547593ce11744ef409188fe02428e5c5670aca2782161d1fb07ae1c7c2f782c29aeb160c8d6805b1ae90afe2f185e7057d3f567ea83d89f430dfc7d04b098d7a3dda4c2c395072e472a4b5c56b0ace1594584494d806226122dec5bd129e069c4b545bd8b7a06744a64b998a06143c5cc54618e4a1b929a2c995266f06844b442ab86f60aaa96ec5670aca244285fc5030a1e352a7eac37d01d600ac0be4f9f9f3e079c7e5428b85120d5414592dc9f1f07dc0f68f8e997b146465e409185120242006c5c1001927162b4856713c912962529344935b271413789ac9c2b0dec70a4fab8ad215ac2b28b1c9ca7009c7294d0da17e10248754bf39a1a2fcc5774d0d834606a45594a1f84de3e2a05bc37b1a19015e05b8057016e287c0d38aae816f06ac05b40578342015a7c6c5eb07ad38362f58e0c9beb0a241624b3196625182515c01f0ac10abe28e85030a1e2a42103c2af1be907ee0fd820703fe3e32103c20703f728ac0fd81e71fa928ae5158faa9ba34cdc0ff81f31f1d26161bd802b005e37424c0c981130951ce1a8834305893f26a398fc9040e3f32a39c1f303e23fdaa38c5030a1e3372a37c5cd09014e9e34f93a6a7070114023938292df25bc0d481a312d551b62b48567171951ae22e87eea8d315a42b38cce9c83464c720835a93af143c28c89d6a8cf09341248fe2849f093c81554658b9a17043564a278a3a143c51354638a1e2e726f6c20b0d3e190c6f65461968e09a459a498192fe09ac4c04cbb8a32143c65d42cd871e0b32693c5690ace1594693545f8a920312598c26f04ea2cc2a2ec51d0dc9516e28889d68997161c2654e078022381a3b7c64306de1dbaa2cc58114f5515e009800701f551562c781090315514e22f923ca8a317642e386b28ee71dcc14f425384d2094a9f3d3e70f354d5611f802d26a9094e1058252a89f4b2481c544d863e0ed251dcb3f033228eaa25c3950765512655194479756066459453f98d424fe26a7d261266605f216ac35b05aa097a07ec16d0b0603f2364c5f10d5d1a3e34786af0b821b2214ac2951a9e322a14ac6a105292f8e2c08be2a88b16040c154438102037c0be42e785ce02fc34ac69505214cd61b49334a8672f24069943320c54cd62b89334a883059c0b48abaa2d30d9417c8e671d0745a49104d718b2e3a0a3c5c1f31fa50a662c08381010235c214ac69f190508761b3821d05320a543c5543f80d246b2a13c63d284d50f61278fd2a8770d7c14f543981fe1faaa1bc63d1b5150d60168238a8674d7c72a543186ca1be280ed1ad26be35d480e9248a85f1f24266542d872232c2a15c20b06ce0cf2a14c37700e5509e35086f48df70dac37d53e997924d7c07c4d2fa29e37525facbf51a5e) (ReplayFast.packedGroup 6 0x2f223cec79d10d221f23b8c52526361b1a2abc5570ee137a647686bd12753796012823a9bc30f0c1e090a121920ff487d4ddd9bae376e2068c7295ef2bdca594dd9804a0d641a3823a993f0d946ea486d9bb2327c4364dd983563b526ebc3c30782375c2048ca09baf0f0c1e09087082643026d3c3e3088d368e3dd83d29b3b14c43644d998f8a16826a1c5a11a861fca1d8c31b0761365e22a841f1d7936561e18597022e4634a3c4d918ae23616351917a988b311482c42478502091a6bbc45526e934861388f8a9a27186483b4d09870a1aba0c2c38503090ebe18d83ae897b160425e4cf59baa18ec41a87bf086d3116204841320952aee34f890c92673e9c0f68f9492230c841da490d86ca4cb246fc36b230a399a46cc6eb02da160c8bf489d8d3e2362440c4530fdd21a63ce889d034a21a2415c3c1110245fc72683c3105639b246cc6a111b1220648583c31ce20f0455d48658fe616823cec79d10da0664440479d833e066c43243c58af61bac1e283c70f39232e47981a510e923062c984ea8f3b05bc3ce483d929620f448b8643119520f631d863d1181208e2c984ec901b1b24485480b87324c1a3d7c34b04711eb61cb92268f5716543d3c57d0b691e762ca85608eb30e7c68c47578a8e451238dd00507fe4042364c3c10786199c34ed089080e1064208908a8d1b24cc35188de8d170e7c8ab4681887e24aa333c5cf0b8e187a331c57726ce265a314c8130d0117fe1cf81928bfb09c48c545fba13a16bc85e45f78b5616948bf45f586e60eca2f3c69f1221177e2ef890d08c2248a2efc45308b6245a16dc2db256d1776315862f04c9175e2e085d689bf0ddc9a3448b8b2a16d2222c6ab255510b61b7863d0ad21be21f4c4b7205a12e20d8c46108b633d2021c45d08c6115c69040418af216ca01fc3b5075a0de4387403d8c321874689403b8af65292018c59b0e1d00968fd803f007a00ec01880411c56396c1dc85dd0bce010c97486c91b2a3994012879d0c4217d42ff86010c0a398c7358dd90c521a340d8871a808700ec70c803b040237da020c03f297638040f692711bc100fe102803f24e2516a01fc03b1bed00f601d803d07d2397a01ec1b3297600f474885ed23b652e201ed27107cd00ee01f8041007639e41028df88077179c02185e7007e010437786ed036600ec2ed86051bb607b46fc403b801e00f401f80411cfa10b473f86290bf200ec2ee83bb00620d641a3854d0dd6156c11f84451c364ba47988d97097a3a042458025126620f47244445840237e2216c6ef246d00fe377803f246e00fc01d84df085a0fa42228e9089bf00c41f484df1d22380433e8cfa89bf00fc222c4450dde0d641a786610152182c12f444590520f9e0f984de807f00fc01d83e91d4e10b4705867d1a6500fe01d803f087e00c41f383e91aee3a421f4c6ef0dd6508a01fc43f0dde1bb40d985e7007e24ac2ed403f8bce10fc37786eb0c0a192c1f38359069e098401f43e7885a19bc690403f9bca381433b824b188900ee37786eb07c238fc2f3803b0c96390a01dc3e11c7e010471786ef007619bc2ef403b808238bc01f8e47087e00fc72385f900620f9c40687ad00760fa201fc03f1052375c0f68df287cf0f8471f85e7036637cc1f385f50bfe18147238dd70c524a121f3c6ef0dda248c2ed403f87c238fc0208e2f00623614220803f0f5611146f9403f807e1bb41f483e70bea17ec26086c31c951116377880b088a177e91b8e4687c308146f941d5807e11043d340438dde1bac32540418c4a075471f804109ee00c42a686eb0ab6385c25a8e971a121b7424486cf18de388474d82b5008636720eac04109ee0f8437685550ab61b643698e171d5a07cc4118de8808318946f78d990d9201044d88eae80833664345804113623ac2021ce3f0bbe09f46f080430bfa06c41dd854d0dd6156c063848b004a12f43ce8667243638dc91792330c0e130474a86c70592075432d869d1aad137e1028dd284fb1bb4307827c80833664364862500621bbc376854d0ab626c46ee84bd1ca217dc6d186c30d8a130426f82c905c601040218757245e198c3d782450eb101066eb8d911b4e0094020920a9b4736644d8860f1bd6181c6cc86c9006218944d88ddd0a9a156c25e8e510eae0b2436384c11b4648ba3abcd990d9226c43ab8e849b47368c3d447579b461d5a742c0431b3217dc4d880311d0a07526d1d1c11b453a1670e8eaa9ca338fc6ce802509161e74333921b1c6e17d430786071bc23a54021922f2466130472886c69c6f1bb436186c509820b8c9178de09bbb189415a815d06520b8ca5c81f31bd53666345862507c200c437685550a9a156c7428e371d1a17dc36484b51d1637746cc92e50b821b0c91f86c49bbb0f84376855b0aaa208c6ee8043004a122c3ce8667243648cc91784c122e21b1c7448e518592075432c8d549c4b002c00382e10265385e2f88e168d174e7c712868b0d9a26c4a05468b8d164e7a712c6251d421adc98186c91c49368e7578e5125e6368a972c02d25c9502e3648e8aa73f189474289b11d411a2e35b868b1c494c0e75086cd1d5d392634e879c9c2f1bb437593031c2d387668186591a35385e9cf86ac936316bc4d840318c4a00c24d8c6eb0e1d00c60188e1723f652ca4b1c5bd1362258a018c4091c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce63558738934727fc4ce89a30c76269253fc59b14fe4c045424a7f88b6118453f42f384ca0bcc12f4db9897e218a6dac3992945367608482ff0d7a0e448b04beb8022001c5f54d9587c64d2a6b9c6e90ade1c826b8c4350a7e123a684c39f013a063a680c39f158d33ee28983cb0ada125a63dc26b24412fae2ca8243013206425e2ce6723764e425dfc3770afa4c7c5df91449787455c9b788b0977f4fd45558dac87e708341f94af7841a47441f9c25f23220fcc11c4ac78b2a458c007819295630dfc383474d8faa1d32119c22f04660d6a555c05b004e003a51dd15713bb0cfc0c149b18d564f6468249798af616541c29145263e4d7c8b1819300b6003a4b8c04923e1252e23985870999250e2c992be927700ac70683dd126f17bc385492b8c5a247602f8426801f003c8ac4917801e35c2485c00f270d24160078e148373003c0dc48fd801e3902479c00f1ca523be0078e98824b003c0924243801e090a476c00f2865238e0078e5491b3003c71948cb801e3972458c00f1ae506de00781b68073003c01c42f3801e0bca452c00f12e1224e007935a9113003c8e946a7801e1a9a43ac00f23a921c60079310905f003c482468d801e48e2332c00f2451176e00785da803b003c00e464da3de11962e5842683ab100423281d4887f12ac90143e78c4e04d21f0c473078315bc558427d84fa0d1c5df863b17850d1e321863d18f509f663e8bc50c7e323a0f4c6eb0d1a07a41a3834f12f107a60f486250cca38020f4c20503d108861e08a3b158d07a6110868d03d2374c13e89b11c221b4c6fe41e983d200946dc422187c20f9c31282211c010f861108625087e15541a78e011bf20f8420b873687c315541a7931303c60f8417094ac887f1894110864d1bf2382c4178df7087e340a417c64d0aaa0d3c8df94ac8c9b49c41f0ce011bf210046fb422187c21894012864d105e08146e082211d2120be0128665105e199409e867f082e2faa332c0250cc9193609e86ef0dd617ac326413d804a0d641a38239257204f21f0c625004a0f84332c1f71b810f86012882f07c221c433f81ff08160094377855513ba04d434586650d86371a438c02503de07e46da482f83f23e72406cd3d18a219646af46c39c3a30ea346ce13004a07dc6e745fb817a460c19f91448bef11dc29084b48bbf003c1cd820d050e45bc8b68173276e4fcc00e9383280d17661b8806f105d173e007807b22e50fce00785ed05e50f1e0078039003d06c600583f28087010c0d88cfa878b117422981b11a010b5e0b282d702c10f061e08aab034e286a1e0c19d0342281a184c35f0611003e00785cf0bb221c40b683c70bbe2034292857d17a2514436183c1196616541e28de922fe1a3475643c18bbe04d443883c7001e2f44a28880d078224dc47186a3123a24ac2fd45df914a250c0d188b1001e365449d8871078e177c27c89368bbf21c41e392dd1bde177c2d087f3229e1f4c43883c7114a003c49b85f708e6099c5e488e3018e1a8c6df487190e2250c40684f7001e149c29288a5112624dc0cd88b119660f144768de912960c0c9d348719bd62292436d377179120ae04e90628b8f1f543de43c79952003c2e385d9030234241e3479d813a0e7c8e846c9873e3bba2fbc9370e3a252a1e1c5970d15003e48583c31286203400786c90dd60f143ce816d11b217dc2d188f28d93173c2e3861f0786250c436880d0d9214b42c9882a90db003c388482b901a20ac2d4857d1bc221b444446c98786250c40685cf0b8e187c00787110d92168c2ca8de110ea21b622c8451122d1b262bc882a8787003c2cd88710d923674297886d0786165c2c08af7105521c600788ef035621c2444c00f11962222479c80d001e15ec1e285b70f3a164c5e4915b15cd229600788fc90eb003c4798875033e229257bc00f0e2d249e23380b29247140c2d04681872a1a0245ac31b240921f630c903890f73b84a1e904490c70e5c8d2484f80fe08e241ec51d0b411a0618d91268ccf1c3ca14465383ce07fc7f545e78ad217563cd85031d8d006613b8f8a801f00640078466878721ec0d388928033242c3338dd7001e250c22b8463124500561bb89d8801f22d42ea85c707862034007870d0b5616942d780150c9a20f4000917f1cbe3a9c3408e7c802b00541ba88b50786203400785a50b56171c1e080190bce18d4011917f069e194c70791a524f62bdc42746538b9e171c1e183c10c3e2bdc09a45e79c2e020c09e917e802b0dd4406800f0e1a17542e3864b027a17dc0b7834d002a0eb209ec3591bc9005600783a90e1a17542e3880d0c9616bc45a83c3078200546ec91a50bee49ec09e8134802b203400785af002a0064702400f901a005400c8ddd0b52218c007933f281e3812007cddd0af615e42e385d90d5a22d41e1880d0afa175400783c10032194c044883d10fa43847669135216e44dc21f842f0bce249a6eec80d0b9e171c30f882b0b4616546ee81349c3315bc23980cf156137761e08ddc9c2f005400f917f068e0d6401282389257247448584511255381605580b28bf70f2c2fd4df3863e465a6f7c58912550ebe1b983ae897b3ea47df81ef1f310f1e1e083c701c612f26f5c1a911251a2e04e868a913b0d0c170825e8d1b2274346487d8baa171c32685a9107a43fa434cae7095a) (ReplayFast.packedGroup 6 0x3d447e24fd587720ef42b9936726fd198e00d88fb0b26251c48d88910cc63c4c4a446638cc62422789c57b0e1a16d274fc01b11f539be1df83bb1e25393e1dc83bb1cde393c9448e9e9fa31a8c24947b1877e0ef47d3858d0fca1ec27e2c8b7195223127d3c3b90776185c22c841a9c97164c725401b8036246a7cfc1e90ac13e761f791f10b82001c1ed4f9787b617da7a7c71f25fa4e4a276d4b709d934061c0874700f245140408d008e7f0f641eb80070e7d3ae61dc83bf1cce3a1635292249cc3144c484401b8036251a483ce8525fd2406970848e803724047308eb90036241c0cf8876920f242475c89011cc2006c4838617071a2f4446e830d1e9e24c48eb88cd0c7e09e47358e450d113d3e30b83b9077615b4289872108361ed43de4eb9920e3ae431f8f4e9ea3299c4304eb99202241c1dc8f5110221eec75c4f519212241ca2982791e9f218453388ce9e2f10cc2e3848c9d7350fc21b4e6187720ef478b49079122066c00d44478c2e106a00dc01b088e2242426c45f1099111e22391ad00d222bc4bc839f120e299c75c846b015224a446982730cb2407a483c3b91212234c467845f0c7e0d849c291fd0ec5111e22389488e43241c22f83b9077a10cc21a863f00d21d1c466444787720ef431d857306ca375441a87bf120210ca00dc8af10c206942ba81670c4e0ee41df83bb077a02a446982731252196443c8beb003624e48f8858d1cc21c843e38455088d006e5f585950a4a3ca408b80950036058400e802f201138fe71f83d89203117c4804ea787720ef475346638c76198a480c4551201198e1dc83bd08be198a3f1c27306ca11547a747978fc61e5a7a7c659076d3c5e1b285731e2d3c7e1978e169e2f18ec9b38dd49e273a143ee84cc9e034dfc32188350f7e10ea77dc57707720efc60c869f244921fe43f88ae9ddf16542be85b690ff2efc448486b90d623d49be887e9dab4bb421a4ecd8afa16ca75ec6e907720efc1de856f0d3e4c6275cc85310a2115442d47898c761e22758c7e527a9223649780e311193ab606381649d5718ec4cb4ea78c76198a750c3b9077e1a7c2b792250e393a662b78e989d371a7c2b7848c9d330ee41df83bd0dd21a7c2a2d34f0a893a5e1df83bb0206133274ac69b00753a361b9922c8927124c29a84969d17238c0cb4e899d1242d41ff90dc9d13104c20490929d0b0ef41df87209d030e142c1901c9cff0c0c18382ff149939f62bd870a9cf3173c96280669ce3034c2e74e6d8b2a04940c94e6b86c2525a732c58b173d398e08a906302be025404c88888bf705b42fd85609aeb0e146ba41f183e23f4a637c1ed03ee3e5a263cd090d85130e26384c31e9d2bf600e80f301f201e4a224af78702060a53bc09d04c518a63148834949f3d3c7a984c31ea128365278af7141a034453b4af78196033c57e4a4f95ae293c0668c6e836706cc57b4dc78366371a555c1b315552fae0d98bea9a0306cc6804ac783662b1a5e1c1b317852efe0d98bbe8bbf06cc2ef45cf8366173a007c1b3001d245e0d9891696f306cc5bc435383660d4a479c1b311e523be0d988ee81fb06cc07e412583660492121c1b3048523b60d988ec91c706cc47148b1836622c2449c1b3112522260d988888d4f06cc3534875836621d2417c1b3105d22960d988a48bb706cc2ed401d8366007272fd28b0e0d39760be817f067e396e2a381929a8715a428c858908ae350a72ac57d2799394e0e98fee9bb70dfc3594c738c7a116c2b491528ca731cc6ed841321f512f632984bc9ca315a47638e669c9b0c344864e4b88ee14842774e49873e188a6cdcd9b005a12ea319c4bf0c65391e0e281b88eaf1d5c0c942d3856e0b4a720c5d30c9d38fe00391f09933190c64c48218ad21a84410879a9c6f0e14a3d4e33863e1b1a4eec191031e151c4ee4e2f856e4b7a715c00b000e04ca6e3c171105e4eda57bc39b041a097c0eb86eb07062bdc417817128092bde1c186eb073608349db828f15ed1de64618778929713e44a54233804a08ca39cc5230e7126c62bf89b080870f1402145d98aea17626c8c0d11b21232e13688ca8b6315e42d849438a42250a4bccdc712f122d61ca88b48bef15e42fb444586fe1112126c34b04991e8602487a0843b089410e494d8dd23e7a07ec6eb01f90b561cd82d48e670de439940859c0e0212485cf8d12990d4e1be890a85170d4c1454e2186ce509a70dc279286d385e183933c9c2b0dc49d642a5804a0a92465c36f23d5213e6548fd4840f0094103424d86b2232a124c24d1df609247f846238dd650922e8c381109d172613981b58cb241120d9c6230b9206d40d98f8a8b9317442e4862103da06cc0da81f7040a3e42709c4612721384617c82812875383615c83269c17120498a4441826a185c89441d588820752702c595032538063888d7e9bfb15bc34f84fd250537e614093509bef142c35e86e28b63164c29085b0830b160c0c24def84d206f47d3424d8cae21ec126824b1db137ae75c81771e1d188e2e885c90c4524ce49981f703ce3f426f4c15302a2051c7894de582a604fc0a38f009bc3054409f8f509bbb20d441c87610f324fc419b83a69baf06f47e24dd39ba63c7c2068f169ba70ffc2018f189b9f05a42c8841f25dd371e0b686eb070a464a6e0c58b0b2235024ffc4552641)) (q (ReplayFast.packedGroup 6 0x21ce43583df111e2324340813907720ef44988873235a2f2442d80691ce223343dc843508c22232466c58f02d20efc1dd83bd0f921f9444284cc8e9b1a043a68931266223123a6c88f11921a042c7816907720efc1dd874d235a2f2442d80c71ce2123c4238885285e1f423a6c3b9077e233403f8015015e52bc474808d018e4f2c3a6848e90d70f7c447886b119315942b3890e90d70f7c4478681027223243e8889b07720efc5e480c7091e068c43548c9911e1a042c78169077e0eec1de87c90fca133446a88c9034623c246ad1ad113523264648bc91135232603480c71ce2221442d88bb09f624c245dc453124922161dc83bb1109223e340858f02d2006c1dc83bf07760ef449f892d122646b45e4885b0ada39c4063848f0fa21f243f284cd110b38a40c480491b051a062c7816900360ee41df83bd0dd2223c8b38aed1186158c03487e5107e39bc3dc882d0d6e03fc08486811172068c4638885122522e61dc83bd1176221447846818d0223949bf88b8911f1bc4374858f02d20efc1de85451a4e223c3f28e6f0fa2042474d801511cd151600d892d0a8a236a451c099012a007244fc3bf114e0f0444c489b834623e2447c169034623d42a288d491170e7c471818e910f15bc75c45458dd20ee41df83bd0ade1a942a2484787720efc1de856512010f7e1ef887890831c841ce8581031e455c08f85530b9e39e443f47218132343a1efc13f0e42122c44881a107760efc2c384cd236e1fd43ee914f0f7606ac420891b235a01a49af8bc9070a160c1dd83bf0b0e13343ee87bb0982006c1dc83bd0ace10ec31a870b07be12bc71a8e311cdd21061dc83bd108e229c456889b108216042b494592366228444a8069110b190c21d4847910a23d447c884728b222ec9bf88f0910b161c44385a1110a243c229891e910f159c2b48918910b16048d983772042113c43085cf11070264059487f90ea4a7a43bc37707322f0a42dc3850b0624ec0c2802f09660f742f58e36909b0e6472d922a8f6b1f4c9bb47b188a6228a390c01b12820ee41df83bb0b0e159448d892908a616843f887f30f921f4c266813b091d1a660e982d08917006c4a0441b819e3f4200dc48b08361ed474f801b112215f4992922b00d2031c48d84fb87720efc1de88848917398400d441b8e42122c2c784fb0d32106c081887888373a7c24584fb0b1e1a6408488eb072a03fc00d857102ce106c18f931b1dbe0d044a487b105dd1a6600d857102ce3a7c1dc83bf0776133473787dd0dd21f4c4a48e95091913ee27e801a8917006c27d889f09fa122a27dc01b09f622bc245c7b51d3e006c1dd83bd1b5a4fd404680ff0d3224a220dc7b5109a3a7c386801b083624e448489491122251c27d8c19091623fa426ce9f003605d42be922b018e2134390887f02d2163c75e484d9d3e1c344a447b5921224a422c89468f631ba435b883e8917453c3d9401b803623ec3da89351122122c3d8852710f221344a48db5033222ba426c48b0f6213dc0b389090836216c49c47b182ce242420d89390b721c344a389291292141c37485770f61122e484841b127215e442688790a4e141c43b89490e1a3b7c24586c711d622bc49486bd0212365498e8f7690ef106c49c89090a0e059c42dc6e90aee251c3d88928909b242420d89390a12113c4308387109a246c3868ea6909b059c484841b12720e1c48d89290c2e15d472787b0907f0efc1dd89068f6b1c8449a81750d2632a43da870d128e252443f88791212238428383130c2e1a842c78e9729261b9a3dac69306ee15f40ba83bb077a1ed42da85b910fe21e44848585089e142474b89290fc21c9c224808f268e234a3dacca90d2615f4915817508360ee41dd84ad10d212ac43f887911c2252408186a11ebe4c748474721883624e2331c5070269106e3318521126a3a7c331883f0f6a503c20d891b0a4a13dc390884d019a2524467869f0bb120fe3318521126a106c331852509ee1c84426883f1df622b2426cefb10ed1c86390891b0b2615ec7e2844f0b6d20fe0cc841a8f6b198c29089350e43106c3318e9f0e1a13dc77d89488837246c20d8721109a216a390c41b089e3a7c331852109ee164c3da857d264a48ac53385b700d2031c38687211206117c497472187720efc1de856d091e1f5c3ea87bf106610ec41f863b0e4120fe4a2937f11911ed620d888308a2221a20dce9f0cc6148427b83b9077a106c3da888b110620fc7e2856d111e1f5c3db87bf11fe10d41c392808f6b3a7c331852109ee0ee41df83bd0afa4c949158069018e1ed442a88858ada171e21a85c7091d1ed674f932500d20ddc33185211e9e0ee453387b50b5e1c343289099128e33d431f88cc8f6b299c74f932500d22efc2be86630a4213dc2c985b7070e22143de87b5026a23fe1dc83bb088d22161dc83bd086a10dc2b6863f1189106e33184f707720eec44287d70f6e23fc20d86171229221644286630a42243c74f857d2456031c33184f707720efc24784930ade1a6c01d8918911f3a6c4474fc58ada3a7c33184f707720efc1de8d93007618d434d8f169d370ee41df8e9a9ea33e346b787049d4f3a9c4a44873921e1a4c43946638b26198c2be85b31d3e3c4c48d932500d2113c4a4894719eb0ef41dc8573086a1efc41a8c990c7633d4379836b0d3e) (ReplayFast.packedGroup 6 0x165c0f580e102bd07ae1c088e9114e26dc0f5908291d305bc2c191ad184e2b9c49586491a6d15162a283d291bb2374473c9d311cb06a44be48e183ee3e6246ecd8711b725f446bc1a712d10ab61ad82ad262e38dc2e28e4091ab06dc8ce931691a7004c00380f891a3144c35186e6919f0e7c4bc48cd8a1e300a0e1c081003907060e081c3110d232635180cf1b7d231e32c9256918b192432385da91771a8c067943a917319644ff48b7a33a0a42457c397115b1c3c8e448a9a59232b23abc39f041a0e0444887571116238c121939722ad1d5e08680d30ead17b61068375236208e42f692e525ae12ea453cec527ed22862938040913f0cfc7f6489b879610d244cc3030e7922562358eee90d70e2c43548918702510a447c7e9111b497c401433380f20cca443c005003522161cc930c9103186418886e690f3037c04094ae851f1bb414745bf8afa340200dc01b0b7d200600d8800800b006c00244cb8702132a439c6170dc921be97e871f14e121b61be84ca90d70e246114867879210d2432c36f18e521862c48d3c907f145c34f911518311f863508e4c8f6f4c8c0ed804b24211ed630c93bf062230da265c57d263e4514013839d1cda016c8b1448b9e2205dc75d43df83924cac6cd43bf8c2e11648a143bb86f2276200dc01b091606a447d88670036122c0d3856b02ce0efc1dd839910f2218468c89390f6a24a428183df0d8e23ac35e883f0996219473487e11d521edc4a3931d1f4e131a1efc48b10ce0e6400d81a710f2346449c850310c224a43da856b20c620ac04688d3128e19641ef48678036122c0ce88ae8f6b1ed4245486587764b0c734485184260492421c8a322ad1ee603793848b3b37249c242a181960c4c8be401b80360a844a041978b2e224c0cb44cda3023842150c2a111210ee624a862085430ee442182a0892b178c2f08e36877b060419f8d1887730ee415083bd26fa25221dcc2a107720ef628e851910dd0ee6150891b0b3e16742b486e907720efc1de8851099a1f943dc8494899b167c4288169099a210a24ac43500d22ef4576893511c2233c1c0939507720efc3528e6724461252421c50f12691ed62c387b4899b475c0c08bbd1086133444a485d83022ef4266c341067e01ec03a84cc90b303840488aed0b9e046c0b04845908a3ca406f80d31145215602f889290a7165c23b858102da06448ab8a3b11260d3c95448518c863f52423c381265d211608b8d191e5239741a4833f01324514a2f85ce8a67165c451819110a628ea27dc4770b021aac68280ef27ae37c2150c01b12820a842b3891a85430a8444888451292214444884fb0a651ec62cb880b073246b45e48aab032513ee3d88879034222bc27d88608f632f2406391ad0772361c34988af126a05a42c5884710c22154738453390a2224447d81a3035621841c2885910ce22840c088a70f6214ca42cd1ad00ea4d7c5e48597112621e40c880991ce1215642d811b110a36aa429c075112521461508938908b211449c484d8b122202422c48b108a22bc2b48861231a23ac2cb868b11a60e3c27d88fb1d420c0c49a94591952233c470826b0d42243227dc4fb123521160b4858b0346068474c88fb10f21a4c49a47b58b12248227dc01b12820ee41df85970732202c43b819326de24a404689350242173c22984fb295e1ed43e347d7a6fe09ac741468188fe048406c920c8a67159c1dc83bd0a6650fc21a453387720efc3de87d510d913ee1dd83bd089b1624224443b88b616821efc3bb077a113422d8d988543224424583df054210ec42886811792031c0718855287e13ea21dc85d0a6610ec3eb858710a21a041dc83bd0b421fbc3f988430f760e049e384348faf006c42c468188a6214a21dc43b10b915163dd88648877038c070853310aa3ae442242a187be006c150869326fa475c0c08bbd06820cfc03d8075099a10ec29989190ace24fa299c01b0ad215cc489443b80d2006c1dc83bf077a14cc49f89131152231c37481690b1e190c3f287b9087514ce03483bf077a161c299816911361ba40d187e50f7222e229cc10f0232173a299c681115913368ee88a30486063a150c3df05421334299848b126a2f2406383b9077e123c3eb87bf235a01a41dc89290116246a299c01b119224b42b68912899b006c26685630a6614e469391670a8a24fa266c949099a031c1dc83bf126a123c3e887c90d02038400d884d110e236a426c0e101a6037c06383bb129603fc44f874d91462772266c01b077e0eec3a6892d1262229c48785870d0205f472e838101fe231426691b926fd1d3600d874d127e244c454886b00f601d4426833311ed21ae00d83b9077e2bb40be88db07021a94463848d244636da426c01b07720ef4034807b00ea01fc12188c71a12190c468843b1b92212a3a6c9490b0e0efc1dd868115da05f41c0874d0fba133407f8e5d110e22623a6c3b9077e1f4c8a7848d0d4a235c9bf88b68d0301a403f891b119e0ee41de8f008667090c42642a187be0ee41df83bb02d2163c340888f119221ac3a68873111a246415094af00d20ccc26687dd0f76022c49243338212005447442a187720efc1de80c701c2123c42388dd0fae1f64199833b0f7e1cac45d86a309f610cc11282a0911b223c46483b9077e46b45e4885b018e39c424788cd0fa1))) (q (q (ReplayFast.packedGroup 6 0x37726fdcdd91bf537de1838df68bbf0dec2ef40fd870a03f26e1c38b071a2d22697c38b071a2d5266bc07d016931ee1c5838d16a10f161c48cb480af0f1469183c500ae115c67f43c5878a015a4cec03513391a9e1bf86a70e0d308e6118ccd08a6335a611c45b08c2331a443c63b28610f3e2c48b96879b0f3c1e6888696e7083c108842696d309ac51e4a598cb2255a52ac0cd18cd255e31f8e4e9233477c73346cb86c231ea02bc057034606ac5178057035624642cd918d0d96255c0758941064e1c4c833842514aa2962212c59708ee10946e18099015a21fa52ac65521061a8434f8a5492af00d44a9895712a225744b38a9786061f5a52cc6550b36296454b86a30a1e14c483746cb8b3625a436585329233015c48ac1ab112706a450c47d786ca1f5a429c71d23760faa340c36f0bf709b41db44258b02165c429807b147503ae2cb868101d601ec03a88a311260642075c5970d0203ac3a688931146109228ec3711a5e1f1a02bc057231a29d4249c1a116fd10c62248b7480af015c53a81a1034e274c5bf859b0d962bea02bca7513a617ec66894690342069c48a805716d22df45b983070a3a16242d087ef0fe62cd43e9914f070201fca2c817d16ea031c34f8493243a10c41958ec0922b51a466d8c2315f633cc2c485a10fde1fcc5ef914f14f601fc48a854b0d024d843a688a3123103ae1be80eb02f917ee53a89d30342069c2fd8b7e9c9f09b434245fb95f614ce2cb86eb184e160c8d6935f125617ec29946cb8b2e05b438986cb0b060e148d68bc926be14cc06c90210bf623fc726c92b1295392660d863b1839240e699842d1a691f163e289c6884b455c1a589031475085e212821683a3074401680290309020e0118083276d39064d98995011e27ba0cbd323032d38d66d2910c84031a7c4fa41f183e23ffc0f68fd683e308040f84e3183fe3ea20cbc1292732065a6bec9b304e2280262ed1fb1afa08ea102c20503da3faa43dc20503ee3efa124c24910f51afe35f86c118b938a62c493209c271a3411c4df98bd20b1249ac00b12691c0638086472629020e31a80829be31a8c5ce4dc991120592103c2070471317616c8c5c9b7f0e646c3918d1b730ca41d64db78b8a467a0cbc129255a065a6d5d0210385366e30692a098e7461c259870a8d2b1474517414f86b631cc34a84ee829b05340a790729b3308341ba93572361360e2e091c69a4f4c4c6dc4d0fa0363404879867521f93406338867b21e933d60b891f499434d0c11e414f829e3c5245bc5690ace2a1a332c39706ea40643d688b7233a466c3e78664916f0e5c10693df2032004c45b48e388ee238a639c55b283a0d6a033c01d0386019a62ed2190bb530de39587fc9847147453a47398afe1ce2485c3d70bde242a60cc0630ac1300e23b84eb009a49ba5e2c45713bd2f0e2f9823c95ef0e0c2a4847d0e0e23e48e144ed822e165c2769268955708347244a5da1f619b487f4a4b82e24c2a4f4c02f02c127868fd85e503f5277602291d8935b0e048a249918c8e252e97c8e36929318c44a2c063084d25064a28e7f1281251e2878c2c928b39fc4a241238256048c00e4945862e0c34525494194ba0c4c62e493fa4ba31ac34f8c669277395c11c49398a3a253a49ac2910b9a0782498c9e108a627a2497c58913dd24b60e18af6924324845f149298a924b6a492c9d314061c744fa4921a05a469a48fc28705e90cc61988d72923732842098409210d246609388930d1a019a483c079120d245663693c519e5244e1cf8e8a828b41cc0a28f5491ab2354640490fa5ae4b7c25a490989c619342b049078102224a481c54b00cd24069389313234923fe00b847f2629196e08d865a838701e40e148fb8a1e334a47cc6490d6523de287851d153120062b2880091eb0a3431148e38702152423f8af7228a020407c48dd884e174c2e586c491ab329c69c86531a8d21e62cb839f22ae064c09088e290bf15942b38b869003159c694403590be067401a897c814b0c141664035814a4d1401a859b11ba4cfc400870e8893143c224485f814a2652242c41f090a10ca400cdf327720e5c448820d02da2f248d6862301a623523d4c45d0e11196e088801c889311842b3869f0c7648744198835106e1f543df87cb0b4214f429d8439274636fa045c9910342259201ac0a5268a237443c84491366237434989f511ba21e432d8bc901a646b403c801d006a01a406380a5132a162c34991cb0982217c4f389bb0f521a8c3f987d31b7e150404589ee8f53279c7098a008cb7237434989f5014a26542c5947514062f144dd444981c20c840488aed00f2007408d815e87d7162422993908117162c0b4808f08a6107c9c887f10fe647143f287bb0896112423a808b0cba196c1e683cb10021ea41f548f18b12114c72848dd814a274c442c1a313291f1622989c88a9b1f149c840a58b2e23741c080a5073e08348ab8193013e224c040943502f907ae29d83c0814b23740f585970732064c090880b1b0e02942a68884814b0e649b78381014a3fb40048afd295d23ae32c8a8e8a9b165c1cc819302424dbc0b793610d1a3fb48d994af0a9a0a9a0f5c1eb11d3274c427c1ab12d1194e17e8df883d73ca48c6932311ba166c38b81eb064a11b4a3a884f0c4a409432989ac83d734641a58117077a) (ReplayFast.packedGroup 6 0x14467af859b124e357c608863f1a7a31442888a59295620440348da28433166c780872117aa27fc28885870a0a202c10c856708c216843fb88130fe6453c73f868514b21fbc6a346859802392432c82710d09202e282858713fe166c78085671a8a306c6aa8453109a11cc2d08d690fe646b45e487d300ea23bc4648c908a23159c6af8d3d101a30446288d4b08c216244ab8511101531ce2b380570b36523476d8e9f08c23e6428285a10fe21fcc3e487bb229e31cc78881a116da2d1474181050c7e46b403484390d7a4f22639d48d0ace3b6c74f84611f3214142d087f3229e1d743f8877d18e606845b6838f1d823e9c5a291ad0c7e082c13680691e3e08aa760d3311d813b6e2cd8f011d3e523423085671f3214142d087f71026068476d8b449f4f06847414f9983422e9a7a7cf4f0fed3d7e1cc807f14f652bc2a3930d26de47fc0c94219a35a2f2472b807504324b3c477894a97ab02745ea4f01872a3c0274fc1a1175d30de74f8c370a0a161c2b3859b034e2cb423085a10fee204c7af8927813a249a7afcb17165a2b4c32c85fc986f015c61b4c398732083461c4f1580d237de1e986351c6e1a6c6fb4bd5873a2f540c74e97914602ba74ac1a715f530e604e93e11a1130de0d38b2497ab1c8408f85cf015d2c1e9af8b06967333649bf8bd4960f490c5e44a27820a040c5b648618b0e218243bc45b160d015e0188a8900ae00c443b83c313cd08a60de822890ef00c40d08b8e8d6b47444178383233a0fca018c0310d6a25a228dc63f19dd00c6018805710f2165c35a80351d764d7c47488770a35264e23690fe9273162466d46b58062165c345805680631ad40188a2e8d6b4d1449c803113264cc48d6806914822a9c230863f144e1eec35a4a27954e4cc452088110851264e0188ea89273068c0188a7500ae0e5c018859b115a3aa23e7c277037a3e8a35ac3d3151d16f652593e881172d043218bac806300c404581a1006a25fc31f84610b7a522c2b389390fde16844c987f3235a1eec03483d313151516a4489d089f70e6c916449383b20ca2018c1ab0062124a187d2a30c9e085413040ed81da036c151c0970136007205dc30f0d6900c602b83971d3e4c340d080311e2a46b403482a3144e02ec7d086350ace3a5c2308b970b12151205dc1a100ae3a7c2cd8f1100623c541518a27235a01a45e4935f072e0ddc0b680f901761f3c2c186eb02da159c47f85851d2e11842d087f30f762e5c1e9863f16890a8e1cb930d09f60ca2018c59b00ae3c441cb930d05ee472475f8031179246b406380691d2a289c72b93e9042a160c375816d0ace23fc2c282a308c216843f987f50eea1eec3928b3907a618d471b869b18712ce65ad8b9127822ce2151cb6317262d045cd836708a606f49c886a3186e0a8a74ace9500ad3d3e40984289e2b166c02b88af1d3d3c461cb8f01a3924cc43874edb8c7e10a274ac39713fe075c095809b04be098c1a8821505ea1b043304e5d841a3a524ffc377295640842e7498780fe081a4adc4610fdd246675f8ae08dc31a8437048658cb209b443248d5a22a1e6a41ec449133d202ea4c85a08f630db4037863f09111dbe13889868e4f01bc20f84530d031a843b7448988c23bec3b1938484a70e3c12940578912015c54481a703422c445c789e70f6203ac2cb918d1a6a31fc43b8ca50ca634a2129c1d304a5122602b84891492069c0d08ad316aa26cc3d880eb0b2e463462d8c2110ee30943298c4a890f4d94243921c8913015c4ad883d0912202c0468aa712d2165c43b8a990f622aa40758a8f14b6196448c8e28891320f45538461145e162c9a2895b09124cc45208a8f04ab09b41058393083e196412a4489907a2a9c2308aa9091229044758680891320f45548aa7145e4d144ad945915322a3c31d84610b16159c0478e5b0f8e1c9c3dd914f0fee4d9490e84890b4120f602b895b1db6165c43b87b1107a00d428d483d901602342cb8877231a1ec42b380eb11aa16242298e5d0cb227fc39387f7107939766b48e5d1aaa23c46484edb83424d144ad80571db62ebc4ad9331168a18fc8d6806908c21a5477d881714b22e5a77dc5670f961e349cd4edb83422ebc2308bb11d822d143408659172d3b065d88baf06ee51642248b9e9caf2f24375837702da0e5472b8cf527d1256e02b8ec11db62a9c54786590b12202c04689ff0e4e1fdc230856712b6168276dcea91d83069c0d08ac11016023458b8b2d0b1219644ff87270fee2c5c22985890ace20f275ec50d1ca13aee0d3897c8a37146c50189a7109a27ba75cc84d172d3aa65178ea7833a2862750c5190b413a7e0d081a71581303e31f8c0e9d37190c6b44e9988a6118458a4e978f622eba74ac37700fe17449aa94ae9d1b15ac5884e8b94064dfc4d34e8397624dfc5a24e7f98b64dfc5dd4e6fa91e02ba736ca3d26fe2a92734c63b0c7e28fa5a1c63b0c7e2d0a730ca7d07962a6272ecaa70a22355272dc9ff0cb22922639c1a116a92e065c584631701296622a8a588d1b00bc63940678d1a019a49ac00712692bde23b8af691770c5c45d4e2988a638a2680c67d1a0136ae1c08daa85430da4150441b8a2e106a72bc3951d1938661ce8e6c89ff13fc70c4207a32e08341cb93b706ea081a10ec6e90439393e1228eda929b0c344a64ddd86c2)) (q (ReplayFast.packedGroup 6 0x17ee3a78a2f1482325c524451d9cd235da282d14f1d55095610e8aa304aa299c50c8a9f154e2a24547858d0a0a36b43138db5011a2aa428e8e5a8a0b2a7c1ba8a89154e299c50c8a8f0aea28bc2fd8aa90c763aac4168833106a47143be87250f7e35dc03481350c2e3254283850511d6296c1038a488bf728bc54f8aa70e9e528c52480a9072a23ac0988a650d8e042435e8f828a0b1a846ce86e714ca0bdc9da4255843a2a8c12a8a891b6a189c5df8aa714822a3c50c8a49155211541b888eb0bf5095610e8aa31512141412a85730de22a9c50c8a41151e39a4755806f1b2d09565538a2f153e29045548a8f0b1e1d3c22a825514911416992850500d22a245538a9f1482163c31f8a8f08aa0954524874f15524dfc2b98d9692a311cc758494f9d1204d2465cd6d0dcd212e321884b26fd0c5613a8315074d212e6f388348fb70e2c3f0421d951229d410e896884571b1c821421d954e087455187db0455204635e90428fb7189c5248a6714320d8c18a88eb04e648843ca8a8f102611542fe47b98fa636420dfc58d037d0bf690f86f2845725a453a8a671432066c517421d92d22a8c3dc822b0c4e08745398a4716d2189c5238a850de239b41c58a85147a190c2b988350ec2212c46594a6843b2a8c3dc8627045608745348a3305fa290a10eca8915461ee411586f10ca2290431387db06ca375441a88130ec218ec313857d015229241c587d711d63a8c10e47db86ca375441a87bf0c7615cc3ed8a45141201bc6bb47db86ca375441a87610c761f8c408884a84572a9c4b4822b15111da61818e6a845729d4115863f148108ae554862714820d8413c8a49071623ac3ed822b24ae02348b1839d129d08ae10587690ece1d74407822b14b220460378a108fb729241c58979235a0e74034836114924e143ae8791102239ac52c87da929f0d8450c8a6500de0c0c45ec8bd27091ee65518da30f7225944ae8959129e15cc44388350f7e25443788e6900e20e346d4895506fa4c7c0348d7712bd1ee66d18aa30f722a145348a35144618f413c819b071a283c6d48a5106fa32a498f8a8100d21c7418a8ddc8f73368c55187b9140a28f45168a17148e15f4539838d0c860d942b9937f106620d43bb87bf151a107c512844f087201a40c18a7106fa031c52b86a1061a2882512ca7306ca0e349bf88390f3215f45368ac2940b29d46d186f11cd2290413c8573110e369c41a47b996d209142b987b914e628f45168a1718f6190c465c7e12862295c41a837d0ec239dc98f47b98f7228cc17ed37f106a204c17e47b98de239a42b9838b06ca221c41a88390ec2204c3cc92210fc61ee43788e690afa232c51247b98f72066c50847b994361ee450248cb82d228dc10ed38511962964034821d03060df45294da39b462a2244dc3cb0a2640342d7900488a315b420f8451113529b61868a6d14ad368e5548a2f154e29d4520838d033628648d680690c7e09e45478dc514b632a454c856d1aee1eec4088da29b8b0d8431f8279061a0e9c3ca8da79026368ea29813496d3368c5b48a729b4709cc1368a329a770c3436548bd917a1b2a50bca730336285a64bcc73151d32562c6841f08a2369a639c4550b22095261bc82f04792f561a182131c4d23d647a83ee94db36f4535c37d1b8a03642e7818294bf0a1c162474f8e1a1d3a4a8c27912a129361c1870b1a0a4fda505c5f304810aae15593f68bc70e0c32485e30e15254e84b841121d5252e16380b292070cb427d832a91eb25c43ee48ef841a0e6c47a48b1941629b40688a4c9043104485747dd8c1249c413147db94be0c0c535453592a609cc4ac4505977e28ba267cca106a237e21a9c1c30e8d0bf652c8a6a85a31af4410429b84320a6c0d58cd08537086402b8d2b0b0e141469981a1171e279c691845b034e2c441a98ca5020a0a6c65488011a521af42d087db26e50a6e10c805713ce069c58881a1171e0d4c7af8bfb18fe0d9c65282fd050234ac2c385051a66348c22d88b11792031c08286bd05a2168429a84cf0fba1dd40de829a85a31af417e81050fe21fd43be872505a207cca2e48b19a6a240c2b48ec686a7348c699859b00ba3c045ea8d3517f62194620405d8b0646b499881250e422f5403a8e57259e01741a9894a87630dcc1d84841992e0f8c64a41258e42210404a88b110fe21d41a0807b0b9e049480548518ec208b2405c23b27fe1c2a3adc37b0eb5199e22986668207041408189828d0b172c71d466788c234ea288c453293911b604e868b0e4234242a38553023e39e41a94219835608621e9c8510eb50cc667a80f88433086402b8ebb13ee14142c385670b3651d42d087f1066226ec65489f50a5611cc4f7846d083e39d473987e4866327dc2c385050ace51d42d087f3229e28043cd831314061fd48d680690e4a1fcc3dd85050c321b9c34d8e370c6a0f4c4f7421980ae30dc10c917719d233c42828cdb0ace11842d087f30f76107c1988bdf0c7e1fbc1e9943f19e50cc68a7933128b233cc6718dd508e60cc210cc05718e608647af85110b0e14142b3868508c216843fa87250fe61eec3f887c90cce46b4034880b0c7e0f4c21c8ca70a7e232608286bd099d202e6008df7179d199e2cd86668d0b14142c38567196a351460d8453109a16846b487f30fea46b43dd87251e29) (q (ReplayFast.packedGroup 6 0x282ea0480a902724fbc0ed8a0b27ba3e4c0fc86251fcd282ea0480a927ba3f3a49ac07d1c0522d645a827b04de314a45acc2f04e233aa358c05d0d62202c106816f0d9202745558d09233a06cc9fd46b1991a06d4358805d0a664cc41c18dbf288d1ac60da88b500ba4cc405486c7027235945948cb11ab62a3406592c9020a3cec7c18e2b0d6122d60da880b231a14be05481391aca31546ad8a8d0a1609c4297902a90170174998944703690c3e31a830e8fbf3e34505477f96e61582299cced036a22d4299474988e61f7c9d5411982c60ae40b0410f8232043c417444b8b82466c71d430f8d362a4a115c04b02c506ee2bf8a4c836b06ec187805d146629640da8d871962359462a92c904e208aa187ca59037606d46b2844b27720c3a225c05d1756112c03b806926622ca46988575285a35946589441070632341b4828105fe28446a8857f0e921c2c6a08dc10efe315454680a9011e4e9445c8d5b0f8e148c3a0880b02f2362c063926301551dfe10693f68e9301749988b29191a0bfc0348281142235442bf83691a6215d46b283830c6a08c46a08d770f761f0c3bf87491b3a05e46ad80c70a4611dc62e84b6889701746b2844b040e0c3e1908c5504e20c3a225c05d276e112c10683971b32188c005893505224674431444b98aa34c46b28d411b822a3420f808f08aa112c51bd1c5146d285e50b8a699a92234252cc05d037629cc1c189d919d9295e7948091114523ce12185490a8e064c0c883490132228c47980c4916b4cc402e4721a0c60454390831d14ad1f36291847714d11d8ea4787628f1b1f748f747638112222493244af812e492219ec33d0efe02920e8ca59165101766b28c1704ee12bc0e8805d2772323430c87630c4a4f448194763a7421cd631291a88a87498405741d1982e3154257805d03a20c8497d826d061f32c430c9305060a1f320e8cc1703a23152115cd8701522a3411541d1991a12bc02e830f063e02a45468a4303a2150a24ac61906222a12187cc17191a06f430c831101522a3483b93271f5d0176257837900ba125418792350786342475f86010d8e305c65882770c32513a300d1990e6a29da187c4af092a0e641bc80a9151a0c3c1d68c1727ba09dc30c8fcf206a1814716430f895e01741bc831b050e2a34054830f15451256a2484af0f1a017475f8379246a2f247d08aa3056a175c1dc8c17175632c408082770c323d1c6dd8f8a861f0c64689428786360a1c15f862124f6180445a405d982e01744938aa3288e12bc02e839703a23234698876304ee06f431f849524f60c3c7d14763a352323202ecc17095e1e3402e84af0f1a0e641bc8db880bb017462a8b291a621d8c6a0454384da082c9d98e09191a32c45948d311a820d9c140857500de18fc22a85428f1b2eac60b8c551a8231cc69847638c7e2b0c2ba806f0ec61e346bb4ac386da4ef2521c27714852a369698c54950b3fdc9938f9a895f12bc6764a73874606d2530c37f1fc922a66c88d15142d21ce2838872895f12bc698475f8c2e116434444af874606d42578533834a2ca2257c3a30e2e06d43af8a73184e2b9c2eb92a115ce0e8c09c8a61175614cc5e484af1c1a4214839850b11511d7e60b8d650c7e0e8c38b8a73036a0c5c0d28b2904f21bac0b68385184e2b9c5e491ad0d3617a406380690c9e22f43af85d30c5e2a145a784fb16c12a161ce81251f6922f61b088bc94e70e8c0cf81b48bbb17a42ee864e94db4a6c17a41d1870a160c9c581d094d313b4794480b8eea0cf4104880a94b3066c5d54a57812a03540af42c1863a0b020dac1b51a611d36291816080cf01fc451874d0226019a529c381112201fc0be80af01a60a8a528c0df02fd291e29c815e948b01dc32d8162948706f47d245fb8e2e17ea0dac1b519d928de40785fc946b46d434c4a1786d25032508c369266a1a8ca084a05a66a33e46c841b58a3a06d45088a17140a2eac519cd09013a28960868113105e02ba502c20d1409288617c941a940b1de45024a179ace359462a87e31a8128460da865117ea359438a8c170d6b09e482042c1850e0b022cec06915d906d66b2851d0b3a06d45088bab1a120e7c04e810d02261ad2508d331140b066c59441b598aa09cc38b8d41015206d2405c3831015256606889588ed3023c45c459d9aca14746a0859d140a305c2ba8455083e09e431f806f0872066c3e187990eca4fc419b8bab10561da46584a05982e18fc5948583235a2f248b3937d140928261868e6a8b3b115420f8c55182e0d8431f8a09165215d4037859d0871282631f91ad26fa01a46a893850ada372a502c069018e32346a8827917d91cf6186873c81ab0354072801c92cb09e431f8bec92b31a8c70849558b06459c9be85fb984e4c3c573451d837625a21dbc6251d11095699f8650843b185c89641bb84aa087455181bb154e2a246da8627177e2a3c50c8a4915521154475837104e20eda282c26d207906ee28e837514ce28645448aa7145e2a3c2ba85fb155218ec1b885050f8e25548cb820d05ee375441988350eee1efc6bb806902ee081c11c8a5b03764e724aac5911492023c72d45fb951e164422a841f0e9e364c3868a490c6a4494475808f1cc2112c92393648a3b2a9c54485fb15522904547857306de375441a87bf0a3a01a403793251431) (ReplayFast.packedGroup 6 0xc61b7819d045a00c4190886506e627645968aeb162e09c40478e4e845b0dbc0ce803106e625f4133869315da01a4500819d12fa00d4425822d1079212e01a89a518e627b21b7c03106420dcc4ec870901522ebc5b68271060a3fea10cca031d161ba41b78643043116760488aad1096015c0ce8b110642099c432859c8edb0674343c3930b162cb458f8b170a1e023c343845b0cb21db22cec9e313ca25cc4ce859d04592196070894715d9212e0d38b8e8e471c8c21647c5975e2d144328b968e132e5c32c8bae8a8b143c5cd422d841609b4446842c843320b441a87870ec209fc8b5822c8123024455681a70e121f1410c81a313ee06a455c88c304ce2bb459e85451749086610c81a314511f160d380910e121f145bb89f71096339c0ce8af5118620245ec9471109a3352425c267033a2bd23e2c21914dd1c2604881a71712068c665454580d2212a048c97f034625fc0488ca9185102464bf858b034e067457d805706fa03840be8709131226041be805701c205f413394770122151442c85cf09ee046c09a815f08ba0bdc3f785a117ae1fd430e869f1fc11516034899b13961514321850f106e1f1477d498986fa015c070817d28ee024466489c70a1e1a7c46185cf17a6046c65c949102be20cc17b87250c3a1b9a384c37d00ae03840be806904ce27446678ce1118604d422e87090fe61eec8a78451167125fe58c8aad034e25fc6548bb292ff06a46298c2f28da25fc55b8bf292ff015c1be80e102fa26244bf898180fe00d24bfc37d01c205f4034838b012225fc2e7811b02be0bdc3eb8b3115762cea4bfc981131a37b44bf498986fa03840be8091170e262438e88c30b9e20e459b811b0f32057c17b86ca956f2adc4298ab498a72ec4617cb03176530a60ce8afa97f306740d18afa97db14646614bb383522b025c0c29b14512da674c8b0c969f068c5604b4b853629ba5a3c46117012c660d38b7e9607099c02b4aad8f5e3082523c0e1148e2bb23d7c99f034e1ebc5aa819d155a1a4c5694acd8ad210b42318ec6955b26cc5aa819d15a626ae190859b135614a4a3f49ab86420384a57894782be01d403d865a918f166ca4f47af8f5e267c0d388c7034606a45568809169a2d244298b4a918f2d1c0ce8acd135632a4461894718522ecc4268c2a8f5f267c0d38c5b16aa06741338ad2835703540b241a78356069c3d78c21275230d240bc619060a205a423c70f0be9205e2d0880f936a1b923d7c1a7133d1a1e13688c684a717349fe41a7834e1ebc05488471b0e32046488c890cb2094c5e3837513b2317c36382711021094e6408c910cb2116c2c48d871912140c2fe880f102e1d9c3438253011a418c62f4847834e211a555c6bd18bd1a5e34b82908f5f069c0d58c6c84a31864128476d8d0e1db2128c6bd060a1a643c286e4843b0c149b141a78356069c58193a90e42326c2cd8cdb043a1b1c67486bd0e2e33c40548aaa843b336c1c788f315f63ca40468cc503a608743d78bde843b15ac105826904a21db43e5821c9627140c65e4b03834e06ac9d489d28f831af44e146878f961f048a585a088af4e4458941a7834e115c14d8a1888af32a414d8a8f1002115a2a5c65919b5080614d8968834f15ac10081a708af2a9c138861911d6116c34388170f9629f410ec58908ae3a82100c1a7151d06ae10e82010746166c38b81ab035232042a58ae100ce25524b3c30312cd06ae10e81ab14b5211e14d8a5a8a97152c2c48ae118fe3224649806708a62f1c3f7850118ed152e4228ae080cf211c53d889101a6152c033421d840208740d4899f11e62b4a43bc3e321a5087610e820089133a6443b421d8746166c244871703520872555c659227908764798b2d01522c5c32c8b050c4a087254bc5030a1e2c62549cc110d7a2f3a53bcd2b0d7a3292244ca7709124cc448a4489891229da542c4530b4129de14d81a9143232a45448a8f1552214c54c4a578b122c5a244c1a90536015c5448a4114322a9c54f8361195218fc8d68a9900d213e424447af86f6295c68c807d038a1eba539cd470cb235a2479d16715da01ec03a88f281cb295c07289c5822e0582100c2011365267e14d8a4892cf1af46fe420193760804427826711c9257628189f6921b14642878d0a84030e2c472837d12ce25740c08a73138a0bdc501826f040224324b3c95d22ce151c3ff8a7714052586135899e92bb259c0d58ca912be2584429895c92cf06ac4b34a77934e270c54b89e694e70384576808100f2090c0af48879d8e221a52cc027015d29362918dc8942b0a041c7942b1429284635086e3103a207c3e4914f27cd282e1c9935c936336743c2942092270ddc6a7480b9cce1a940688b0283e707cc76846b18ade25421f9c3f31f7a07cc7ca460b868249d2299c00b000e04da297c5c103950fce0ff81e71fd10a9620a841912a506d6022920107a1052e0048bf881bb0a54841405d80ba0e0c37586b1101605bc06e820d0d9202741cf8aab1c3e0fcc12f916d00fa20bc305804b118a244c155854729010376405816f0d6206d402e83830a660e641d68ebf01ba052c3558d05054a0b141a88239136214ba0a5c7b7281202a49ee81391e0e052c2988fe281bb01741c1853310160e641d686b11d7e06d4998816f0dd60a9c15a8a0b1a0a037407882311d2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a446686450c023002294c68b010a12240d388450c8a218485f826b071615943a085290fc2351a294c5650a511d063f08d348d6b0fac34ad2af1b091a2e0428489108a19142888c43187a214c6274511988e31042888c5a8c8b0e8c04285fb8062166c2fd4601983a23c45fd4553994a213465b44898d16342404e85470aa6044c08685cf1cf2294400e43d38d460f4a236c311215110f63008d4a810b02144fa80850c8a239c2448031087a0eec236443d92d60214473848908791916042897c8b0b140c1684085810a16140d4864519c6361c6a54645810a25ac300c587098234a460590bf140e35522c2cb1f010b25ac04281a90b0a18043228d8710c230446958d3d2672114c3a087f3217e1682322cd8700623222300c60109f2361c43087b90fe6010c2d0460189f2361c43081a71a12027441580ff0166113c2d087f10f9219140188aaa8b0b00c46688bdf18da4ce449c8cdb0e82114c3f98cbb0b4102164b580851b0e2c9427c855594ae2c445658a071659140635e8aea810b25ac2808085231a2c943ff858500622b8427c8b1115962bec58b8ad30a53114c2d087fd0f3234ea042c96b0a02295c0188ae10a1e021217cc587010b2c445658aeb15f62c5c56982f908a6021436545018eb202745928a5712d613e405980af089e01a42d087f30f762c4458b84511609122627c89f71b0e239a236cd8713ee11cc4dd80d10782280a21ecd870a0227da1f0c31f007d0f4e17f942085a30bfc16843b189f20f82159c4f91ca1028614082ff1151021621e85a0806300c42b585650ace021414d8a0f19522a02048c32124690216018856322ce159c74640318062024404288e88123021402b829b0122028450d8a2d14521a545118587140d0286042829306de00c4050846d0536224c53a40a18b3600c438b808500ae0a6c0508ca9111a2a7a050c59b00621c5c042805705661fb448a8b4b0a060282159c91519d23a54446421989122da2050c861184616843f989a50761021604282930432069c34585550a8e154404e88f3073e34640b78031014213dc1e981a9152e03a48ae84b905520acc1ad82130ec602ba1e9c293034e0e7c68c8b1287632f7c0d48aca81430a4c10c81a7010a0e7c68c868b0a8e218404e88f30062166c050852907620f4c2ceccd103522c421d8cbdf03520ec4562452999e606a459743d3909a256c6a243b18352212c5644219812202141d88ca907a60862234cbad16fa18fc35a43d389ee21645cc421984320ec4133809117622e3c0488eb887630244018831597662dfa04fc533291e479c0444085810a459c2a3826700620a4c2ce81a7073e346404f925512ba166c389831528ea43c218ac59b08d1027e0428ca9052616740d391670a8e0e7c8ab8d190b3614a404f40d986c20c52042c8e700630a4c1b9803106de1e9404283c3246a342475f829b0c021b1c5328aa714822a7c35e827710f902163d787a50062015c4fb829306de32a42cd80850e1e0ec414d888c810b0dcc02b829306de1bac5e4935f235a036444583d301091ebe01888da8f4b00c404883928b3b02444ca403186e60a4c190859d012200c414993b90f8a1eba018c32106e60a4c018859da46a069a018c0310122099c5d84031a75200c2280ca01079f161c4e194750d7a205a018c293277200c4280859d079d140628081348b3b02445d7829327721ebc048859d01222e3a2cec7b115810f3e14982192772069a10cc091168906865528a3f140e2a1a048c1a10b3a024465481a319e62f7c6688cbb109a336a0d0cbf9012316744638ca90342061c149859b04320dbc1d88057055e14ac41e809087630e5c18d83cf0761086665489ab0526166c3d287af06420dcc0ce821913cd231e0d0819d1432167446347a586420f3c1da459d8b3a068c0d087a504ce29d23d2cbf90b3b0dfc0d081870526166c2ce836f0eda160c6548a13246a3afc5818a6b1f4204c436387a5055e14ac04d8f73145e49147bb81891de928be30c8a9a9427167499b476d83423a9a2cec59b0642284c2ce829327721ebc133876c940f18fc2308f4f0b4116760d0819d030e166c5178a071d7e2c0c65481310d8e28c451c88cd0a561672517c19d04ce2b2a509cd1d069200fa4f6c519160927967248bfa93c70c7452349a5a29e33c42168cf2919b140c466499d973613e45d1498d8e2641ca2eec02b20590f3e9f687128357162c1e740a186fe1c5c53085dd0e0d027e04f80a10355262682381ed1fe926062308aa6923f076448f497f8b3622ba4b9c63b1aed251e8f692a690f7100c865478b90f638c481d4205840a1e2c81d488d89821b1c922859b0a560abc8904265842a0992126d1cd049a098a443d029110e19c433a9108910f444c33d910a90cb09dc4d3424d84be46748cd86090499157e106837b0abd0dbe01881a706dd212e230888686df0a6c754829b06de32a451784c1055e166c2958ebf107b04c43638a650b3b04245844393853628ba1b7ca2f045b068c53a4091845a2e02018c03101222ab40d38ba7034206744fb836f0726230c592439386e62a6c5098ca926622a44541844915390dbe5d381a106de231c5d381a1033a0dbc1338b2486df28e454d8a8318e62a2a116c1a1153d00c60488aad034e00c42ce4219872605a44be89a701c22bb410580690431) (ReplayFast.packedGroup 6 0xd9c2198cba86cf4dfc41a87bf106e1f2c321853b08ba1fbc77d858b00d22ef45ba429d85f608940028085053a04d4589946a85f708940028085006204d46318d43198d0896042800506ce2df42c584530ace0bec18a80310b3604d45f6845d0b421fcc3dd87d3044a3384219c0e3253e01ec490422598d6120c1e586a30caa123429f84350866089438990bd1b123f1a1b3c453000a0c54042937d179246b4063806906ce04d2229c005062a02140188c63199e4df45e48cc9018e04d4226c6a30622187453493be87d71a8c17f89b085f700c40428315000a0bec09a8cf326fa2f248d680c700d20d9e2768ce285f7318c6678ccb26fa2f24a3b8cc9018e1a8c6c287d90e564efa14ec5870b162dda06cc6430a3501ae1b381bd05f500160d183e1034602144ca81a3062a01ac04283bd000a036414e83eb026a350c5c843eb810a13341f5800481b300c4042831500d6133428683bd000a4dfc41c8799106e1f2c41a87bf10661ddc32183610222047408d85cf177a195406c8b6b0d420e2414084691442253410f8d7a87d74dfc41b87cb106a1efc32180d98a7604d2002c3bd0a1a0c540358085000a0a745ce80850062114c06c429d81c61d3206cc30d010a143c35188cb061a0d8440f88270eea1e6414e833501b10016042850d11560ef418a84cd0ace01ac088811b0b9e2ef45ce9463016a04d4057844f011a2e5420f83eb0fe21fcc8e287bb0fa6113471485f900091506742937e8a7711742b383cb0f5214f4219450d83460c545e491ad00d2031c9be84cd010a2e7c27ccb8509db159c22e83cb0a1a13b43f985a10a7a14ec2e344ed8f761f4c6b844cd834602145c74497899a11a2244ce71179111d68a38a0888d30e24a4a445b8c7a34d2229c1bd16c901ae0d18315010a166c035937d0e2a19442298baf04f218f4820445388d22e32035c1a3010a116c42f806b106e1f2c229445b8bf60c52229c45b08a62e7a22dc85f171626741e18b9288a752345a385a109f22e9a17dc2fb28350f963528e672446125a036c2a3015d01ae5d7842d1761006e291918e800b107c35183cb08a233ec1f28433091a01b403580c9000a18e43208475003509a60b4810904d110f630d8722887736743c2833c87c302145a243bd810a0ef21e7c58908750f0e2c48a84877b00c45b34315810a0c5457d819d16fd0c560d1831485f303ec0b89252814b2d6c0ce8ad8810b021405282f9077a27da094c4ed02510ef66c383bd11cd0e3e0188bc685f30be4052808526fa268c349859b0e2a1944a3a899285f30e3c1cc859b07c20be405289c2871f029447342f9814a0be42b582c91402140c1e7433d85fe1af443942f9814a25f2167c41f0d0109a61c782810b0e0bfc28186bd142a0b3c2a09308844f21243c740a5810a1f34052822704d20cf4113c227014b0be405280850f9a21740188b250786304469587271a790be605282f90b0a069a17cc09d014a00c4059844f05f210f42c28bc6887b161c28187ee85f3161463f40a5810a1f3405282f9087a09a6657826919d110f6042885d0f9a10f417cc0a5044f02142cd8489124e089c1348ca5179e309428187b1196909a618f8e62844f12242cd82f9124e069c1b4856b0b0e2f7c6688c350a0601bc1058cdb08a609a40de85a1237a089a17cc1a90911029605280850f9a166c17c845b182234ac493880d1abe199c168895727ca2b0a22dc0a5067b02140d482f990ba0b363e68b24814b0be4018859b091202945e38c1d17be0da4493833c814b0be4244852908b6069c140836d0ad6161c166833d18b6351c22985030d7a168405287f0867b069c244816705921304363808510ba00c42bf837901520ab43db938d06790b36140858719b630d417f85030d7a114c2d087f10efa0b3222dc2f9059213043638cd1188229dc69980a91a461edc22d45298b36249a244c08510ba2c442b385030aa90be60d483a30b0e0b24042885d00622c4457085670a061af417c85671a1203fc58b87eb08a636bc3c143c3834e0f0c64440a58efa029219ec281071e1af4244845b067a306a244c38f0502300419ec20b037a373419e445b8cb2394a21ec1a916490b4661a8d8718a10ab62c381a715a6311c6128c590ad6116c28186bd05fe16843fa861928c1021604282d113e90216168843d09120b4404289f70b0e13e415681a70b0651d42944583810a0b444fb8bc9018e0ab40d384f90aa7161c2b294750a231a542d042ad89f2161c0189475055a1444294ce51140514460188bc7190231fc4268c92855b0e7c0b786eb1792160c47683851c4e084c156443d85a2021421e89f71e521d648c68d75034e0e8c2888a02887b0e8c2b282d1010a161c27c843d28ea16843f9914f124a13e42b2858728ea16843f987d31792031c6c24511936620148b489c28913361c4e9443d806226ea168c2d1010a2114400843c85a300c432286550a52021442290bf05a230446b08d3d109a34aa168c489034e154c2888cdb1a8e0b4400a8ca68a23144424481a7006218044788cf30d460ddc6a78dee8aa733445fd8d351a460b4400a85528a231224422851118a1191629480850912069c4228bc926be46b406380d300ea228c12192110aca33a466886b519b514a604288450a5219146ab8c0b1a7234a485f884c8a53021424481a7108a)) (q (ReplayFast.packedGroup 6 0x161c2ea4043800a010c1d28043000a019ca4d8135194630ec6c380a90d861b1c68887b70d7a394a033c2cd0087019c002859b035628cc021837529364ee41e7819d175e2db41b48b668357086403382ad07ca118c28c819d03550da60ce8b8f0c2e118c28c856b06d20bfc14083bd142e2e9c5cf857f0a4611dc218869b0dce207c41287750f761f2c14f85a1018e05dc29e8867096d10c62bf84b90d1a12d20d5c0670ad606ac11285a1085f1fdc40985fc87cb019c0ce8bae855b06745aa42198a320014021949b0746019c2b5859b1b0e0e6410c80a910c21b1c01f87b70c4a026417b91f1055a0f9423186170b421fd439286e70d36119c81190f504963f7a1f2cd45196a357c1f1861d03a63f6a156c06702ea0ab416840438086166c38b8067035233c430b84670c4a43ea1d2ca3302690b3603381a9198908665129210821b0c742ef406b988a0e94a334067800a166c033806b04322cb40358067000a166c08682198e1e07ae8e4834b0ef104360f5806b000a019ca4d810d03d601ac59786a1278a20cc39289ed294107ae03580670b361c3c1da832115c104365728ae91a862b8a042c5030d7a203c1e1406b800a4cc4596808500d60014998810d0432162c5698b17011e07aa086c00526622c42042c06700d6021400281872662526c2cd8219021a08341cb933f2772526c2bf81bb0c6a1bf401186230cca030c04b809b086a2224a0a8598821b162c58f8aeb0d46143c9c889b52941021600293b926622b82035c00526622cb4002806700d64cc45888ac1000a019c998821914ae166c5698b1703d6023490880850226043441741eb8cb228dc45c406ba662526c61c8ac080cf0014033806b266229ec4618a5323ae158c16683e5085e162c0f58cdf19de333473388370f961ea466041eb8b1605a4002933100fe230c52991d714f6158c1c0817d07ca031c218846103d61124a09882d106e47143e5876911f61682224c4610b163364670854d0ed107ae2308c33185a1ba431d941303d620b441a87bf090a30aa218c58b199e332429f8cb8885f019c002806b2662475c1c082cd16fa2dc42188b7a87cb318c5ab8c6b18d2319c5568c650c76162c0b48461083e1da43e387bb229e121c6b942cd80d6001403f838102fa031c8eb8a5311864cc4033859b03460b342248bad17362e2c35285450e3219541f281eb085e3b3a224c0052662230c52991d707020b340d18a7b0ac6115c2248bb104e61f6a224cb4d08922d4a22bcb8d1692370c13987e0859b068c5ac8b6316ca2ab43f18b5a81630d949b6406b80d62bea042c467016101ae5a7806780d600140338afa80d700140338b2d000a28cc03380a9043201ac2cd859d0e2e02142aa82cd000a019c52b8a3308ae172456940858ace00140338a57124600140338a57146601ac3f88085238a418c0468b1711722b4a2aac085231a2c9229fc4631d790f962b783e48a77142c464451b86d2202a288d2fd0fbd0a1e1b9828685570d44155450d94ce3c021e1c567078511a61af8468854b13dc15244f986be1cf2276c9871cb9133653f851c88bb23dc53c445380fa157a226c17111dd111e45b851c887b2ab460f436f85260dba061c0c30d2d0a6e09c829a886b1bac38042df85be1afa219c17111fd10b63768e5e810b1ff43cc8afb06be2b4c575827308d101ae51981a680630f8c223400580620214002819d16890016018800500d60f7e3498aca862b01a422780b480630c540ce800500d61a4c582843300d600c42cd842d1b12072499381cb07be001c2e08523239e1c3c744442d806200140358693086610b456e8adf15ae09dc231843c8867001418a806b00620de42bf938d033a1a4c570842d8c4a1a4c8d48b2c87c318741889114877b14642318587137a0cf218ac315010a2eba18ac315077a021410d8bb0879f1c3c9a3431580d615fc0028379077a0214018938d0e6a2eba035c06b062a302a1c7c45d02690c5618a80310caa0e3c035859b0d46194438789e5226d0c5618a91ad00d22f24063806b17f613b45f7438f80d60e3a18ac315033a01ac565431580d60f820f5c1eb1ca10a762b285870a210a4618f8162844b1c245aa40a585222362035c90d00d600140428031014a194448982250b160a742cd870f0c4a06f46b68fbe853b02140188135053a2b34648429d991e0c5463e42258b361c3c5b38b8f1762190c6eb40a580d600142cd870f289a00c4042806b0b361c3c0528655053a06f4112429d8d421a8c6ab42259f8e51544c440a59f56324c648842d106e1f2c1e780a480d710cc2c5803100d62f248d680c700d20894400829d140e35542768d1a853b34a42268cfe844b321463f84ed18ed01ae219806b033a2cb2035c433033a10cc112800506f201ac14e8aea80d72c7c351806b1a925282112c43300620892219c08508662f248d680c700d22e3c27c8b9b1cca0c52219c08500622d9c5608b9f170a034422643679aae0fac65b43158ace281a17dc311037a18647d8932720f10a7618f92350d0e2b4a112c19d15c100160028bdf000a0c5411289c7053a274417d859f06ce038c94f806919320f245f1895c86cf143c4e542fb800a089414e89d1138e21344e4429d800a089418a91ad010a4df45e489c71396031c03484ed026908960028315010a089417d829d026a) (ReplayFast.packedGroup 6 0xd402182cb030a1bc432a8711127e33c42be83330de22f7c31e8651226d0cce1c09145018e069c67142cb873632cc2be937d01c6149c0c08bbd0e220d0c2da8551096e499c2f786af233a48ea0c2c04319660b2c5d782cb030a010c659833317622f240638b4505062e7a199c035073632cc2be816d070208348a280c7173e0c34351830f103e1dd43e9943b1b0a09fc2b6862317190c3e27e86a311010b2e50089f5030a07641c6830d06be1a8c27e83bd074e06860d0879283b300d41cd80430afa05b41c0820d228a031c4fa86a303b209fc311835b0e22195475741d9871a0c341af86a3053e1dd43c88308830b06149be8cf2830b338c0c286a309fa33cc8d680431792034c1c286eb006a0e6c2be84c102da388c5ea8e2712aa3a0412f82d5051e017c95a81d9090215841dc85a51c6a4be43304185808600d4452874719c61a8c67981d7002605b41cd8381041a0a3c44881b72336061435989328567163c0b486e90d610a760028d66852700145d542838d4613f43da41a9800a305a0c2c1cf0052037c0c2415d990a259c62f403580862f4401a89ba822700144fd4059995200144e6805913e1019e0028c8c80b300144b389c0806b06a402c8043006a05740718c4a80b306a402c8113006a019c0218cb302ba031c071896105050a16692863d0c762fc20d4c0350086019c0d4815c83830cfc711415d8afa1654538889f2289044e01a8067008615f45df8cb30b2a1bc41498381114a475c44891450022044c1578047009205740e089f485070dac3508497195507063e0830d1bf9057626086c70caa24fc1668ff31f0a439c262911d02ba21041659080834700146584067936601640338a0280b300d40218bbf13a500d602c8035034634bc2be81c123ae0e8c4028035034634bc3f0857313cd070618683a313ea069c46f80c7135a201202cc005131e001401a81a31d1e0a740b4836b0dd226bc42b86a1061a27ac04791d7177a2684034820b04d61b2c3f08da90f1e1e4429b86370e961d9c3c3875d0eea01645059257050a0a0c6c081070cba070214ec0051d1e26bc4f8830d04de237a14dc00527d5080631e863b17a506a606381a6834726cc0d1803503524d040638693034e27d20d4c1a3006a0dac4e781a91396475c5de8805133601a410592591c4106a62b789cf0afa1e6c0d38835018e1d84538914500d20e04402899b0416200a0d1c1a30069069e23984fd0781068e00286a1139a27e434989f11cce13f441981a18e4a22020cec00518a900d650189b3006a019e500937d13ea0c3427c86a309fa1e4c39286e70c2e277a02bc0051a8100d601a8067033a1a4c053858d1762316c69a8d691aae3904054816914e6015a0cec0a71c82010c3868d7d1dc1019e679937d00cd02160028cec80cf029c2c68b7f186a338c6688cf11c8202a40b4854b00af11cc2b6841f1172362c3f34035806a336c6a3869305261ccc021c00513f900d601a91d71a7100d666d8015172e0fac65340058342015c427800500ae010c4724005806a015c021800503461d5c4ca4035810a019c0d380570086001401a89f7035225f48eb89f528ea0aca042c067034e015c0218005006a27dc0d48a0312fa2f248eb80c713ae154c4fa406780ae010c44240578342015c0ba88db00ce0214002406780ce069c1f2800506ea2764021803513ee06742c289c280cf019c02b419d80ae06740d088d6833b015c0028201010a010c0ce81a7132908060028201010b0f948cb8df305ee010c002803513ee28044e189e7010a27ba100c05707ca00141ba8043140628046be94750c32010c002803513ee140c2c3856b0b421fcc3fb87f50fa6204c3928d910d12220418789f480cf010c0ce899480af019c02b81a111b5015e100805705361bc44bf429b8536019c53a4057834227bc5e2829d03420804033833300ae27dc49785e7034d0cce0d09344853b06844e9406780ce010c4be406787ca010c1008005006a27dc8eb8891071e0a740d38333018e0ec449885690086001401a806686670ccca57438f8086279c1c7804313ce00148eb804313ea08040028043006a52744fb43e58086274a1e7c049009a48421c9c33f03250a763ab800484030e4c0d08a0312fa274ca3a82011792031c260869304ce42fc4fa829d13750e4e0d0839313ed0f0e37585bc877b09e44d343a582da038418e92cb004a13ea02bcd8700ad0ace2c382b28727015c01a800480cf019c4fb436f86520ed21b4c3cb0a8105fe930933302fd0b5e7a08f3f03de3d0a168c8b1019e2952166c6bd1935063e8f8931d0092063a157c2430321033e06580cf15e509a68f8822d809202ba0d0c04300ae0a6c54f859b05a21c3c021829b045a0b343b684df06de296c16680430536166c168870f045a137c54482690a1a0a6c223858b0a0606844c085d484d3010c14d82cd05a20dbc02b82af28b22924134858514c909a65318269147d0abe92286c70b361954157852b06ce1a8488e42d18086015c14d8a9f00860b343b693310b160a6c5448aa71482159c168422d80860a6c11682cc85a3140c50342cd80860b342948392859b010c14d84cd00ae267c1668a9f053623ac5448a8f0a0610bc1e142cd85362a9a156c20d073606cc31180970136222416b40858c32021210cc2d116a906ae192816480cf))) (q (q (ReplayFast.packedGroup 6 0x22d22bfc00527b90176002805c8a3b001428e41d5800a075201ec00500790a5600282948ae30014a20456b800a2fd22b4c005176d159e002893c8acb00146b1455f800a347a2aac0051aa1154e0028c0c8a9b00146ad41ad800a06b20d7c005035d15160028b608a8300145d4453f800a2f0229ec005190514e60028c8a8a6f0014551452b800a2a82294c005134114660028bca8a1f001460a4503800a2cfa27dc00517b513e60028c12899b001460244b9800a2b6a24bc0051a7d121e0028d2c890b00145934475800a3532234c0051ac9118e0028d3088c32ef407185270a72058222bd10b1ee60892224d4650ea910ee002851d034a066463c8b7108aa2dea21ccaf9033e2af2217cafb033e2aca1f5c0050a3a0f964e9819f13290f0638893410e1d0e968928042871f00140d2851c86d333cc0cf81a5157d0cf6004800708a602aa184c3e308b24312156c0d317d6173a018c45900610a6e37686ef0bb5074619f92d480d701ac09a415da63a47c4a2b81608143001405081d102ba01746438b211ab20c348c4882d10721df43cc819b0d962e84626882b1a1232b414d943882bb07440ae8627191231446af8d1107a634f20e8c00503660174050871303a2019c156882b05361b1c13a9048855b0014186805d1ace31543eb8d30836705743138cb301421b1c0d982ad071e189c6598edd14121e4c3928795102609e42ca88a1089e0c2419e863f06d248f4681433d994a0cf467f4309861a14044398b04855b32cc1568cb317d6149c8f883bc8367057465986c70c4e2fac64891f10611057605083c102ba06cc0cd8b97171e0da613c83610aea1154037863f083e10e43e187990eca11d20d9c27915820e34504879510262c5c58884550c7e48f458241a18d8e36520aec3e515c1028600280a11ab602840d98d6102ba0e9405083eb0c4e32cc43581a10aee1f841398c5083432b3c13987e10ae62c2a050c005036606846b381a102ba06cc1b48cb30b2a2cbc388929301410da60d081b3087606840d98b2e834300141d2815d03420744123918910721e6427c8c17146631520e8c00503a1091e0028b2883431ba41d2815d03661c440d08167231220b441988390faa1e646c884f903360da465986271afe091a1b4cb9f16aa149c5cb8b8511ea141c43b41a183661c440d08cb31afe0da20d0c1b3074a1c440ae8ac10b1e06842938b1716222c14217850707c62b4c47a90d2888f09cc56943a59abe0e940d98d68814332dc0508d568877066c5d843a5800a05740d98d65165a462441987d51b2220e43cc882d02ce1ba41e08cb30c4e3804123c77d061a0d7c6258cab1dba488435e824686d32c7c4b38aea82bb06cc6498c89000a32340d98ae107ca32cc700815c8367001402e836903662b841d283e583362d9a1d2cc9119122fac6598a3323e21b1c184cc5f184202a463b8c810d7a19649a641b3874a0c241f583a507820f9458b8ac1162216342178ad303662bac21d8b04885f13e4752876887cb0f940d9819b085d06ce002805d0a4e06ca217c00500ba149c3638b6d0d7a2e5c47a8d9517090f961f284f90f2a204c0cd8b97077e2e12184c3a507820c241f5cb2503362e9a184c3eb03432b0458f838d09fa1a8c0d0830887d70c340cd8167173e2e5c5c78d910ae222a420f87d1067606fa1f2c19b16a90f065d7819b16590e96002805d17d632cc51986c723e20e9429383bd078234f46888c5107a70efc72284f8878302a41e08c2518760ec462343c184e613e43ca879310261c941e08ca3077e329a1e0c6bd067a387482143bd9abe346c65a8d4507631af46ca43a586be0ab41c78d4b164a32bc62880d10d4609cc24b438f871e2bac5698b1f04e607621c7c38f09f230940508c4a871f1e443c987d30e4a3644655833d1a150ab66af8cb51aaa028459641b38366026c6e382ac86fb2e6c0cd8b1a86d32f1c002805d06d22fac659837d0a4e30445658bcf0142302a1bed1f1180230443638bef152636521b4cb4503362b2a0e0c03513ee3ca40e08d1886cf00145e08c151cce3012199c33316ba1a7c5b243338d4237c2187c30f1c6a369483c86d7225d0c3e34d87f91b4a443c36e907a85f718fc5b842cba34e2ef42ee8be2854b0a941658953081a428a165c41721290376002865501b90b060028d1684cf034c0888160830b3dec0c48ef681231a7409a4059806a27dc021857d08d64f3201ac18506fa00d4048805882271e5c1d34059830a2f44133811305960b0402c42cb84ce06145e8837d006a08341d280590225099e1338185830a26ea141c56f06d106160c28693006a010c1659341018e2efc14182fb06d61a840d38cab173e0a0417f87731b390bee1b38bb085971a4c3868d9300764cfc9874283a682031c3498edf1be60c7c32a82830d42069c6aa82fb18150a0e6b48d57050630720c2c043061e1bc43888895071e061419986bd16da32d42be838d0596386c65591d7179d0e3e0c282cd0667010c26081850d8e0c3c37887110d4244fc32a85271afe198c890430f830a010c5018035119e26549be89c307d627d2165c38d061a259c0d388df196a031c13c9145070226620ecc3d315fe11a20c2c333006a010c1658185196607645d78b9f0e3a1d1418741d99402010c01a82cb030a1a84199838d061a076432f89a68667) (ReplayFast.packedGroup 6 0x1b1c0a8912b21c648241ff90b882a30b34674406f8a4a039201bc07319662fac8f8802119b61b1c67482cd1b2900860a882c100de299c5828363006e328c018802111321e3c3be81ad034a29f20d6cca3060603fc08b8d110d7a1a62037cbef006e328c0a882c100e600c49d7806f160a071c38891ad00d206b20e3c2c100620544139862701521b0c822406f99fe00dc6518151058200c403781ad860622f201bc2c1006205441c582730c4e0e748b186c3011a00dc5f792570ed61e546598a7d0d9606941858b0510da31da01bc1510582299c0e38b0480430b042ca8d03004200dc263920f19fe115480f4151858201cc6624037858201cc0a8803080430b04039803102a20b042ca8193067e0644056931f012a0264263920f00e6189c0c382191d6e3d2c28e803700421cc43a981ad035e05dc78680d5208a02842d780e4844f16e492785b284331b0c054813f1e9503968c6811701ca0c940b141c7858232cc1c7419797d616542be8e7101be228c51d415184e63312075c67b208901ce018859500e61ffc30c80eb1c3a014c47540eb8c4e4fd46d680730b2a1ffc04a8e190152189428e814702a23ccc83b802d05c23eec0f38fe680e701cc3138dad012a02649fa80ff073200c40ed80eb1c562b1c10c86c7015218940cb8619038d086632c8e1d11d6147c11341c79e6644ac0a39244832f02a44068caf0c32074c7f340eb80e61b1c6d680990c4e02a431280950b9200c42ca81971142222405681c7101a03aa0e3c61904e240e475a8f0b02ee14020cbd3f500e6189c05480ff0062065c32c8e1d044e144c69c41978c4a03aa039c3991b0e463403981218bea0dba075c61904e240d2039c1e900e649ac31380a90c4a36b404a8db527ea00c40b780eb0b56137426a84270c5a170c2cf83d728ce02a431286c3235d03ae6c3851d024202a404c85c9016a20bc1b640738c4e0e648c681971b5a025448b8d870c4a36d49fa80310b2a05bc05680730b5a16bc0f48219076203ac1d6830f06e61952075c1e907621474054862507560ca407584270ac211f427186130bb6071c69040eb8152170c2e583d7058e1a7436180eb038a3282075c651110e145c67b80eb17c90ec627288dd0ac101ce8c68d8700e64b041da436d8ca20db432c845b02a6444a1b6cd3918022c5c6a3831906da2ffa113c2271019094601580b4844f094465341bf9f1a2f0a075c63f0a0900c6075803103d206fc10cc5791b5a025404c859502de463423b8561084e19342e985cb0d8a250a0dfc0eb1b6a36b404685c90c4e316c6238c511876163422c83e315a63104755841f23c100c610c86e901d6172401886270a3a17ec1d882270ade31045698c25083e3aac0b3918d105a06fc62843b198960c1c5698619107d089e3138c4a843303ac6da862718b503ae31380eb189600c428e86270432089c76e81250761089e10c83c30c4e31441d883170c4e299c0928ca9177630946108e6b020a089a1e1c219006203ac28e86270786312c21283b0878749ac62540eb8062189c52480eb0432189c1d840eb88a217f48c684830062189c07583c3184a316c3298c20878703ac2be85950dd64fa41e191ad1c9a10ca2fec62718a1114622885fb8c4e311a228c21908a217ec018851d0906189c61d81a515a6299c4378bbb04f2226a2fdc03108a2147420f84550ada189c2c684730432069456985fb14ce1bc431d87890ca239ea2fdc21908a200c428e81a51106189c62d8ad30af62f2453391ad14d6031c5dd806912ca3082228c62718810ec60d28ad28433189c61a40318762189c0c38c4708a21304422821915a631040188c3a88a3189c1d88beb1876311c6208c51090632cc1e583e323e2314461286c70c2e1af486d920921210ec6313845118962fac65986270a4e1f348f886c7184a311c1d88c5088a3189c61d4031871e32cc31383cb08a230943d9881f0606144c30b803111a231442fc8c2088a3189c8a78c9f18b61f4c3dd87750796117c65985750c4e15ec6128c4708a24d944ac86351842520434d817719f517e629280e48a53143c02e85288bcf044406b938e845708ac0f045df890a086c25c4557a2a2265a297c52f1772190c61f452f8c7a18ec5da445b93ca088e111863f08b5088e74d8d3283cb2b1431e8b0e83c72d0c59b863d1719022e0458b8a82e32b246078b0c8127268c6c98042808f011c0b8834502de0e5c0f182a30136007c1d680270a3a363c9e7831b05c2024a0f1c083008e008c31a81e31b26268c01141e382da05bc4b140939af2177c00383c6808f179c18f835702de0e5c04982611c76011c25f82230c0a007c01585570269024e04985e7063e0c840b781e3262604d4312803d0aae37fc96b81e4812705bc09a86250a5e011c1e380928a5f179c312831f064217e42928d6b0bf6349c024852f239d17ee6b592d70aad17e62f383210c4a1e8444b92d71af1179e1cb83450759177e6bc94011165177688a86f28b932efc2e480428bab04fc7b645c9a8522efc02e870e8b8f168429b45bd806a03844fb811d02bd168618b80848b170dec1ad88fd1c8e01f42c5459f9a02343c33b867f224516767c581f703da3e422cdc82f003a08f47c680328b3307b47f4458b86824b9a2c4c39b0d82247a2c3c56d1e2d001600294088b0b00145464583800a)) (q (ReplayFast.packedGroup 6 0x30740de827709290d1e91a837905db3afc6498ebf232e2f1c75f8c910c7a1fa441a8813190209dc3af8c7684070d1c29c41fd8a8a066425c41f59d7e0e6c91a834105da096c1ba854306f219440fe919903e907f691a837906ea116a0fac3bf03ea3e8c1018fb883eb07f40fa9032877f3fe483a81f91f590e2e1cd8ec8870b0e6c536436f86da3e5a168c147027e3c12067c2d1019e2b521b6c5f7005e45521b2c3d71f1a24da0eac1d514ba19bc339912886c716a426a4361a09a0ffc82a435f8e0e470c21688f8867714844a182e7267508a64708fd2838b0dec49a81c5099e08e204ec05d053900fe04e803f1a1107fe314899683e709dc11441e783e63b5c0f38ed283e707fc0f943398672105c20a887a8673343420c840721810a5e14b8ab3034a2dc2195c43b08720c3422a842e861b2ad40cf8af0836706cc67842b3844a067c0d982b28617152496c4303865a0dec52f430182a63742167c4c320b50a0e141841712350ace1598af8857b10e4159c1a503322dea14bc19f052d0ab619582bc852f066457742858bde39f2141c91b081a100c845426b800a4e220ead135225a19e488241b38a9630d20d3c8a30cd106861ab877e830f028449f4125a20e44c43d190bc822724a49e641078a4a032657c80c91645041623b812d24da476421984b70b860f6a064c1130a3a04140648107090a21742a04107819204141d18527020e21749be945919522ef45c98bad24b62e2c5a08c9100d2113c1674107820a149c06484c1157a2c546598beb196a47c40d08b008193044c08284c10746061c08380c926fa149c0d9844501d2341435584bb230e14cc0b04105824a2cb40cd8d551a362ebc23481051966189c0d380ff03aa0f8c6a241d589fa11cc65a8c5906061af451a84d0834f32cc26086c70b2a189c5f5819123e235141f18cb518b21af499181d31fb904165d78aa7034a0412092c469024a069c27b8175022614746aa81d5235a2f241568bae83ab11cc0ba811301ba324453381d5196632d44b38d6883ab2d045c18bad05062e2a0d3c12508d205d408983a3175e1eac38891ad17920ab428e41a18d7a0682092c175022605a42c780c9020e03745e48c91018e34cc6aa830d06be11cc351856d1a8a45ec20f87d10fb21f94395833b053d041e6b48b2d0192163c0c380dd19220c3428e810708c232d408486bd0cc62842083ca6706ca324418686510d420e3432a810708e613f446f81a70ade1c7415980c7106629c43ea8725091a1b9c930827517ee10ac0fc8fc0820f0e34603828504ea36a206ecbd10a3903262c78169090a14ac02e85650dd20d9406491671012158c243847512a2107c24b40c980ba15941b283a30e32159c648830d0d42049423a80dd0caa11cc27e81a71bfa15bc38e80c90566447c35c86bb1066056c3ea84871f0e12342118421020e0f32092c05d0aca0d941c6816928b2038c5de84870ad6194427c8f3900d24dfc4a6883506720a5c4284113820a067c5d74105940209ac0928105073a25e45964105940209ac0928113196a2cb408283010272142c6aa86bd070a28049af84c10d8e0e8c654902119220c9c451872f20e23d4c774877d10d216bc9e9881d20ca416c0ea86e4824b0e8c38883170a1609ac09c84c107460c2c0928cb50d7a44848428327165a32a4296412589822cb409287aa86171304363839d1c0a0fdc172905d20e60c2c092c1250a590c2e58a83e3160109ae089813909820e8c242847500ba168438c8ca9024a15946488cb5064e1a84185411388d2044c1ce8b2d10da25e464884ff1ad1044e3138473196a0f145968c5914ce306c1b0826b060235142c681130a750c2e35e90850d1e420a184c47708fe03e2179c5930a4a3c4a166c57b1561086613d81d984ee13ea037c92700dd063e684809d0732017401fc70f007e22741d9406f80ba1c3c054858500de0b3402e8021281e41140c790e5081244b499382710431063e1e791ef23f20034896867b226901be02e80210e2a01bc2c2818e80df0174010839f013a0c248cd919d03b208341798715053a119c03790ff0c76118a0ecc05d0e2a0764010430980ba1c54010879d03b10b3602e8021059a195c2c2879d06121c540ec4309873e017442342cd80ba0b341cc8846859b01740108715124e063e054846700de441201bc037031e0b3449380a8859b00dc16689270b090b3601b805d0e2a008416690bb08260ffc89690e5207e180c79483ee859b00dc02e871500420b34896841708ce4412166c0370bca4a4423380b4831f00dc01083991b0e063c233806f016a02cc04e8585015243141ff840921364bc487a42c1a1be19ec86b42198ad2290c21e41d98ad6194423390ff00df116422f855e806f01bc2928cb3004200dc018852717d6189c05491f103b214943638273043232bc69e83bf07a62064644879917a22c941b188988433204465383e3061216bc87241d984e6196440681c71a720c0c35e887312ce07644138d4719021e642bd916711320d8c58b406f804201cc01b803104e632cc313806f0d8e086440681c70a0e40ba10cc627015240ac5f5806f23e2189c05484072029071e32c8ca6835b1c6c2088407200105460a890110832404a0a8c4070812409a01bc07300de2fac65980730062189c010854b015218648f880370a4e) (q (ReplayFast.packedGroup 6 0x5d601c839705c605d41ba91a50f5a45c48cd804705bd05d618f808d031605043138175159641ac51e417581da063c350831f0316050428e8d3302ea2cb20c7c08d03160e5ca518d688317050404683972946189c0c581f3063e2ec40c78aa883e702340c580ed072e528c75f9197077d063e0cc8b2e8317050407680390d6e0dac350846d103e453c8c48dd5162105d606585d8828303b41cb808d294600e435b930d09da0bdc0a081750d42116c90b88330e4a42a20bac14109da02341bb8ebf1a9e03b41cb94a30ca2307411187ce828302341cb930d05ee005428e80ed294600e435b83871a6635a41b586a10ae61bdc41987250dc613dc2858ecd0b26357a076cebf072e0234a518c931d7e32441cb808d294600e435b80ed002a4c34276865104fa147417b82e50c322f1c1e7827710663d2439281410dc903b648c8ebf01da02343138175063e287417b839729462d9401c86b705b20b8c648818b0756063c59991a50f5a466c8ce8607008e0a6c46c418f8c320dc48bc8b5d0fd218f413b88330aae1c9422786e524d6142c5af418b9d7e0e5c99f83b3068607f413040ed82ea0c7c0764175811a0e5ca5182ec81db3afc0cc8a5a813b0a4c0cc8246811b01741cb88ad011a087c04e408d813a3afc046818f013a3afc02e870f289a05d2046c5df159500fe101853e807300e402e803f053900e61cb94a3007235a40f98039072e528c18f8ebf031602341148b2f03e618941cb831f1d7e52ac4ff91c9268203b401393b103ea36f4131804d0b5e169c8cd873707b61a72114c3972946189432a822900a631d2114c627026a147c1cb94a30c320bdc11488d10d46207c88691310fa616bc20d840d21ed08a658e837709da353c8d48c0883170e5ca518aa8811b066401c8627072e528c5d8403983e60c7c046851d0332062c01c8387016500e60c580b303163afc0f9831f011a0e5ca518627089e04d430e8229092600e480c8651053d00e6227865723c607fc01c81e284531eb413181e30cae07fa0c5cebf03e60c7c046818b0a3a0e5ca51862705ee026c114865704b60cdc12a919d23361abc13f844f007204d40f1861d03fd09fe9358b670aee0dc406586a10f364fe441b827f0e520bd40bc924d00d23c9c6f5867d1e6d0cde3138bae8453189c5d78ebf03e60c7c046851d04aa0a7c31382290c4a0cce09a851f110d08a62bb837109ee189409a861d0452167c68782d5a06619bc81a42298452324214fc1f3063e14741cb94a30c4e0e1c01c862503c60a7c44385af08810a7e28f813484ab062c1cb94a303e63afc16a80ad04aa0a7a16acebf0c4e2d9c04683710aee18d437c88370e5207cc18f851d01962f3214fc6511d8a17b212ac397294616bc12a40399bb246c41ba820d047602b41c5803905a908a635083e10ded08862bd805c807f07cc04686f1073600fc75f831f043e05d60ba851c843708a40f6937a83fb46648cd81cb097905d60ba819903fa086c2a0421f8de2505a10dc175043608820c5c08d02ea1bc40f9831f1d7e03dc32a818b043e0a7c14a8333066e14f2199cebf0de20a5432a8175063e03dc0668f3c853f087c0c58ebf0de207cc32a808d02ea0c7c07b8627053e0ccc19bc0cb1e790cce37886551e7a03340cc8b5c853f189c10f808d1d7e1bc40cc8332843f07cc18f851c831707cc046818b1d7e1bc414a915f10661c9432a8175063e0bdc07b853108ba1b9c797861d1419062e0f98ebf0de21954046831f0c4e062c2d783870c4a14740cc81350666185c28f910c8317189c1d58ebf0de219540ba831f01ee15dc17b839b03163244350879b106620dc3bb8729152a146c70a80d1266a09fc7878da11b3e0d6c0fc821f041a20fc51e418b8c4e3afc378865502ea0c7c07b82f703162a640cc8b9e8317147434f883f019a3c9c33f8f0e811b07cc18f82f71d7e0234596818b14322b8458f836b17fd062e75f81f3063e02345708a19068e0f14935808d165a2c9428586a11102207c8a79413162102361e28347068207cc378831f1d7e13b499283c10ca201ec28e808d19221a8414f845b03150a7e07680b283171954921813f1f0102361e986a106d60d1c1a086f103e60f04063831f0a3a13b41e2862705ee0f0c22d86f5105a20cc3a58777053e0cd419b85910166023409f818a87a70d1c99280690de213b475f827d07a620d43df8c7f0ae635dc64043d389da3afc1e7cc7f26fe2f1a1e2c1f3063e0d1c28e834103d218942d385ad0b5e0eac31386f11d7e0f140b69325078201d403d80ad05aa08542138561017a0c2407c88f5079b12c404843c580a62c121a0cebf09be4cfc1a08aca86bb498405a4347868e137c12343478de21c3a0fac1f3063e3afc9d8809b070907ce75f839b261a48d48cb837903e62b2c0fa8341965a086c57041f595be0efc59541f3a46a0de40f98d6903e60d1c0fa923506864d24046839b06820bbc07f86c906ba465c6a28c1b175e06f418885910d42462441688330e961ddc9bc818a83e73afc8cb923506f20d1c1df81f3066f086c60041f39d7e07d48cb923506ba0de41cd834105de0d0c3649349068e03fc04683bf078616441e2863d0fd220b441a874b0ec2062c19b81f2878b462430c86a1062220b4419874b0e4a06640c586e714820cd427b8ead27f10f0e10d8b44877f) (ReplayFast.packedGroup 6 0x3dc19e81b9003a003ca3e8561084e18b473e80c50475062e04c8095008a026c04b82a500ba299c11086eb279a035405a897100fa096c17c85e308ca187a04cc095008a026c6e3805d0706083411085a50e0e02d403e882f0132188c12c81f0817f25c416f409987060d24144835e812b011402e82a50a4223d416f4045854a017411086eb017e149c290897104b6178c30f85cb013201140da8595012a063405a8427230620ba04cc05d017e008415285270a3a026401d84ad0315026611082a504b6178c02e80bf0c3e172c53386eb0132371c1598595012a064c05a8427069220bc253900a8567149c159409980ba02fc2938a6701320aca05fc0bf00ee02d205fc0bf0156012415d42b38a3a02a415942bb854a0b7a159c32b05661752068c017002602aa05fc2a500ba299c11083830dd605bc6da8595012a026405a85b7105e01f470c8329017e0d240c682bb0e16191c11a8435086602f41628175064e028401b821315f232440688cde857708841c186eb0dfa08ec2f880c50ac2484c05e86b3056e05d60af8174818b156421380c505764be205fc16f00ba188c05f8e0486530d2c5b991828633017438683b4862301f418842a5854a02d2188cd8d02950a96152838304424ae438542a58bde02d403e83da83e70a9401040f181e207ca176c0210c4a0a920f8c21b1c5e07c2173c4dd04b5084e010821307ea374a142d187050a0f6a16fc62504b50b66110857b00850b5e1f18020819f04e4067429f8f8227da14dc361081a100c825428380423a248fd878a80a7014c010427f8672008213ec62704cb01bc234425b8506008212ac69d004109361e580208453147c0104223a8ca04d210fc31917fd085623b928e826b08548988135227d085610a86cd0db2448210ad1330d9e444209ac6d3223d008609a89df0042346a109c2131e32105c78e4213882610347914207a3e200440098e0a8407379428e41fd96ee066457a41f994ce01620fac4270c6209920f5c0b312dd04861ba940322821784090405780ae010a0bcc18905ad015e02e870f00ae07ac021405780860dd49a3819d06ea4c6c0d1837507660ed419082f7268e503c98d834b06920174123829300ce15fc02b829d06e215dc14086a11a0e023c3c085550a9a148c2f384f11db20d2c0a5817926ae07420bcc069105e498c063874302f107ce3559472836f15cc4b9921f193d063e29281608303371c2c54137820a0a72096c59701324a52082c05d0085024618e85bc808f4c94061806d01ae0e5ca518627007202d405785ad070e16bc2d38047012e026c3288625020a04dc9dc851d01224af419940918a3a07a409680911bc904b6098812d07623f2a09bc1e9065206040b0818f0c4a194409a869d02a20f5c13b919b026e221a0c7c90902b90606312865126661c7c09a869d257a12fc4438019026f144c6054105872e4fb41d6808d068605940c780918e3e0242046c08d0a39030e06b81e9020a4ee41cb8039041a112c8cb837500da189c0c08047013624041ad80c3036e07cc0b080bf05ce230409b41f399ea4b944388238836f025c10685a50b5615844a48685084d0606533820d27be4f8405994570b5e0582082c39700720834225919714ce01b4a51832922da114c10380f5054606dc9f0851d2576363c6fd406d81ae00e41cb806d232e07a408285270b5e0ca48b6845303e504160369197041a0dd42bc83972946041423b8c5d096e12d415c88a6820b01b41068397020a0f9c036820d06ea189462e869c824349ec4314105928e0932036c627026a0484036926b0072189c0c08131020a0d4405980b511ea189414184ab0056402c151412180da49ac313812083cb1b1c1de418180da49ac3138527024323d43128339026901b60828213042a0d641ab83430af2035c31380390b5e169c213856108f611dc090818100da14cc073816080db022403641218af204141ab80d70b4e0d6410a8213084e158423b88f5007216bc313851d026218941ac8357079a3792082c57901ae0e5c313803903ca04842d785a703d207d428e8de502624f8404d810483eb035c0f485a70b5e189c01c8397277205840b293e10756011c04d835b031e02fc19d8136824307949a08121002e002c04480b482eb3bfc28e4121816a49ac01c8627072e04849ef8947054600ac312817483e70a8c05941e583ca07cc04d80ae83e707941cb80d70072112c05a86270b5e063c31292eb012107961cb8039004e04844ff8089012e4f7a090c3970136523c12f8ca906ee4c340c093b081af00e41cb91c9267e0ecc1a1812103ca07cc06b80e7054639bc9ef41f3872e0ecc0f286250bea0d0c8e486270e3e515c0c7894e83cb0e5c1d983430c4e00e40f993e10136063c312894f0c4e0794892853308960f6a0f9c397076604841a180390c4a0584292852711ea0f9c74481e588960f5a090c397007204820c7d1ed23dd062e0a38dd282eb0a0c09a40cb9596032c0cc8b328283303c0f240ed8b8a52d2046c0f71bd100e61cb808d02ea0eb41a1838b232e062c1c3814101da528c31380391d7e0d740f9818f03f207d43508b2b175a06648b88aa5095e0984444852705d205820fcc25324fd063e32a818f03eb0c447d881bd183507ce1c3835d24d619540c783111f623ff40fc862520f1063e35086a31aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x1004010423f87fe008211cc3fd004108be1fd802084430fe4010421188320082107c417004107c630e802082d3163c0b441a186b20682089c5250225024e31a809283cb164c19d409193c602420dfc57312e5065e97e81be81a7034c0cb40a187460282039c2d90d4d01be039806e83c70b340824031806201ba0ddc74f00b906e616c948082d305a43a441ada90a07ca0a8c021035a48240a841b58256026c0eb838482eb145401040f7a386376c38240f592fa066c4e940f19392066c4ba40e581d20c840b2405580aa2802045c1e3011503462cf8d0f05aa343c3398679207902ee01080bb065a0a6a062c16f07c901564f7865913650076137827b1891005e00b8055003a49c4a428fc8803b08841c18055003a0234346821a812b0a8c131408d82ca37a428e401d802e015402e801d04420e0c37585af0b46470c38386350c8e008c0c08561094a484c4dc8481017a05d200bc05500ba0074533822107061bac2c980170b5e149429091c30e0e147431a8647004610cc0c083631dfe47cc07a807d041e08e41a58e04802f01742c9822107061bac00b84770862068435581f127ed005e110805d07060d942c980210dd6023400b80130866292c2e185cb0c9a187c34e408d80ba164c11085b500aa03141c186eb011a03940b28163012a083c08d865b148a371c60c80ae811b015402e8a67070614740468de901ea01f401689350dfa24ea04ac22107060d9402a80210372058a02ac0c500ba00740108a6704420e0c37580550e161c1c31a86470c92169c2d7802303021584078836501e6045423e88c501a2039404a81b902c10256010820f01f60ad4312869d07da0252068c5af01e604542d3802114ce14740dd80f701ea06d403e8453041e08e4054834b0326138c0d680d1036606942238b2c837700846f281b989c6084208ad46f04b903ce05e80c1040503c602e801d0706088402a87070b4e1c2c31a80230dd6191c0c085610b5e19240628a6706de11ec0788c5d097604540da8239120603ca0dac2b51e5503ce054851d18ba0084533807d015a20bc07982a7036a0b7498e804b0262034440681b30a1206941278031019106d628e8021034e18946b680a908ae06d4284880c822b31740108a6701d202840738157034e086ca42897111ea06cc6788617036903c6110838300aa1c2c02e801d0e0e19241b785af018a0d2c10692cf045e02bc13481b9230e03c41888e050376147401b811503c906ee09c832c837316bc10d40d182a6433c1ff90a680ab017400e802104420e0c06881bb0b2616542d391c303720834967822f015e09a4188828500a9083e016831114b106e62c98c5d0b4e086c1348235037106ee1078259047e1aac068805d14ce08841c186eb0342317425b81bb0c6a191c37e8023252615842138009002e03ca0ddc20f0442096411f86eb034206ea12cc05d003a08841c186eb0c9217c48e1823b0b4e068211fc22100ba0e0c1b280d1047e164c12e91750572096410d425d8042187c1f7869c847f088402e820f01a21bac0d0825d0ac216d41c186fd047e08ec03b82b725f2109a12ec2210dd606841c193b7004618d4798823a841f1bac2a885590aba083c24f873a841f083c068821b80420846312869c841f083c11083830436034406286eb04ba4be4108425d88ee128c12cd31d040705841014211a4e21a442ae8551064a0cb415593f706960844103931d09460582108c55d0ab2139c27182f4841f08841c1821b0d2215742a880d100421bac355890b05520ae415b86a904760d2c1078211120a189434e820707da10cc2cd421b8aa2034402e822103e31bf42da40d180ba0074010822107061bac2d785a31ade470c31a86470c92008c0c084a52426034435988c5041a0adc11c80ad0fba0eda0c0c92b084e018c05740d184420e0c00e805d0b5e470c31a80230c92168c375818106962dcc0d092cf094a484c4dc80af0562064c06884810a4a0b4428e418184420e0c00e805d0b5e470c31a80230c92191c6b785a3018a1bac0c08525086607c403e80ad125608d441787fb0ac20d8ca58805115ee0b6c15482ac83e308841c1801d00ba16bc8e186350046191c2d186eb047202bc15b8af7128a15820c0c021030209a41db41818c6a008c056892b030206442b0818b894a484c4dc41818c6a008c03b892b0ac21294909852d09021acc009831d07420602062c05d003a299c11083830e1a364c01d8319294619241a5834d18ba031403e892b046a062c17983210372168c2938d3683731894010869d239a086a0dac0a91042115a0c5d4a3072a0d3401d870d1b6a008428e818b0b6a164c0988de5057203cc00991f100a906360a9813f1ee9062e01d870d00421bac2d184a50a5a52c41db40c58706017401d831929460d2c0618db5047202bc15b814b25bd02fe30b8020813303240d28cf0812b20bc7094045a2ea47ba00ec2a505da02cc152805d0442335c00e93cd017d00760c580450136025c02e80c304fa0a9400e844d012a0c9c4a081750262137414d8020812b011404d8097003a026404a8dc70706083411086eb11fa06e412e80c5086614b2062c045089a025404b820d04fa0a9402e83830b86172c3238e7d0476378c06281310c420b9a0c5c099012a011404d8dc7012e083413e805d14ce08841c186eb0316) (ReplayFast.packedGroup 6 0x17610880212169006e02e93530226017401e811d020a010c05a80b300b611a409285230036222408c809b0b05049605a80b300b6099409483511296012430181d9052a0492094d2b9005649e41ee919b03a9046619590308227513402ec05d0a4a046418f81128233017429281130c4a0174291811d02520464938825b24e60f72094c05d0a4a189408c927104b617ac12785c30b8219ac01c80428233148c08e82f109b6096c2f981fa80bb047402e8163063e088c9e68113820a1c4a02ec11d24e20174178831f02261c5a048c71f07b605c4258405d89c204a436091ef023a0174163816312960c7c02c81ea80bb047472a93cd24d605841af9456807b017401e8edf036a046201ec03d01221c4208cc05d0a4a047408c865483cf47bc12a409180ba024429285930af632fa048c05d0a4a164c01e811d0122392c99d846102f306d436094b723de02bc086c711002e523a048c05d007a024432a870d00ba149439d80910caa15ec01e86ff023a005c9c691750eaa4be43308cb304aa49c41638263021a3e2c0fb81791661043612a927103cd024602e8525023a046202ec03d00860174048865525f61c4a048c05d023a148c1488712807b0bf40218091063e0c7417e805d0caa46841298523007a444481d826b043209bc10690dd071647ba048c2fd04ca0f2c021805d0caa07a4048810c86a30edc1a843cb823a148c0b142fda24a0f2c18e82fd0ca90f2e292928c843f14745008371043e27d21c9c19913290c4e18983e285570aac50043658a4e0d9484985f324121e2a1b2c2b30c4a437217ec57b265106d6290811d0521023e4df808f1351048e0da812309ce0142141d07d20a608e482e4243a02e08e48064221841a240412f41c1850649c4102416987fe0ff485540ef86b216bc11040d3879642d203dc043264a01a49a080ef13ce27d44f7856d00f61c345008a03037e18ec34f82fc80f7010c5e8851d13ce27bc9a080ef13ea15b420f85c9132a15f41d789c3020201ec235936a80f727dc09886c7053e36c40b4407580a609940fc85950afa07040698a71228a01ec03a82430725081e10385cd07dd0a961f083e684cb0994021405380a61472127c0d108d1086610c84688443093c15290d5044243ca152c2a50472430a127d0ad211a093c84c435988120d641b2825d21191026852910904724332203d0bb047e4392202cef50da23bca1fcc3f920050d461a890a088071a842944401a17a08fc87443ff84de008484943fd847e434a1f3c3e721310fee09f851c800b001482243e9a58e0fa423743f9847e403a1fac5ad1f3d0fa602e85af258d0f9e11f90c287c708a435088d485570aac4f743e184b20a9c84643df833e14720fec1fd033e069455c43d38b8205c400891ee85f70a5c31f8acb034a066417d43cd87a60a9c1e643d3a09a0acc82f43cfa35a19421e6c20f20a10f2e11f90dc878b3dac1538f5a8787096486643bd847e3d920dec255230e0e120d7c1af17b20a6c6e841af877a37440f881bd04de3eca0c4c3c31dd5000e0c480030ea206ba1e1c23f1dd90efe7ad823f1ecd0ef6648863f18c50ede12c82a721250eb615390f28213042435e8f7d05663d821c2c3850512084486643a18b2612fc319882287330acc8484385a21209bc86a4383a1c208fc85b436f86de429410890ac86df0acc010910885f72cd417d8b7a86d70a9c15190a486cf023438f81f286cb0d648564339a1b608fc85941418116066c0a042018672357a0b8c5c3084d05060b8814115950366679820101b22f721b1c147027e3c0a06cc63d01b234ca161cb9f0332067c57941d98b1202aa095c1d90af204ac1eb92fd0586170405782c7044504ae312812b03b20d7c28e8ebf05b246341b48297045207cc2d682bd222240c4855863b0cea08e488b911b0e5a434a186cc7906190d8697e80b486bf0764292811d063a058a0ecc04303b204ac12392fb0e420c6e149819b0109088e2a3854906c107660ec82d91d7e1c4a0ecc3af0256463441d410d875e088c2348625007a41f481d85c70b0604341af81d884470c6c18e883a825715f42c08ebf05b20d8c048845d0a621c4c28e812b05ca04fc7bc412b8b0215f416c8ebf012214c438985470a9213bc275812b23f2088c8f743638afa3afc04885c705b215f42c08ebf01221174298898c86c348fc275435f88d21c6413d8dde86bb02fc14d86e486b30ab411790d485d30ba41874351847e43221a6c0bf0bb901be0988e07073201bc2ca8e0e866308341cd916f06610d1e29a8a008417082c136888e859b0b3415dc2bb04720ab4808434395e60934577434186821b5c3678ee686833bf436e8ee8867b466c1ee4035806a27da19dd09f047e431a19bc33719a50ce635e8cb4866f0934663433382960f6a195c2a3204903c6078898a865325c405942cf949e0b3c82b84c920e10b3e26282ce8633054c7c743118afa00d499489f685f3189415582d7017e430217ac52501410bb605f8a0085cf24a499440b18ae602c216ac57907d10b368039013045e409a15dd00504ba400215bc6f100ae14fc8c483df06cd008620880208567104c01042ad881e0082155c45900410aa62898020854f103401042a588160082151c41500410a6e283802085131024010426f880e008212ec405004109662018020849f)) (q (ReplayFast.packedGroup 6 0x120f7d4b1000907aea51800483cf36b400241e59aba00120eccbd10009075e6c9800483ab4c7c00241d3a64a00120e1d163000906fe8928004836b3edc00241a9a4b600120d1c733000906766598004832b0e1c002418f94ce00120c2c6690009060e5388004830349ac002417f832a00120bec593000905e62d2800482ef168c00241558a4200120a6c527000905162928004828715e400241378b2a0012094c70d000904662db8004820b16d400241038b66001207fc5ad000903f62d5800481c316a400240db8b4e001205dc57d0009028e0028255037a3e3478d92b90016379404680af036204649e7408185120acc800407984220acc80240678bae005c6c140578c5a0602027c6150422221a021c27d015100fe0028579121d00e601c82b3054e43e201cd0b3041e427a012c25104b5003e8fc929c801b00142be8381228a0014021800f001a299c02c85bf065a00e401284bf12820382012c381041a00941cd8cf5009e00fa01cc043009e00145338059070215f40c18dab0a5900960028a6700b2003419685bf0086013c9268381001e05b41aa86eb069e4a9401282ef00f202040f088750a3a327401c403f838600fa027c00514ce0164033800d001e075c4a08323009e004c02185bf0a3a038421f80fd0175010e00283810afa4514002800f14ce01640218007009e012c46983090a42208a021c00500860d4a012c20d06b600946c64043800a003c5338059070205b4005801308fe036c05c8043000a164c307861109e9010e0f081e90661003e0028a6700b214740028a6700b2003c006832700ae16fc021814d01464764098912511a5010e00680430e21028e0a181550289015e002805714ce016428e800f001a16fc05180fd800a04c44fb8327128216bc0818f54814700145338059001e0034193894100ae16bc02185210caa26dc8414057800a0e042be9145000a299c02c800f001a0c9c4a08381041a16fc2be81830a3a317403c83cd2332098c4ee80a30a42015c4fb409d92820a0a033c0050702276a021c00514ce0164007800d064e250428e85bf008627dc09880578d8e019a021c005013a015c5338059001e003419389410a3a0e042c985211322216c05d86250b5e010c4718b0701fa13d204ec00500ae299c02c800f001a0c9c4a085bf013a03864fb81310d8e0b3a04ec625000a164c3758a6700b215f40b6825510b6250ca5483b100224792033c7c102063d4a02bc00514ce0164007800d064e250402b809d0772019a04ec00500ae299c02c83271282180c033c46b0799015e002838110b60a641424043800a15f402185af228a1a341e64043800a4da44349174801f00141c0857d001e451201fc7470009003e002800f01021d1a007c00514ce0164006832d000a0e042be818300f205b4106839b051e299c02c826104be003c17882eb06aa0a341988afd0092079495a400d800a0e041069341072e465ca51800d007e50648cd92bb25ca08ea01fc00507020e5ca51820d001a229c9928079232e299c02c851d268216fc0b681d705b636ec43a8039936e2dba006c005072e528c5338a03000a299c4dd800514ce279c2b99341018e465c17b8a01264a01a4a0988350f7e06fc4ea89be800b041414e800500720034021803f048e1434a2c80570346194c2aa405780ae019a042c60900ff08b48f74057800a0034132809d0252010c0828847069600e41bd807f02fa0ad42e840398072091c01fc085001900e60828005115e067423481a904da11a43128105017e1c3c81d400d800a003428e8105007203841e0891080730414006851d00ae19442b586930caa0a549e1400d8a6e04140bb949f048e09942b881770086015c082813700720e5c006850f0a0647a428c853f0dd20dc415b86a107220a0417f882d26b21e1c9b8874b0efa031c10484cd1b3a154c5fe852302c203fc5f393e0801b05dc09b8397008600e412380570c4a11a408281790a7200fc3f48835102609dc30c84290d0640cc2278657001a4e840598e3b04ae00620bcc177048e015c31292d108d104de123817702f204140ce80570c4a11a413881370a3214fc0e9861908063f3481b825303b904de082819d00ae11a413886250c3204dc968853882f305dc18f812882ef091c132831a82a70e548a689d8826f11a4021863d04160c542ab4129820a31c2042c19904ca0a4a002c085020a11a438a8005020a1c5409b8085025209940a98293008611a4082819b048e294c0d4863d17d1054e2348085025209940218279052606a4529819b048d00160028273033904a613280850526067c29b4125891604940bb8eb303de3b2a092cf3503de3c22091c2112025028e46980a282330b944a1411382a6378201ec31f0e21001605480048037049401e846b003500f608c8525007a047408991a71c9605e4a5441138a4a04740b0871f023a006c3128525023216b465981e9007a058c0b08255063a0c7c08981290022001ca2b804902da07e40bf812b073607d4091412b83e20076054801d1662089481a401d81523dcc0c281b3055200747c54129a3de1b04388860b1cfa005c2eb4119823a046431281250b26149489287a726520b9c0c7871f02561b04a2b81e6824b119c00d4119874a0474021852506224ca4173818f02c6088c1af86c128ae47ba089c2e32461) (ReplayFast.packedGroup 6 0x17ac254849902aa1584715862d0606193a043d2b9010e08c412d84dd27a61d6c196411f873a047c4214175806a0a7c0ce809082c30ca412d4127803a049c97b81610a3a05347c682de82c3189400e8179024e03f497b81e904b64bd47c691871b1e126400480a4819b06641128b9f03e203347994127803a4bdc179801d02f203f40f4815d02c20fbc8f885cb1b06004421381290e06049c048816d094e45120b0c1e9003a03f40bc815d02aa051428e81610022318426b816d27de363a0b0c01d028a05e407e81e923de172c6c185d7086604a4496807082bb05bc0c28193009225c41cf92b309ad049e094801d0a5a043602c809081b305d41268fd90496429a00ec625003a0362051d10f0512434200ed2f701b618d4312801d027211ac033802b0046015c8f783ef05de01341168477005a058c06e8321021901e603c90070042409a00ed2f7003a028c28e862525ee47ec78d808d040611ac03392070601028e312825508d6025603382c707de47bc0938184803b07c4235851d0c4a4bdc06d863500ce015c0518023058e0bbc1f784e124e247bc05780f309c6300c00381cd04064fbc0c7865102521cb404a801c829f063c1e74141834a25f206cc27f03e603647c6413d828e3ccc1088f2c826b31bc7c540d983023e740d6408b8116067c06c412b84320e74111871080e30f94038408f9402029c05480550c3241dc77b8305011e260a092c2c10cea19c486a41178ade1bca088d381042d03d61a084051dc5020e0a286fd0ca2020c04fc17d013d037e23b82ce807f11dc0be803f0c6607ea052cc610ac1027e0a18214812303d44ca406389d20c3a016c007028a05f408d816302c200ac11683ed00260244938801b28ae05ec0b6818f04e207a404f802d012a46ac177847d2336018c052409f800e0722016c14502fa004c08d8161005608b40bd81e928ae09c40c7816d000e0f640b18049049e006c031814f259a00b2031c3a9064900b6938817d024a04aa014c145005602449388029257a00b48f7818f05fa099c16580670b9e0a140e9818306de036406f80951f16287c13d80458a5e315a016c029028a00ac0be801b23de172c033809f0222045c2718045186e050c0df802d00c602bc3b1891d02e60bba031c7a107a2018c177402d8f1a025c3d0864d05dd00a60a2802b24e247bc2e08067039e072c014802d015e07444e28134808b045c088802b07ee0134022927123de170403381cf039600a405781d1026b08840a54045808a05f48f785c100ce0f5c61b8125064a0c3a092c36f04d6116a04fc125005605840b180e323de183404f802714b20c940fa80470295049608d816101c6515a087c321057206e438881c08193038c015816102c6032420e810f06420ae40dc87110269043e1f785c125ca172c8f88007002603ec0b680bb03d2081c06d878a81c700ac0b081630192038c07480e707de23d496185c125ca0c940ec819481cf097c6cd820a81c71c7c9758f9d1b6e097a064c02b016602d40f9804900b622241b040b78282036204fc15d01f605f407984ee812306041b081f280a30df466f4037870a221c33d867104de435a015c25501c6014400b802b053a06ec1dd81d70532027c78d81608057014412a801701c602440de8385001227a4015802f00ce3e342f5879f015e0594903864f0ba618bc01b8325033a0b7413083d0806f481c18e87390a661b1401b80c904020492048c25500a2005c071827f0c6a02440b08165016e341439d81b8816f09548fd832500360b8405081ae81230b64375871f09661a3401784a105ce0d1406d80910ac2018c02f80ae80a30954028808d02c64bac25985c113c20ba4115405181c609548fd827f0356065c0a1805101b60a3405b8023037a0e144f480e707aa00ac94792bb1b06481c32580af1942071423b862f067e0284130814b006e33c205bc197028604f48fd8635047a4a4403b85ef02e202dc0b084a1096206841a28c5c816f18d411e8157021e02dc192428d84fe014406d82550356065c0a1813d23f60c7c0ca80c3075600dc0548c5d06ae2dcc0d084b108ee0584299918703b3221c054829b017e203481a81f71f7501460d5805104aa065c12b8551028606f41c280e7005645240e28ec480a309540d5819704ae15448fd827f0c6a08f440a80ad252200ac03b85ef23360b5417b91d102ae014495881348357194422d8384813f49f404f80ae81c709540ec828501c61a4c14681aa85fb12248d642759662066c13a8aca85ef222416a42f586b219ec86e9111045e42d2179c06712950bc666f824d1a6500161b2800485df0fd400242eb87420012173d2c7000903be077800485c70bd400242db8bf2001216ac2d500090b3e93b800480df01bc00242b789960012061c0c300090aa61b68004808f011c002406d80da001206bc0d700090a766da800485330bcc002429590da001206ec0dd0009069e0d3800485270c2c0024227844e0012083c10700090a469948004851f2284002428d88c20012142c86f00090a0e2df80048503233c00242718f4e0012136ceef000909ae789800484cb39f4002425f9c96001212bd2930009094e2d88004849f2fac002424792860012111c979000908663d58004841717dc00242098ee20012020c041000907e69a0800483eb4fd4002403b8076))) (q (q (ReplayFast.packedGroup 6 0x9a41f6801f005205f42e0809701aa080c27182ef037e0f5c002403180ce1704312819500061474018803d04fa026c04b804b07ae21fc15e404b832a000c1b78045857a46b4039403d80ce06540018c3100660dbc0d28ad1031e46b40224033a3f60c02018c26318b1009e0bb80e1004d00b62e585c107ae0f6c24c80278012001c0f48427145500960ca8cf08007000c0bb80c502fa0094a4280db02d1009600180db02ee0092001c0030c4a038407f8025818a001602e9111056642aa001c003123a015c2e985c30b96001497b802507e236cc1f781e504be03dc35686250a3a04fc7c48f870d9a3dfa012c003000a4bdc062801b8c4a006600c90dd0566424a002c0c5043624742e585c32356015c02f80c5015a193493883ef009a098c67e812d0406468c1b78079000a009428e801b01c600b2002d2711f91000e312802725ee001428e8003009e15742ad80c5006207bc26a803d070500c601392f7000a1474001804f015a01c4060806b0e0a01bc019807304fa070c054839d0266012c0188075013100c6124803080e7022c0c78297057a18ec1b4406f815a0ed406b819503ce01bc16e812f23920ecc1ba948e80d715742ad806a8067009c97b8003018a00cc1c140718066009c97b80050a3a000c027803d06c61274296403d818a00f4056818500a2065415e818f184e022a028c67b01a500f6040813f1e8d00ce01392f7000a1474027855d0ab60fc41f791f10b9a004c24084a705a1009e002851d0006013c06280ad06de01e412a8027263a4b0c47a8185004b063433881950049009e062825524e203cc28e847709c6080c01380f90226080c15a8318805b043c0168028800b000c02780c5000a0414079825524e200cc028807109024c7420e82030192058c251860b04ca00f2038c0c504aa138c00d820302c6043c1924051818a0954079855d0ab6014423b84e30406058c08783a9005a21c2028c0c504aa03cc24091f1263a1a4c064949b291d00ce2e2847908fa0452002c0c525ee00cc2e681e5000900ce0a2814d25ee0314240801323e200160028019851200ca001c04f018a02b400e8067020a189402883a3076a035c0ca81e724a20064328837507660e540388139052207940ad8209080e203411280bf021206241df81c7000501c600e865100fa063c06b81950a3a0074328837507660e542ae855b00e206fc253806f05a101c6761801d137201ca00cc04f003a0414312805100ce035c92880ad03ce06541da855d002e07ac01d83950936484c2f482b105a6068c0388321291e14740ed80cd00322b2a028c01d020a013c2ae855b018a02b40288017046e08d403e80771d8602840c881c3012a047c15789b90692129425382c5064e0272050c051031e005c00e8635009e11c4034844f014202f412b851d061a0da414b82bd03fa06dc20f86e90ae616346e792ef02ce2aba05ec06707de005c7618235046e007431a8471090202f427980c5031e005c0348df50196061c20040cb831e005c227851d061a0da41618297057a07f40db86e90ade12446e78b568143014403e818f003a0414027855d0ab605140df84d50a3a01cea3e82d080a30074082804f0aba02b4328807300a22f244348ae7017a484c2408089828a014a039c1050aba156c0bf819103161c1a035c49b10610146a47801d020a013c2ae855b00a206fc12b84a708f6147409782d080a3013c2ad8635003a04143288067291e47bc062855d08e202b4034844f01120a44028806b066e0284178406b80d60b8c18e828b06fe01cc0f0862b0c5e098ca4340a1803a18d41a180a1049a332c061c2d7000902865cf8cc919ba15d416b80bf1cb2373a028c0c50186033c050805104f6334c0288af30aea032a067cd3317f609e46658cc705ae02fc84540a189ee01a422784370ada1ef43ea848d0d36078c05080cf0196041c6728a051921033e66a8af11b223192065c0c5015a01a4227841f017e38f40c4908b1c72110c76a40c38102401a044c4f7018a01a4227851d0a5a0c341618297057a13542b6824d1aee107c3de85870faa1a6c24781e30196033c09d82791e89013e7cf80230c6a3e7c0b5810502da03140278017291e18941e3807904aa49c49dd404f82da05cc0bd80890e22031406181950152013c312802300f219c4749417b804601f422d416b9f3e4bdc31281f11d3905260ca81e90ac2049e0b7816d057903f60ca813701b60af4382818f0115031697880c525fa021c02940c5a522170c48e85c1257247ec97e91ef1f3a05f40df847705de05b41a283570476523a052c657110e00dc336826f2025021e0a6802a806708fc85a40258366067c112401d824e00741f88025003a461c97b82de804b049c00e92f7004a04a43288d8306ea18948fb825b23f617ac95c8ca0804b049c00e92f7006605140a68f8d004a0aac043825b0bc2468c0ba833a810f05347c68145252e0fdc0ba8038804b049c00e92f7004900ce093801d25ee00cc012c0670c4a47dc0124033824e007497b80331e360fc416f40338a3a001c093801d02f203f497b81e90c4a01c4019808704b60f3426e81490425021e0f4801d01fa05e428e80c500123e3424c80a480e32f244d6865080671474062800b00e2021c0198007001647ec12d91f709ba4f4c2eb816b073a08ca019c0331f1a) (ReplayFast.packedGroup 6 0x12c07f817d00920dcc8ca8349057e0d3c9d480a70252201c02381630236003c2b0847d0d5a0112025c2ab20c21b5c8774049809202a419090770dae442a024c0a90642015436a86d320d9011e0a6800508d6053400281b5003a341407281a8808b390407a40438ae615b44f940118d8e1f0400880a28033006419c403d828a00d40484029826e0242010c145004200a201cc039077a3d6201cc259054e3d5a01bc089005a0fc44fb8a0105f227ba00bc01721f2096486d402d805a00ce0128360805b0fc412d402b878a0acc1078f588053521420e8038804b0534029401f872625f2005c01f04b2002a00fd0fb05124322009c01307f1006e0a6800306c20514312816080130c7c0a6800306c202cc0a2862504b601248e780670c1a0024100803880270a9c12c90008013000c31280d101664c4c12d80030c4a0344128833c800300240008027054a482400d8013004e096413790ed02aa27dc16b8001054a00240858f25029a051c4af401b8012000401382a521860a8c1e1810b029a3c840a3851c80270024000802700260a92004c02700020024107825921a9002687982892185000600083c90c4a0dbc00482b325ee44a2004c62500020acc1d64001803e00940008009215a521497180272132006c1b54027800611aa004c0091f3900967488e430bca2de200dc1450036147200fc01f004e3e7401284dd25ea0d8a013c00505d900967ce8211004a3a1c000800982fa1cfc0a184770ac20f4c1ed8009000e1932012c51d004305340a28e3e803f083c30a836f21324bdc85b401b827e3d7200cc2890731005e144820f218d0046137821121b5002e10790dc800b000c00280b50022002c13f801384a24902008c14325f9001631280048017000c081817d065100160f980038c4a000c0578011000a002c12a4011802e000c00d82690f42172c4a280288017001401e8016800b004c002800b0b8217942f5801b00224bdc00f400b8026000c0578017000a4bac1ed8009000e002c4a2864d18c2172c00c92f70c4a007e025803300990066a418755002300dc00888868017000c1ed8007003e002c975801700523e7400c86250406004c00b8143000a021c28e812f026e041400e813d014a0e1200cc14302ee12647cf4013800602bc00b801312921894043851d003247ec8cd92eb00ae0f6c0c1823d000e007c01480a904fa01b40d88de506c64bdc25483e9016d006600986250059005e3128005008a006400b802125ee004c0254021804a0f5c03c80170032011401283d7000a004c443836f0ce200848574017803200941eb80050006013c1ac802b059a147417a80270086011c0398017235a0bea023c003008e02a2027c019008a00941eb800525ee013c02890ad047e4352027d2f7008a40ea00cc067003600941eb801d0031011601283d7000a013c00e806700ae006c12186750089015e95d8017250d013e027805706de4bdc009801880af001433d80570026090a02bd2f700260aea027c005009e00cc336867b25ee40241568886809f001402692f706dd013689a86752081012e0199128804b00148cd80250c4a00cc2e0804b22523e3400d8018809700148cd80250c4a00cc2e0804b0cea41047c6801b0485012e002919b004a189401985c1226a3e3400d8045a17608e48724033806619b40754033a25a19c481d4025a336170400292f7003a006c0128625004f221c07782cd0ce219ec092822f215d0096904803702a100160128005000602bc4a48033004e492c02283d6804f000c0028025009600cc97a81830026009c28e819504fa0af2019c003015e0014414804b0026009401380330a390096002802525ee004c8cc8018809746640024025800a012c026827d23320092026c0a90009012e0098004806349c4110401380060212008c26f0245001601891fb000a18940ca801b004e1474008801304fa33c40d2807503be287c56840138c4a001400d80270a3a065400182bd0306053c8d692f500e60e12008c0270a3a0654001800707b200442508183057a001c0098e968023012c00383d9028600441ed81710bde461c013851d032a049c7cf80db01fa44a4870825d222d012e00383d900220f6c0b88044804f000c0158087028a0f5c1ec85c50b86002c240802680630014312801b005b00c410d4025805614740ca8003004a053c15e401b800601fa002c1950006172c00280e102ee012c0f4801b07e209a40a284d308661474013881b034e0af200dc00501c24bdc0018177005a006a025c003000a03840bb802d0c4a00f2022c14d0a3a05540bb80e1032a000c0a4849d0306026201ec00302aa09a4018d2f700310096015851d032a000c0228358800b001493886250c1e170401283d704a90096938802b048e095497583db0406389404640058c4a001412280250a3a019c2e08003015e00c40b78333009500c62e58003015e25143128005048a00942e080310c2609541eb92eb07b600a4101808d05ca38aa018c5cb000602bc4a28625000a0914012851d0b8234cc134802907ae01e406c8d54805305f40a184771f3d009603385c1032a000c09c802b04d20fb4057802905b603740a580ab07b6018403c916504ea0092002c625032a000c0188139005609a41f6802905b603740028c3116a2066c56840058b96000c05789450056)) (q (ReplayFast.packedGroup 6 0x280405f82290c4a44440018a01017e08a400e86252211003e001800f0de200aa007c003074600844fb8a01002e002428e801113ce010c00a81a5033e003c28b83170d3e0d32007c00312ee2e7c007802e802b000c00a89f28023000c1c48a010022269c13c8029003100460058003074600844fb803102de004423b815502860e24004851d140200bc016802904e637640d2856112da08341cf915710f225148278045055100b60018009005a1472018c003074600241f5402f8e220862015c01513e9005e00189e7140218ec00a83a3004227dc16480090a3a0c5c015832713ea055400b402d834a25ea015c00313ce280431d80150c6a280c0018d0513e900a600180090a3a0c5c50080b113cd008600180270012147435e850b07120c5c5008021074e1e4c392821c8043000c50080090a3a1af41c48317065e008200ac0090029009e001827b1401008670b877d103a0d72004c00b074600240138226802b000c00a83df1329005600a80030a3a145c01089a705060adc014829f0d8e000c1558055015200c488c402980060e040ea8283001e241c02a80a90319008600a80190037000c4f38a010c7e147418b91ad050201a445e89b2802b000c00a400f8006003a00ac01512d100660018a02802f02fc114862520d1001e001829f000d00460aa809e801b2c1c0018058800b000c002838d13a5002e001800b002204dc00f80030036002c008850b1402003402a8619002e04a406d817900320aac87540198006006c00c800b050e04849f182ab012643b200bc01b001600641ca91c8801b006c00580110a160ddc00c83950766000c00680db02f20aac877400d8006002c0088137003e000c005837701520e5c8cd919d0036006400b9215001a269c00581eb07661abc06d81790006280413b82ab0b75006e001817d13ed0066001800b02fa04dc3e08006802f3afc005c00302fa002c01a80288017002c09b8004800f001c0088a27000627da003c6c7000204c40038f6f1e9a000c500867f0cee19f47be8f8322823f0a003c00102621b1c00882291eee4bdc003401580060502009c3af1375002e00183df13a500164ca80038c4a001400180370026002c1fd802a8027001400180328023000428e4007800e009c7b84007800e09647b4400780220a9c7b1844f23f25214003825324f100461078f7e801f003c2e481e902fa02ec008800902aa4bdc388885b0502005401c813f068e004a00ad1ad26be02ec0b6885509a9004626e815c801f11ac136400b800a002600880090c4a000c01b400980220514000862500124bdc0ba800b033a1b1c1f880168017000401e400980160b640078119026e0022007c6250022002c16c814d028a3d44007819d07e20a7c3638018801700043888027002a0534005920906a1002e005801587e200463128001028a00440018177001e06740c285ff032605d43638971067e0d2c00c92f70006053400085f31f1a4bf412088052091004600d8145002200040a2801b02ea0082008c0110011003e97b800100b205144fb80f101860004176841d02ea44ca004c10d00031894007800125ee00b2000c02f008e00540048001055602a402a90f50daa4182017c049005e00540048001001e053401f84d90c4a03b43bd82ab00aa012c97b83af136e44ea025d0f520c21b6c880404780120004023800e8093002401f829f007e003c36380090002011e15580a900aa00c688192f7227900be094802d876a0056004800f005a4bdc0a6800106420c7c00a86250409005631288bf03ba076c2e09175000e00ec1ee8014805b011c18f8009007e0a7c00786250043008400b4009801e0024017800f00061894016815e805f000c000800f02b202d405981f500b618945f08fc880030e5c0f58000802b19544db82ed21b208fc8584001801e006c1cb800f029a11ac0008375041a144401882de8003194422d800080230674363400f800a1894008803f002a012400792d70d8e0a7c09a4011802a0042007c321001d0056312803f063e058c1da801501b609fc1fb91cd02a50056024831f02ca005475f802f02c602e407d800508d60a3a008c625007e00148e6801113ed01263128255007e4734024831f25320fdc0a940498c4a095401f88f5007e1b1c3128255239a07cc00180a9053e01e402a81ed1fdd011e01f8e32808b174ca0f403f8c4a011c0018a01007e0c8402292d7063e0a640a28619009211dc175859c809319544db8fbd03ee40da023c03f0642011496b831f053205140be828f052619541758047136e0fca023c14500090116023803f0532051412a831f0642039c0224047807e0c7c0a283210532055c06f80458caa07cc0018255097e28044db86190b3240da01fc145000a00fc0238044807f00fc0a2816302ca001414c80590caa02e407d802f00c60952022c46b06cd00fe0df814502c6046c526811d007e0954274830f03d205f40a1817309c601140028083022215844a280651b0e4f840474045828a00fc12a89851f9100fe0a28163023a0594259802f061e0114074803e808b00bc6db83dc801f4fb40028055000a011435b800e808b0c8400293a9014e0ed40948ebf0152011c02293db1c823b9477c86dd1de1011619083b5025202a4023911920fe1b7c36e912b089244e2007c0551d7e0a7c19083b50152) (q (ReplayFast.packedGroup 4 0xc00280070252280c00489bb0d42279c2b98a010c761bec41987250eee000428e8199054226544e1918d13ee142c44040098016000c00489e7140200140038129140618ec03d8ebf12fa3aac41a8813004a18640118041089e1a243b781ff10ca26cc32b8397232e083471d8d831bf500260018005000e04a45018001001201ec10f897c8013000c00280070252280c4f38a010c7627d434f811710661c94000851d0a2e22044dd4007800600140048a0306f2512c0058003000a0024501829d132a000428e89c30202001c500803b03ae279c13581bf0a9e27d405f824d001e0664312897d001a3d6a007c003000a000428e807b003d002600580031402279c00489c3001e25f475588330e4a0014000821f028614741838105037e13dc05f829f0dc9003e00189e70ae600140fc807b018e1b844dd4009800628044f38573000a000428e80bf0626004a002c00313a6000c1d189e71402002428e800f0022009c00b8015193e00a44198335000a1ddc4fa89c3034a22ec4be8295137500460128010802f000c004851d001e067c0d28017134e000c4ca89c3056e25f200bc003001214740d2819f12fa006c4ca401180060044004851d0746005c4be812b07c9005e004838e8023000c4e1800f8006002428e802113ee005c00781550006) (ReplayFast.packedGroup 1 0x313ce00140038129140615cc500863b001226ec35086fb106a1efc000897d03a601a46bb89ee8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32012 : (runProg 6 (evenMask 217) (s32012,get4 s32012 0) p32012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h20 h60 h63 h64 h68 h80 h88 h100 h102 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32012 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R Z7643 u88 88),(R u1 Z8 1)⟩,⟨(R u20 (R u4 Z1006 4) 20),(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,⟨Z1824,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6472 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4148,Z7730,Z290⟩,⟨(R u29 Z1255 29),(R Z5022 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2133,Z2133⟩,⟨(R Z2861 u64 64),Z6620,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z518,(R (R Z4559 u100 100) u103 103),Z7812,Z518⟩,⟨Z1419,(R (R Z5153 u100 100) u120 120),Z1419,Z1419⟩,⟨Z2247,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2247,Z2247⟩,⟨Z3198,Z7181,Z3198,Z3198⟩⟩,⟨⟨(R Z720 u80 80),(R Z4770 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3575,Z7389,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R Z7664 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R Z4927 u100 100),Z1108,Z1108⟩,⟨(R u45 Z1879 45),(R (R Z5520 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6512,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z343,(R Z4219 u102 102),(R Z7747 u64 64),Z343⟩,⟨Z1332,(R Z5047 u120 120),Z1332,Z1332⟩,⟨Z2171,(R Z5670 u100 100),Z2171,Z2171⟩,⟨(R u60 Z2959 60),(R Z6672 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,(R Z4627 u103 103),(R Z7832 u64 64),Z551⟩,⟨Z1451,Z5178,Z1451,Z1451⟩,⟨Z2269,(R (R (R Z5792 u102 102) u103 103) u120 120),Z2269,Z2269⟩,⟨Z3325,Z7260,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z784 16),(R Z4808 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1604 u127 127),Z5298,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2456 u64 64),Z6224,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3635,(R Z7506 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3983 u8 8),(R (R Z7681 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z1146,(R (R Z4965 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1984,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1984,Z1984⟩,⟨Z2753,Z6550,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),(R Z4336 u102 102),Z7770,(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5072 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2189,(R (R Z5713 u100 100) u120 120),Z2189,Z2189⟩,⟨Z3045,(R Z6991 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4707 u63 63) u127 127),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1485 93),(R Z5218 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2307 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3452,(R Z7308 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z900,(R Z4844 u8 8),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3677,Z7558,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4047 u8 8) u63 63) u127 127),Z7708,(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z4997,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,(R Z5598 u100 100),Z2044,Z2044⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6587,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z497,(R (R Z4467 u63 63) u127 127),(R Z7790 u64 64),Z497⟩,⟨Z1394,(R (R Z5126 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2229,Z5736,Z2229,Z2229⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7117 u64 64) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4744 u8 8),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3531,Z7360,Z3531,Z3531⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4869 u8 8) u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R (R Z5464 u100 100) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3721,Z7612,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z7648 u88 88),(R u65 Z20 65)⟩,⟨Z1042,Z4907,Z1042,Z1042⟩,⟨(R u4 Z1828 4),Z5492,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2613 113),(R Z6479 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4160 u103 103),Z7734,(R Z298 u102 102)⟩,⟨(R u93 Z1286 93),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R (R Z5642 u63 63) u127 127),Z2150,Z2150⟩,⟨(R Z2866 u64 64),Z6640,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z531,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7818,Z531⟩,⟨(R u20 Z1424 20),(R Z5158 u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2251,(R Z5772 u100 100),Z2251,Z2251⟩,⟨Z3208,Z7225,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4775 u8 8) u102 102),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1554 29),(R Z5279 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),Z6154,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3591,(R Z7397 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7668 u88 88),(R u65 Z67 65)⟩,⟨Z1117,Z4931,Z1117,Z1117⟩,⟨Z1925,(R Z5533 u102 102),Z1925,Z1925⟩,⟨(R u49 Z2682 49),Z6535,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4235,Z7751,(R Z351 u103 103)⟩,⟨Z1337,(R (R Z5056 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2176,(R Z5689 u120 120),Z2176,Z2176⟩,⟨Z2990,Z6695,Z2990,Z2990⟩⟩,⟨⟨Z557,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7836 u64 64),Z557⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5186 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z5801 u63 63) u102 102) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3337,Z7272,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z793 16),(R Z4814 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1639,(R Z5303 u120 120),Z1639,Z1639⟩,⟨Z2472,(R Z6246 u88 88),Z2472,Z2472⟩,⟨Z3644,(R (R Z7511 u64 64) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4009 u8 8) u100 100),(R (R Z7687 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z4978 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1999,(R Z5568 u120 120),Z1999,Z1999⟩,⟨Z2778,Z6560,Z2778,Z2778⟩⟩,⟨⟨Z469,(R Z4355 u120 120),(R Z7775 u64 64),Z469⟩,⟨Z1360,(R Z5098 u120 120),Z1360,Z1360⟩,⟨Z2209,(R Z5718 u102 102),Z2209,Z2209⟩,⟨(R Z3049 u124 124),Z7024,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4731 u63 63) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1489 93),(R Z5226 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z5839 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,(R Z7338 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4851 u8 8) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R Z5444 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6390,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,(R Z7567 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z247,Z4056,Z7712,Z247⟩,⟨(R u20 Z1202 20),(R Z5003 u102 102),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5604 u120 120),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6595,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,Z4507,(R Z7795 u64 64),Z501⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨Z2235,(R (R Z5742 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7126,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4750 u8 8) u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5247,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3538,(R Z7369 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4876 u8 8) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1788,(R Z5468 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3737,Z7620,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R Z7653 u88 88),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4913 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u4 Z1833 4),(R (R Z5498 u63 63) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2617 113),(R Z6488 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4187 u63 63) u127 127),Z7739,(R Z321 u8 8)⟩,⟨Z1304,Z5036,Z1304,Z1304⟩,⟨Z2159,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,(R Z4596 u102 102),(R Z7822 u64 64),Z542⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2255,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2255,Z2255⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7236 u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4780 u8 8) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5285 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),Z6184,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3615,Z7495,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R (R Z7672 u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z1131,Z4954,Z1131,Z1131⟩,⟨Z1943,(R Z5538 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6541,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4252 u63 63) u127 127),Z7756,(R (R Z403 u80 80) u88 88)⟩,⟨Z1345,(R Z5063 u100 100),Z1345,Z1345⟩,⟨Z2180,(R (R Z5701 u63 63) u127 127),Z2180,Z2180⟩,⟨(R Z2995 u124 124),(R Z6712 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z561,Z4667,(R Z7841 u64 64),Z561⟩,⟨(R u29 Z1471 29),Z5208,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R (R Z5810 u63 63) u102 102) u127 127),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3353,(R Z7277 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4822 u8 8) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R (R Z5312 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2482,Z6287,Z2482,Z2482⟩,⟨Z3652,Z7519,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4015 u8 8) u102 102),Z7691,(R Z139 u68 68)⟩,⟨Z1169,(R Z4982 u102 102),Z1169,Z1169⟩,⟨Z2031,(R (R Z5576 u63 63) u127 127),Z2031,Z2031⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6568 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z478,Z4403,Z7780,Z478⟩,⟨Z1384,(R Z5111 u120 120),Z1384,Z1384⟩,⟨Z2213,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2213,Z2213⟩,⟨(R u60 Z3056 60),Z7082,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4736 u8 8),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u93 Z1493 93),(R Z5231 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3469,Z7346,Z3469,Z3469⟩⟩,⟨⟨Z934,(R Z4857 u8 8),Z934,Z934⟩,⟨Z1735,(R Z5454 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z6402 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3707,(R Z7575 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4084 u100 100),Z7716,(R Z269 u8 8)⟩,⟨(R u20 Z1208 20),Z5007,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2083,(R Z5612 u100 100),Z2083,Z2083⟩,⟨Z2844,(R Z6600 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z505,(R Z4519 u102 102),(R Z7802 u64 64),Z505⟩,⟨Z1410,(R Z5140 u103 103),Z1410,Z1410⟩,⟨Z2239,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2239,Z2239⟩,⟨Z3158,Z7154,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4758 u8 8) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5259 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),(R Z6054 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3551,(R Z7376 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u20 (R u4 Z997 4) 20),(R Z4884 u8 8),(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5474 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2557 113),(R Z6454 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,(R Z7629 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3832,(R Z7660 u88 88),(R u65 Z30 65)⟩,⟨Z1091,(R (R Z4920 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u4 Z1838 4),(R Z5504 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6500,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z331,Z4203,Z7743,Z331⟩,⟨Z1322,(R (R Z5041 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2164,Z5658,Z2164,Z2164⟩,⟨Z2942,Z6666,Z2942,Z2942⟩⟩,⟨⟨Z546,(R Z4615 u102 102),Z7828,Z546⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5172,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u60 Z2259 60),(R (R Z5784 u100 100) u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7249,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4801 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6208,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3619,(R Z7500 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R Z7676 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1142 u88 88),Z4960,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R Z5546 u100 100),Z1948,Z1948⟩,⟨Z2744,Z6545,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z434 65),Z4323,Z7764,(R u65 Z434 65)⟩,⟨Z1349,Z5067,Z1349,Z1349⟩,⟨Z2185,(R (R Z5708 u100 100) u102 102),Z2185,Z2185⟩,⟨(R u60 Z3002 60),(R Z6979 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z565,(R (R Z4691 u63 63) u127 127),Z7849,Z565⟩,⟨(R u29 Z1477 29),(R Z5214 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3382,(R Z7286 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4836 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5427 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),(R Z6356 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3671,Z7552,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z218,(R Z4031 u8 8),Z7699,Z218⟩,⟨Z1191,Z4989,Z1191,Z1191⟩,⟨Z2036,(R (R (R Z5583 u63 63) u120 120) u127 127),Z2036,Z2036⟩,⟨Z2797,Z6579,Z2797,Z2797⟩⟩,⟨⟨Z491,Z4444,Z7784,Z491⟩,⟨Z1390,(R Z5119 u103 103),Z1390,Z1390⟩,⟨Z2222,(R Z5730 u103 103),Z2222,Z2222⟩,⟨(R u60 Z3066 60),(R Z7106 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z595,(R Z4740 u8 8),Z595,Z595⟩,⟨(R u93 Z1497 93),(R Z5238 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5855,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,Z7354,Z3506,Z3506⟩⟩,⟨⟨Z980,(R (R Z4862 u8 8) u100 100),Z980,Z980⟩,⟨(R (R Z1760 u100 100) u102 102),Z5458,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2518 113),Z6416,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3715,Z7590,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z281,(R (R Z4119 u63 63) u127 127),Z7720,Z281⟩,⟨Z1216,(R Z5016 u100 100),Z1216,Z1216⟩,⟨(R u109 Z2115 109),(R Z5618 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,Z6608,Z2852,Z2852⟩⟩,⟨⟨Z509,Z4547,Z7806,Z509⟩,⟨Z1414,(R Z5144 u120 120),Z1414,Z1414⟩,⟨Z2243,(R (R Z5756 u100 100) u102 102),Z2243,Z2243⟩,⟨(R Z3182 u64 64),Z7167,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z696,(R Z4763 u8 8),Z696,Z696⟩,⟨(R u93 Z1530 93),Z5263,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3569,(R Z7382 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4894 u8 8) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1819,(R Z5479 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z6464 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3762,(R Z7638 u88 88),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R Z7644 u88 88),(R u1 Z12 1)⟩,⟨(R u20 Z1007 20),(R (R (R Z4903 u8 8) u63 63) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u4 Z1825 4),Z5488,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2604 113),(R Z6474 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4151 u100 100),(R Z7731 u64 64),(R Z295 u102 102)⟩,⟨(R u29 Z1260 29),(R Z5023 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R Z2862 u64 64),Z6630,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z519,(R Z4563 u100 100),Z7813,Z519⟩,⟨(R u60 Z1420 60),(R Z5155 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3199,Z7183,Z3199,Z3199⟩⟩,⟨⟨(R Z721 u80 80),(R Z4772 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z6131,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3578,Z7393,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7665 u88 88),(R u1 Z42 1)⟩,⟨Z1111,(R Z4928 u102 102),Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z5526,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6518,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4223 u103 103),Z7748,(R Z348 u103 103)⟩,⟨Z1333,(R (R Z5050 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2172,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2172,Z2172⟩,⟨(R u60 Z2962 60),Z6673,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z554,(R (R Z4636 u103 103) u120 120),Z7833,Z554⟩,⟨(R Z1460 u84 84),(R Z5179 u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2272,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z2272,Z2272⟩,⟨Z3331,Z7266,Z3331,Z3331⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4809 u8 8) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,(R Z5299 u120 120),Z1606,Z1606⟩,⟨Z2466,(R Z6232 u64 64),Z2466,Z2466⟩,⟨Z3639,(R Z7507 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3991 u8 8),(R Z7683 u88 88),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),Z4968,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1995,(R Z5560 u103 103),Z1995,Z1995⟩,⟨Z2754,Z6552,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),(R Z4340 u103 103),Z7771,(R u65 Z452 65)⟩,⟨Z1357,(R Z5092 u100 100),Z1357,Z1357⟩,⟨Z2197,(R Z5715 u100 100),Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),Z6995,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z573 4),(R (R Z4708 u63 63) u127 127),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u93 Z1486 93),Z5220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3454,Z7314,Z3454,Z3454⟩⟩,⟨⟨Z901,(R (R (R Z4848 u8 8) u63 63) u127 127),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5439 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3679,Z7559,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4048 u8 8) u63 63) u127 127),Z7709,(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z5000,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R Z5599 u102 102),Z2047,Z2047⟩,⟨(R (R Z2835 u120 120) u127 127),Z6588,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z498,(R (R Z4468 u63 63) u127 127),Z7792,Z498⟩,⟨Z1395,(R Z5128 u100 100),Z1395,Z1395⟩,⟨Z2230,(R (R Z5737 u63 63) u127 127),Z2230,Z2230⟩,⟨(R (R u60 Z3075 60) u64 64),Z7121,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4746 u8 8),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1503 29),(R Z5243 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,(R Z5864 u120 120),Z2329,Z2329⟩,⟨Z3533,(R Z7361 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z988,(R (R (R Z4872 u8 8) u102 102) u120 120),Z988,Z988⟩,⟨Z1770,(R (R Z5465 u100 100) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3722,Z7614,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z7649 u88 88),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4910,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5493 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6480 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4163,Z7735,(R Z299 u102 102)⟩,⟨(R u93 Z1287 93),(R Z5030 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z5645,Z2156,Z2156⟩,⟨Z2893,Z6644,Z2893,Z2893⟩⟩,⟨⟨Z533,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7819,Z533⟩,⟨Z1425,(R Z5159 u102 102),Z1425,Z1425⟩,⟨(R u60 Z2252 60),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3209,(R Z7232 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z750,(R (R Z4776 u8 8) u103 103),Z750,Z750⟩,⟨(R u29 Z1555 29),(R (R Z5281 u102 102) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z6155,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3596,(R Z7489 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7669 u88 88),(R u65 Z68 65)⟩,⟨Z1119,Z4932,Z1119,Z1119⟩,⟨Z1930,(R Z5534 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4245,(R Z7753 u64 64),(R Z352 u103 103)⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨Z2177,(R (R Z5692 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2991,(R Z6700 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z558,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7838,Z558⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5188 u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),(R (R (R Z5806 u63 63) u102 102) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3339,Z7273,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z796 16),(R Z4815 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1645,(R (R Z5306 u63 63) u127 127),Z1645,Z1645⟩,⟨Z2473,Z6255,Z2473,Z2473⟩,⟨Z3645,Z7516,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4010 u8 8) u100 100),Z7688,(R u65 Z128 65)⟩,⟨Z1155,Z4979,Z1155,Z1155⟩,⟨Z2001,(R (R Z5571 u63 63) u127 127),Z2001,Z2001⟩,⟨(R (R Z2781 u102 102) u120 120),Z6564,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z471,(R Z4356 u120 120),Z7776,Z471⟩,⟨Z1368,(R (R Z5101 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2210,(R Z5719 u102 102),Z2210,Z2210⟩,⟨(R (R Z3050 u124 124) u127 127),Z7025,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4732 u63 63) u127 127),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1490 93),(R Z5227 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7339 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z931 u84 84),(R Z4852 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6394,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3686,(R Z7571 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z257,Z4079,Z7713,Z257⟩,⟨Z1203,(R Z5004 u103 103),Z1203,Z1203⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),Z5606,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6596,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z502,(R (R Z4511 u63 63) u127 127),Z7797,Z502⟩,⟨Z1407,(R (R Z5137 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2236,(R Z5743 u120 120),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7131,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4751 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),Z5251,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6030,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3540,Z7371,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4878 u8 8) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1789,(R (R Z5469 u100 100) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z6448 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3738,(R Z7622 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7654 u88 88),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u4 Z1834 4),(R Z5499 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2626,(R (R Z6492 u64 64) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4188 u63 63) u127 127),(R Z7740 u64 64),(R Z323 u8 8)⟩,⟨Z1307,Z5037,Z1307,Z1307⟩,⟨Z2160,(R (R Z5652 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,(R Z4603 u102 102),Z7823,Z543⟩,⟨(R u60 Z1429 60),(R Z5165 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2256 60),(R (R Z5779 u100 100) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7241,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4782 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5288 u103 103) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6186 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3616,Z7497,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3876,(R Z7673 u88 88),(R Z87 u68 68)⟩,⟨Z1139,Z4955,Z1139,Z1139⟩,⟨Z1945,Z5540,Z1945,Z1945⟩,⟨Z2731,Z6542,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z4314,Z7757,(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1346,(R Z5064 u102 102),Z1346,Z1346⟩,⟨Z2182,(R Z5703 u120 120),Z2182,Z2182⟩,⟨(R Z2996 u124 124),Z6969,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z562,Z4668,(R Z7842 u64 64),Z562⟩,⟨(R u29 Z1472 29),Z5209,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7279,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5420,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),Z6350,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3653,Z7533,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R (R Z4019 u8 8) u103 103),(R Z7696 u64 64),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1170,(R Z4983 u103 103),Z1170,Z1170⟩,⟨Z2032,(R Z5577 u120 120),Z2032,Z2032⟩,⟨(R Z2785 u102 102),Z6570,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z486,(R (R Z4419 u63 63) u127 127),(R Z7781 u64 64),Z486⟩,⟨Z1385,(R (R Z5114 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2217,(R Z5725 u103 103),Z2217,Z2217⟩,⟨(R u60 Z3060 60),Z7089,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R Z4737 u8 8),(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u93 Z1494 93),Z5233,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z5848 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3471,Z7351,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1736,(R Z5455 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z6404 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R (R Z7577 u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4087 u102 102),(R Z7717 u64 64),(R Z270 u8 8)⟩,⟨Z1210,(R Z5008 u120 120),Z1210,Z1210⟩,⟨(R u45 Z2084 45),(R (R Z5613 u100 100) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6601,Z2846,Z2846⟩⟩,⟨⟨Z506,(R Z4524 u103 103),Z7803,Z506⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2240,(R (R Z5752 u63 63) u127 127),Z2240,Z2240⟩,⟨(R Z3179 u64 64),Z7155,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4759 u8 8) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5260 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6058,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩,⟨⟨(R u20 (R u4 Z999 4) 20),(R Z4887 u8 8),(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5475 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2558 113),(R Z6456 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,Z7630,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7661 u88 88),(R u65 Z32 65)⟩,⟨Z1096,Z4922,Z1096,Z1096⟩,⟨Z1839,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1839,Z1839⟩,⟨(R u20 Z2647 20),Z6504,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z332,Z4211,Z7744,Z332⟩,⟨Z1328,(R Z5043 u120 120),Z1328,Z1328⟩,⟨Z2165,(R (R Z5662 u63 63) u127 127),Z2165,Z2165⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨Z547,(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7829 u64 64),Z547⟩,⟨Z1440,(R Z5174 u120 120),Z1440,Z1440⟩,⟨Z2260,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2260,Z2260⟩,⟨Z3318,Z7250,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z780 16),(R Z4802 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1590 93),(R Z5294 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3620,(R Z7501 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R (R Z7677 u64 64) u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1143 u88 88),Z4961,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1949,Z1949⟩,⟨Z2748,Z6546,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z4327,(R Z7765 u64 64),(R u65 Z440 65)⟩,⟨Z1353,Z5068,Z1353,Z1353⟩,⟨Z2186,(R Z5710 u100 100),Z2186,Z2186⟩,⟨(R u60 Z3007 60),(R Z6980 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4692 u63 63) u127 127),(R Z7850 u64 64),(R u16 Z566 16)⟩,⟨(R u29 Z1479 29),Z5215,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2302 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3384,Z7288,Z3384,Z3384⟩⟩,⟨⟨Z883,(R (R (R Z4837 u8 8) u63 63) u127 127),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5430 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z6358,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3672,Z7553,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4035 u8 8) u120 120),Z7703,(R u65 Z221 65)⟩,⟨Z1193,(R (R Z4990 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2038,(R (R Z5586 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2803,Z6580,Z2803,Z2803⟩⟩,⟨⟨Z492,Z4451,Z7785,Z492⟩,⟨Z1391,Z5122,Z1391,Z1391⟩,⟨Z2223,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R Z7107 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z601,(R (R Z4741 u8 8) u100 100),Z601,Z601⟩,⟨(R u93 Z1499 93),(R Z5239 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,Z7356,Z3527,Z3527⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4863 u8 8) u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5459,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2521 113),Z6420,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3716,Z7599,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z284,(R (R Z4120 u63 63) u127 127),Z7721,Z284⟩,⟨(R u20 Z1219 20),(R (R Z5017 u100 100) u120 120),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2116 109),(R (R Z5621 u102 102) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,Z6609,Z2853,Z2853⟩⟩,⟨⟨Z510,(R (R Z4551 u63 63) u127 127),(R Z7807 u64 64),Z510⟩,⟨(R u20 Z1415 20),(R (R Z5147 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2244,(R (R (R Z5757 u100 100) u102 102) u120 120),Z2244,Z2244⟩,⟨Z3183,(R Z7169 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z714,(R Z4766 u8 8),Z714,Z714⟩,⟨(R u93 Z1531 93),(R Z5264 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6089,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3570,Z7384,Z3570,Z3570⟩⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),(R Z4896 u8 8),(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,⟨Z1820,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R Z6466 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3763,(R Z7639 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7645 u88 88),(R u1 Z18 1)⟩,⟨(R u20 (R u4 Z1008 4) 20),Z4904,(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨Z1826,Z5489,Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R Z6476 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4155 u102 102),(R Z7732 u64 64),(R Z296 u102 102)⟩,⟨(R u29 Z1261 29),(R (R Z5025 u102 102) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2138,(R (R Z5637 u63 63) u127 127),Z2138,Z2138⟩,⟨(R Z2864 u64 64),Z6632,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z522,(R Z4572 u100 100),(R Z7814 u64 64),Z522⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2249,(R Z5769 u100 100),Z2249,Z2249⟩,⟨Z3205,(R Z7187 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z722,(R Z4773 u8 8),Z722,Z722⟩,⟨(R u93 Z1536 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,Z6132,Z2382,Z2382⟩,⟨Z3579,Z7395,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R (R Z7666 u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z1114,(R Z4929 u103 103),Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R (R Z5531 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z6532 u64 64),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4224 u103 103),Z7749,(R Z349 u103 103)⟩,⟨Z1335,(R Z5052 u120 120),Z1335,Z1335⟩,⟨Z2174,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2174,Z2174⟩,⟨Z2965,Z6674,Z2965,Z2965⟩⟩,⟨⟨Z555,(R Z4643 u103 103),Z7834,Z555⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5182 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2275,(R (R Z5798 u102 102) u120 120),Z2275,Z2275⟩,⟨Z3333,Z7267,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z789 16),(R Z4811 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1623 16),Z5301,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2467,Z6238,Z2467,Z2467⟩,⟨Z3641,(R Z7508 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3999 u8 8),(R (R Z7684 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1148,(R Z4971 u103 103),Z1148,Z1148⟩,⟨Z1996,(R (R Z5562 u103 103) u120 120),Z1996,Z1996⟩,⟨Z2757,Z6554,Z2757,Z2757⟩⟩,⟨⟨Z455,Z4343,Z7772,Z455⟩,⟨Z1358,(R Z5093 u102 102),Z1358,Z1358⟩,⟨Z2198,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),Z7016,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z574 4),(R Z4715 u120 120),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u93 Z1487 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,(R Z7333 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z926,(R (R Z4849 u8 8) u100 100),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6386,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,(R Z7560 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4052,Z7710,(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),(R (R Z5001 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5600 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6592,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z499,(R Z4479 u102 102),(R Z7793 u64 64),Z499⟩,⟨Z1396,(R Z5130 u103 103),Z1396,Z1396⟩,⟨Z2231,(R Z5739 u120 120),Z2231,Z2231⟩,⟨(R (R u60 Z3077 60) u64 64),Z7124,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4747 u8 8) u120 120),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1504 29),Z5245,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3534,Z7362,Z3534,Z3534⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4874 u8 8) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1772,(R Z5466 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,Z7615,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R (R Z7651 u64 64) u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z4911 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u4 Z1831 4),Z5494,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2615 113),(R Z6482 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R Z4175 u120 120),Z7736,Z300⟩,⟨(R u93 Z1292 93),(R (R Z5032 u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,(R (R Z5646 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z6648,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,(R (R Z4592 u102 102) u103 103),Z7820,Z539⟩,⟨(R u60 Z1426 60),(R (R Z5161 u102 102) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2253,(R (R Z5775 u100 100) u120 120),Z2253,Z2253⟩,⟨Z3306,(R Z7234 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z767,(R Z4777 u8 8),Z767,Z767⟩,⟨(R u29 Z1556 29),(R Z5283 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z6156,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3613,Z7490,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R Z7670 u88 88),(R u65 Z69 65)⟩,⟨Z1120,(R Z4933 u120 120),Z1120,Z1120⟩,⟨Z1936,Z5535,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6538,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4247,Z7754,Z383⟩,⟨Z1343,Z5059,Z1343,Z1343⟩,⟨Z2178,Z5693,Z2178,Z2178⟩,⟨(R Z2993 u124 124),Z6704,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z559,Z4655,(R Z7839 u64 64),Z559⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5189 u63 63) u120 120) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5807 u102 102) u120 120),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4816 u8 8) u100 100),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5308 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2475,Z6270,Z2475,Z2475⟩,⟨Z3649,Z7517,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4011 u8 8) u100 100),Z7689,(R u65 Z129 65)⟩,⟨Z1158,Z4980,Z1158,Z1158⟩,⟨Z2003,Z5572,Z2003,Z2003⟩,⟨(R Z2782 u120 120),(R Z6566 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z472,Z4363,Z7777,Z472⟩,⟨Z1382,Z5104,Z1382,Z1382⟩,⟨Z2211,(R (R Z5721 u102 102) u120 120),Z2211,Z2211⟩,⟨(R u60 Z3054 60),(R Z7030 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4733 u8 8),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u93 Z1491 93),Z5228,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z5843 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z7341 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z932 u84 84),(R Z4854 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1729,(R Z5450 u120 120),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6395,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3688,(R Z7572 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z266,Z4080,Z7714,Z266⟩,⟨Z1205,Z5005,Z1205,Z1205⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z5607 u63 63) u127 127),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2841,(R Z6598 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z503,(R (R Z4512 u63 63) u127 127),Z7798,Z503⟩,⟨Z1408,(R Z5138 u100 100),Z1408,Z1408⟩,⟨Z2237,(R (R Z5746 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7139,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4754 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6046,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3542,Z7373,Z3542,Z3542⟩⟩,⟨⟨(R u20 (R u4 Z995 4) 20),(R (R Z4881 u8 8) u103 103),(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨Z1811,(R Z5471 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R Z6450 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3739,Z7625,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7656 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u4 Z1836 4),Z5501,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2628,Z6494,Z2628,Z2628⟩⟩,⟨⟨Z328,Z4195,Z7741,Z328⟩,⟨Z1309,(R Z5038 u120 120),Z1309,Z1309⟩,⟨Z2161,(R Z5653 u100 100),Z2161,Z2161⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,(R (R Z4607 u102 102) u120 120),Z7824,Z544⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5168 u103 103) u120 120),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2257,(R Z5781 u100 100),Z2257,Z2257⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7247 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5290 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6200,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3617,Z7498,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7674 u88 88),Z88⟩,⟨Z1140,(R Z4957 u102 102),Z1140,Z1140⟩,⟨Z1946,(R (R Z5541 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2734,Z6543,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4316,(R Z7758 u64 64),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1347,(R Z5065 u103 103),Z1347,Z1347⟩,⟨Z2183,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2183,Z2183⟩,⟨(R Z2998 u124 124),(R Z6976 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z563,(R (R Z4671 u63 63) u127 127),(R Z7845 u64 64),Z563⟩,⟨(R u29 Z1473 29),Z5211,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3363,Z7281,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4828 u8 8) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5422 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6352,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3654,Z7540,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),(R Z4023 u8 8),Z7697,(R (R u4 Z163 4) u8 8)⟩,⟨Z1172,Z4984,Z1172,Z1172⟩,⟨Z2033,(R (R Z5580 u63 63) u127 127),Z2033,Z2033⟩,⟨(R (R Z2786 u102 102) u120 120),Z6574,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z488,Z4427,Z7782,Z488⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨Z2219,(R Z5726 u103 103),Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z7100,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u4 Z585 4),(R Z4738 u8 8),(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u93 Z1495 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3498,(R Z7352 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z962,(R (R (R Z4859 u8 8) u100 100) u102 102),Z962,Z962⟩,⟨Z1758,(R Z5456 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,Z7582,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z275,(R Z4092 u103 103),Z7718,Z275⟩,⟨(R u20 Z1212 20),(R (R Z5011 u63 63) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2089 45),(R Z5615 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2847,Z6603,Z2847,Z2847⟩⟩,⟨⟨Z507,Z4527,Z7804,Z507⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨Z2241,(R (R (R Z5753 u100 100) u102 102) u103 103),Z2241,Z2241⟩,⟨(R Z3180 u64 64),Z7156,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4760 u8 8) u103 103),Z671,Z671⟩,⟨(R u93 Z1528 93),Z5261,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6078,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3564,Z7379,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1815 u100 100),(R Z5476 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2575,(R Z6458 u88 88),Z2575,Z2575⟩,⟨Z3760,(R Z7631 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7662 u88 88),(R u65 Z34 65)⟩,⟨Z1101,Z4924,Z1101,Z1101⟩,⟨Z1871,(R (R Z5508 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6508,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z334,Z4212,Z7745,Z334⟩,⟨Z1329,Z5045,Z1329,Z1329⟩,⟨Z2166,(R Z5667 u100 100),Z2166,Z2166⟩,⟨(R u60 Z2947 60),(R Z6670 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z548,(R (R (R Z4620 u63 63) u102 102) u127 127),Z7830,Z548⟩,⟨Z1442,Z5176,Z1442,Z1442⟩,⟨(R u60 Z2261 60),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3319,Z7251,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4804 u8 8) u102 102),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1591 93),Z5296,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2442 16),Z6212,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3632,(R Z7504 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3946,(R Z7678 u88 88),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R Z4962 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,(R Z5553 u102 102),Z1950,Z1950⟩,⟨Z2749,Z6547,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),(R Z4333 u102 102),(R Z7767 u64 64),(R u65 Z441 65)⟩,⟨Z1354,(R Z5069 u120 120),Z1354,Z1354⟩,⟨Z2187,(R Z5711 u100 100),Z2187,Z2187⟩,⟨(R u60 Z3009 60),Z6986,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4693 u120 120),(R Z7851 u64 64),(R u4 Z567 4)⟩,⟨(R u29 Z1483 29),Z5216,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3385,(R Z7291 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4839 u8 8) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),Z6362,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3674,Z7554,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4043 u8 8),(R Z7704 u64 64),(R u65 Z226 65)⟩,⟨Z1194,Z4991,Z1194,Z1194⟩,⟨Z2041,Z5587,Z2041,Z2041⟩,⟨Z2806,Z6582,Z2806,Z2806⟩⟩,⟨⟨Z495,Z4463,(R Z7786 u64 64),Z495⟩,⟨Z1392,(R Z5123 u120 120),Z1392,Z1392⟩,⟨Z2224,Z5732,Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R Z7111 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,(R (R Z4742 u8 8) u102 102),Z607,Z607⟩,⟨Z1500,Z5240,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z5858 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,Z7357,Z3528,Z3528⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4864 u8 8) u100 100) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u100 100),(R Z5460 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),Z6424,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,Z7603,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z285,Z4124,(R Z7722 u64 64),Z285⟩,⟨(R Z1225 u8 8),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2121 109),(R Z5623 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,Z6612,Z2856,Z2856⟩⟩,⟨⟨Z511,(R (R Z4552 u63 63) u127 127),Z7808,Z511⟩,⟨Z1416,(R Z5150 u100 100),Z1416,Z1416⟩,⟨(R u60 Z2245 60),(R (R Z5759 u100 100) u102 102),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4767 u8 8) u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z5266,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6118,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3572,Z7386,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,(R Z5483 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6468 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3764,(R Z7640 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7646 u88 88),(R u65 Z19 65)⟩,⟨(R u20 (R u4 Z1009 4) 20),Z4906,(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,⟨(R u4 Z1827 4),(R Z5490 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u113 Z2612 113),(R Z6478 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4159 u103 103),Z7733,(R Z297 u102 102)⟩,⟨(R u93 Z1281 93),(R Z5027 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,Z5638,Z2144,Z2144⟩,⟨(R Z2865 u64 64),Z6636,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z530,(R Z4583 u100 100),(R Z7816 u64 64),Z530⟩,⟨(R u60 Z1423 60),(R (R Z5157 u102 102) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2250 60),(R (R Z5770 u100 100) u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3207,Z7223,Z3207,Z3207⟩⟩,⟨⟨Z724,(R (R Z4774 u8 8) u100 100),Z724,Z724⟩,⟨Z1553,(R Z5278 u102 102),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6146,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R Z7396 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7667 u88 88),(R u65 Z66 65)⟩,⟨Z1116,Z4930,Z1116,Z1116⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5532 u100 100),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z6534,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4227,Z7750,(R Z350 u103 103)⟩,⟨Z1336,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1336,Z1336⟩,⟨Z2175,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2175,Z2175⟩,⟨Z2979,Z6676,Z2979,Z2979⟩⟩,⟨⟨Z556,(R Z4644 u103 103),Z7835,Z556⟩,⟨(R Z1462 u124 124),(R Z5183 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2281,(R Z5800 u102 102),Z2281,Z2281⟩,⟨Z3335,Z7269,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1628 u64 64),(R (R Z5302 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2469,Z6244,Z2469,Z2469⟩,⟨Z3642,(R Z7509 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4007 u8 8),(R (R Z7686 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1149,(R Z4975 u120 120),Z1149,Z1149⟩,⟨Z1998,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1998,Z1998⟩,⟨Z2769,Z6556,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4351,Z7774,Z459⟩,⟨Z1359,Z5097,Z1359,Z1359⟩,⟨Z2199,(R (R Z5717 u102 102) u103 103),Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),Z7022,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u93 Z1488 93),Z5224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R Z7337 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z929,(R (R Z4850 u8 8) u102 102),Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5442 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6388,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,(R Z7565 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z244,Z4055,(R Z7711 u64 64),Z244⟩,⟨(R Z1199 u88 88),(R Z5002 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z5601,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6594,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z500,Z4487,Z7794,Z500⟩,⟨Z1402,(R Z5134 u120 120),Z1402,Z1402⟩,⟨Z2232,Z5741,Z2232,Z2232⟩,⟨(R (R u60 Z3078 60) u64 64),Z7125,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4749 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3536,Z7364,Z3536,Z3536⟩⟩,⟨⟨(R u20 (R u4 Z992 4) 20),(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨Z1787,(R Z5467 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2552 113),Z6434,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,Z7619,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7652 u88 88),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4912 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R Z5495 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z6486 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z4183,Z7738,Z320⟩,⟨(R u93 Z1293 93),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,(R Z5648 u120 120),Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R Z4595 u102 102),Z7821,Z541⟩,⟨(R u20 Z1427 20),(R Z5163 u102 102),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 Z2254 60),(R Z5777 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7235 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4779 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6170,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,Z7494,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7671 u88 88),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z4936 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4251 u63 63) u127 127),Z7755,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1344,Z5062,Z1344,Z1344⟩,⟨Z2179,(R (R Z5697 u63 63) u127 127),Z2179,Z2179⟩,⟨(R Z2994 u124 124),(R Z6708 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z560,(R Z4659 u120 120),Z7840,Z560⟩,⟨(R u29 Z1469 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5809 u102 102),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4821 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1654 u88 88),(R (R (R Z5309 u63 63) u120 120) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,Z6284,Z2478,Z2478⟩,⟨Z3651,Z7518,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u8 8) u100 100),Z7690,(R u65 Z130 65)⟩,⟨Z1167,(R Z4981 u100 100),Z1167,Z1167⟩,⟨Z2030,Z5575,Z2030,Z2030⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6567 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4367 u63 63) u127 127),Z7778,Z475⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨Z2212,(R Z5723 u102 102),Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z7035 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u4 Z580 4),(R Z4734 u8 8),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u93 Z1492 93),Z5230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z5845,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,Z7344,Z3464,Z3464⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4855 u8 8) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1730,(R (R Z5453 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R Z6400 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3689,(R Z7574 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z267,(R Z4083 u100 100),Z7715,Z267⟩,⟨(R u20 Z1206 20),Z5006,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5610 u100 100),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2843,(R Z6599 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z504,(R Z4516 u100 100),Z7799,Z504⟩,⟨Z1409,(R Z5139 u102 102),Z1409,Z1409⟩,⟨Z2238,(R Z5748 u120 120),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7152,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4757 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5258 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6050,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3543,Z7375,Z3543,Z3543⟩⟩,⟨⟨(R u20 Z996 20),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5472 u63 63) u100 100) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2556 113),(R Z6452 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,Z7628,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R (R Z7659 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),(R Z4917 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u4 Z1837 4),(R (R Z5502 u63 63) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u60 Z2645 60),Z6496,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z329,Z4196,Z7742,Z329⟩,⟨Z1315,Z5040,Z1315,Z1315⟩,⟨Z2162,(R Z5655 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,(R (R Z4608 u102 102) u120 120),(R Z7826 u64 64),Z545⟩,⟨(R u60 Z1432 60),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2258 60),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7248,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z776,(R Z4799 u8 8),Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6204,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3618,Z7499,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R Z7675 u88 88),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R Z4958 u103 103),Z1141,Z1141⟩,⟨Z1947,(R Z5544 u100 100),Z1947,Z1947⟩,⟨Z2743,Z6544,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z408 1),Z4319,(R Z7762 u64 64),(R u1 Z408 1)⟩,⟨Z1348,Z5066,Z1348,Z1348⟩,⟨Z2184,(R (R Z5707 u63 63) u127 127),Z2184,Z2184⟩,⟨Z2999,(R Z6978 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z564,(R (R Z4672 u63 63) u127 127),(R Z7847 u64 64),Z564⟩,⟨(R u29 Z1474 29),(R Z5213 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R (R Z5819 u103 103) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4831 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5426,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),(R Z6354 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3656,Z7546,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4029 u8 8),Z7698,(R u1 Z195 1)⟩,⟨Z1186,(R Z4987 u120 120),Z1186,Z1186⟩,⟨Z2035,(R Z5582 u120 120),Z2035,Z2035⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨Z489,(R Z4435 u102 102),Z7783,Z489⟩,⟨Z1389,(R Z5117 u100 100),Z1389,Z1389⟩,⟨Z2220,(R (R Z5728 u103 103) u120 120),Z2220,Z2220⟩,⟨(R u60 Z3062 60),Z7101,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z594,(R Z4739 u8 8),Z594,Z594⟩,⟨(R u93 Z1496 93),Z5236,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3500,Z7353,Z3500,Z3500⟩⟩,⟨⟨Z979,(R (R Z4861 u8 8) u100 100),Z979,Z979⟩,⟨(R (R Z1759 u100 100) u102 102),Z5457,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3712,(R Z7587 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z276,Z4115,Z7719,Z276⟩,⟨(R u20 Z1214 20),(R Z5014 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2110 109),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2850,Z6606,Z2850,Z2850⟩⟩,⟨⟨Z508,Z4535,Z7805,Z508⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨Z2242,(R (R Z5754 u100 100) u102 102),Z2242,Z2242⟩,⟨(R Z3181 u64 64),Z7159,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4761 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6082,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3566,Z7381,Z3566,Z3566⟩⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨(R Z1817 u103 103),(R (R Z5477 u102 102) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6460 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3761,(R Z7637 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,(R Z7663 u88 88),Z35⟩,⟨Z1107,Z4926,Z1107,Z1107⟩,⟨(R u45 Z1873 45),Z5516,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6510,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z340,(R Z4215 u100 100),Z7746,Z340⟩,⟨Z1330,(R (R Z5046 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2170,(R (R Z5668 u100 100) u120 120),Z2170,Z2170⟩,⟨(R u60 Z2958 60),(R Z6671 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,(R Z4623 u103 103),(R Z7831 u64 64),Z550⟩,⟨Z1445,(R (R Z5177 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R (R Z5791 u102 102) u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3320,Z7257,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z783 16),(R Z4806 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1593 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2453 16),Z6222,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3633,(R Z7505 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3979 u8 8),(R Z7680 u88 88),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z4964,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,(R (R Z5555 u102 102) u120 120),Z1983,Z1983⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u102 102),Z7769,(R u65 Z446 65)⟩,⟨Z1355,Z5071,Z1355,Z1355⟩,⟨Z2188,(R Z5712 u100 100),Z2188,Z2188⟩,⟨Z3041,Z6987,Z3041,Z3041⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z4703,(R Z7852 u64 64),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u93 Z1484 93),Z5217,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R (R Z5828 u103 103) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3422,Z7307,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z4841 u8 8) u103 103),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3675,(R Z7556 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4045 u8 8) u63 63) u127 127),Z7706,(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R Z4994 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2042,(R (R Z5597 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2810,Z6584,Z2810,Z2810⟩⟩,⟨⟨Z496,Z4464,Z7787,Z496⟩,⟨Z1393,Z5125,Z1393,Z1393⟩,⟨Z2225,(R Z5734 u120 120),Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R Z7114 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4743 u8 8) u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1501 29),Z5241,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3530,Z7359,Z3530,Z3530⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1763 u102 102),(R (R Z5463 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2530 49),Z6426,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,Z7606,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z287,Z4147,Z7728,Z287⟩,⟨Z1254,(R (R Z5021 u102 102) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z6616,Z2859,Z2859⟩⟩,⟨⟨Z512,(R (R Z4555 u100 100) u102 102),(R Z7811 u64 64),Z512⟩,⟨(R u60 Z1417 60),(R Z5152 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2246,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z2246,Z2246⟩,⟨Z3197,Z7177,Z3197,Z3197⟩⟩,⟨⟨(R Z719 u80 80),(R Z4769 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z6122 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3574,(R Z7387 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),(R (R Z4899 u8 8) u120 120),(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨(R u4 Z1822 4),(R (R Z5484 u103 103) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2602 113),(R Z6470 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3765,(R (R Z7642 u64 64) u88 88),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32012 ok32012)
