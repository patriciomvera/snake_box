import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s24359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694358199435294) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 810734799982854174) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736542807803314182) (lf 11141341222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943791) (lf 17181638744) (lf 16040943791) (lf 16040943791))) (node (node (lf 1188989884648439812) (lf 105558753960000) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587207) (lf 1130534360702631992) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050138345532) (lf 1071964470836330564) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671480967) (lf 783720902826508332) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 1008906378532257846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2089183) (lf 9002758780282980319240) (lf 2089183) (lf 2089183)) (lf 3309861)) (node (node (lf 101165137297544) (lf 9371702679952213475356) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575925) (lf 1130493675550572552) (lf 4362575925) (lf 4362575925)) (node (lf 7986815079) (lf 135249997512726) (lf 7986815079) (lf 7986815079)) (lf 3309929))) (node (node (node (lf 1138823) (lf 1144021518340046878) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 10603888670) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 16846274670) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363565) (lf 7969822192339821985828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490069641) (lf 131948912214083) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 11543412780) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568621101206) (lf 138003205521478) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141304291655872) (lf 1044953867785797712) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 14161191059) (lf 11678122030) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589652184) (lf 1098953083654291464) (lf 140752589652184) (lf 140752589652184)) (lf 3522875)) (node (node (lf 10478164998020038606860) (lf 7084360458003596869660) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 698139315498287116) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 11006509092) (lf 1908841) (lf 1908841)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 94563637493795) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 8264925063722461151272) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246156182241290) (lf 1130522264732368932) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13724904574675183108148) (lf 9003074047650059616292) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321394720907) (lf 1015875) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834153) (lf 109962840309806) (lf 7583834153) (lf 7583834153)) (node (lf 1810643) (lf 1044953871208480856) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 9003083094431732973676) (lf 3547567) (lf 3547567))) (node (node (lf 810733704834072708) (lf 1144019868133081152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542185) (lf 9371954905720602493000) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990887) (lf 134149814779916) (lf 1990887) (lf 1990887)) (lf 3260743)) (node (node (lf 303139) (lf 1008892084881096732) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1130534357749841932) (lf 12819292319) (lf 12819292319)) (node (lf 1049465172316979368) (lf 12348686392) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 89620802043934))) (node (node (node (lf 2617319431) (lf 864790088797028387) (lf 2617319431) (lf 2617319431)) (node (lf 3020251147) (lf 963862685006069800) (lf 3020251147) (lf 3020251147)) (node (lf 184725470322760) (lf 1130522264866586662) (lf 184725470322760) (lf 184725470322760)) (node (lf 140204310323383) (lf 9002893914660080746552) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6346382602072256233604) (lf 783713206245113886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843421) (lf 675614716265152520) (lf 1843421) (lf 1843421)) (lf 3162391)) (node (node (lf 14429905047) (lf 17046831230) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 1008923972597448790) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 9932767252) (lf 7315693605) (lf 7315693605)) (lf 3440987)) (node (node (lf 99517413531813) (lf 92369580261406) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 137998641971220) (lf 614467) (lf 614467)) (node (lf 132507057823917) (lf 15570108486) (lf 132507057823917) (lf 132507057823917)) (lf 1597584)))) (node (node (node (node (lf 90119) (lf 864780749256523806) (lf 90119) (lf 90119)) (node (lf 6715398561535624495238) (lf 100066161770526) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 13154607172) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718383) (lf 134156257230956) (lf 17114718383) (lf 17114718383))) (node (node (lf 1188989886728839172) (lf 12885450816) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1062952877763674252) (lf 7896017206044386557996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003799) (lf 138001863196740) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457101795695841518534718) (lf 8560262135479863541828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 79724190736521) (lf 900814493138354220) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 8855401025763917086774) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332690018385) (lf 7969822176946659196936) (lf 53332690018385) (lf 53332690018385)) (lf 3309863)) (node (node (lf 118759605059720) (lf 7379472334386467536924) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094074925) (lf 1130511267736879112) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 8560027923010472411158) (lf 7449927751) (lf 7449927751)) (lf 3309933))) (node (node (node (lf 1335435) (lf 810740295393411107) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 123155906297886) (lf 3825541157) (lf 3825541157)) (node (lf 57730333810761) (lf 16509788278) (lf 57730333810761) (lf 57730333810761)) (node (lf 140753663541484) (lf 7969876235535350530084) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1138699) (lf 139646433132611) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 1008900882853265452) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106603593) (lf 130852286480454) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 1108004263508508752) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 900818891184865332) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 1071931485487497224) (lf 876647) (lf 876647)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 9371756723147742019612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 747682759690207244) (lf 8523358271) (lf 8523358271)) (node (lf 108807456308923179341512744) (lf 134151425392676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 1144021519279570988) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7379508369780556333096) (lf 101716168319113) (lf 101716168319113)) (node (lf 15839494340) (lf 1071946881670430756) (lf 15839494340) (lf 15839494340)) (node (lf 16443539636) (lf 8560118003799113007142) (lf 16443539636) (lf 16443539636))) (node (node (lf 10537246859) (lf 17047249022) (lf 10537246859) (lf 10537246859)) (node (lf 3557187603) (lf 117659421818926) (lf 3557187603) (lf 3557187603)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (lf 3260681)) (node (node (lf 30238650327047) (lf 1080973871396290632) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639157) (lf 1080981565829988436) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 118756785979406) (lf 1925315) (lf 1925315)) (lf 3178833)) (node (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 140747891376140) (lf 17114325151) (lf 17114325151)) (node (lf 7449960523) (lf 17181376568) (lf 7449960523) (lf 7449960523)) (lf 107213927612460))) (node (node (node (lf 4764852231) (lf 13087703092) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 117659019165736) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 1130534359494672422) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365750) (lf 1044936275599687736) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1215997189164187654) (lf 10604380190) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593337380) (lf 109963242962996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338135) (lf 101164197019656) (lf 6510338135) (lf 6510338135)) (lf 3375389)) (node (node (lf 118208171532423) (lf 6641539521041959993372) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 139652339056726) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733)) (lf 3375457)) (node (node (lf 99517413499013) (lf 7379472335485979164702) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 10403102742) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 16509747270) (lf 1957999) (lf 1957999)) (lf 139651064135806)))) (node (node (node (node (lf 286739) (lf 1008895937332641822) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 864777998195752990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 2056262) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856913489) (lf 135256305746036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11342520455) (lf 1144021520621748288) (lf 11342520455) (lf 11342520455)) (node (lf 3154468903) (lf 864785692092792876) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099197104318) (lf 118753162035270) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 9731948684) (lf 1144008873016803372) (lf 9731948684) (lf 9731948684)) (node (lf 65424767508519) (lf 12214829110) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585320401457348688) (lf 7969876220142187741192) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277107)) (node (node (lf 221203) (lf 94568469331996) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 137997836746760) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 1044917583901933590) (lf 6912794663) (lf 6912794663)) (lf 3309935))) (node (node (node (lf 872488965) (lf 1080956280485314600) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 10604216350) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 747687708499165220) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577896691) (lf 1062939679261245476) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 139649520484396) (lf 4362461229) (lf 4362461229)) (node (lf 15101272279) (lf 138003205521488) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 1108013059601662032) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509573) (lf 1144013271063314484) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 1144019866925105216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 548899) (lf 9003056017858387312648) (lf 548899) (lf 548899)) (lf 3178821)) (node (node (lf 10551960982613777399830) (lf 864776895999770652) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 85221546967052) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404873) (lf 11140726822) (lf 132506789404873) (lf 132506789404873)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 878307492130979886) (lf 13221601413) (lf 13221601413)) (node (lf 828755251310133384) (lf 7896026211044618059816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040845455) (lf 1130504672680280102) (lf 16040845455) (lf 16040845455)) (node (lf 69826975162455) (lf 1044926379995037734) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9731940485) (lf 711654512695427100) (lf 9731940485) (lf 9731940485)) (node (lf 12148170899) (lf 9371954891426951331886) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967398977690) (lf 1130534364192292972) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3195149)) (node (node (lf 10671546515) (lf 9664692308) (lf 10671546515) (lf 10671546515)) (node (lf 106115288703145) (lf 1144037459110920276) (lf 106115288703145) (lf 106115288703145)) (node (lf 8929278100447367282850) (lf 17181032462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)) (node (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 137998239318030) (lf 106115624304824) (lf 106115624304824)) (node (lf 68727060930605) (lf 127556503011396) (lf 68727060930605) (lf 68727060930605)) (lf 105564056191040))) (node (node (node (lf 9597689991) (lf 1008906383028650038) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 131952670539816) (lf 7315234859) (lf 7315234859)) (node (lf 48933972254741) (lf 1130511270958104632) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372058511608756486326) (lf 1153055657374416952) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 87420906365063) (lf 783718703803252776) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 117659824472116) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376054815) (lf 127552476479496) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 14563860629) (lf 7895918118056491204636) (lf 14563860629) (lf 14563860629)) (node (lf 1466539) (lf 16107143280) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 1098959680724140052) (lf 16443613413) (lf 16443613413)) (lf 3539297)) (node (node (lf 8412526037914533249156) (lf 783713202218582046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1130494776001740822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503584177088541573166) (lf 15838576720) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 878297595318222876)))) (node (node (node (node (lf 1138821) (lf 13087522846) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 109961766567966) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 16846094424) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194665) (lf 7969741127546529169444) (lf 7584194665) (lf 7584194665))) (node (node (lf 110510650499205) (lf 13423370312) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218744414351) (lf 109962706092076) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568621101266) (lf 1130538759554515012) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141304358772929) (lf 17180524614) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3422724115) (lf 900815592649981998) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 1080969471202066496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 141302345474265) (lf 74772159971336) (lf 141302345474265) (lf 141302345474265)) (lf 3277113)) (node (node (lf 1269899) (lf 95667980976156) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1130533257969762312) (lf 12953559197) (lf 12953559197)) (node (lf 16577847527) (lf 91270471270436) (lf 16577847527) (lf 16577847527)) (lf 3211639))) (node (node (node (lf 1409392645) (lf 1144006675268616232) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 774711500521963560) (lf 7046766601) (lf 7046766601)) (node (lf 127557845983428) (lf 882795697320525860) (lf 127557845983428) (lf 127557845983428)) (node (lf 9224480056519836713138) (lf 9076770951952484466724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957888523) (lf 16107044931) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583834159) (lf 864786791604420654) (lf 7583834159) (lf 7583834159)) (node (lf 778333) (lf 138004682096720) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 1153056759033544792) (lf 3350935) (lf 3350935))) (node (node (lf 12147925139) (lf 100065222819894) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 8855401035659521736776) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 9076897037348888281096) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 999886538786652302) (lf 8265042150715703230492) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 1044920335097200652) (lf 12953575599) (lf 12953575599)) (node (lf 132506789159081) (lf 134151559610406) (lf 132506789159081) (lf 132506789159081)) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 13087653934) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962468488) (lf 900812290088566824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15973728398) (lf 137999849930790) (lf 15973728398) (lf 15973728398)) (node (lf 140204310421719) (lf 9003074048749571244070) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95118293049477) (lf 963856091828633628) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308920467) (lf 100067638165556) (lf 16308920467) (lf 16308920467)) (node (lf 6510321693) (lf 140754334695542) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 12282224791) (lf 15033565280) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495992488) (lf 1015892) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7047258181) (lf 9076536752677232869390) (lf 7047258181) (lf 7047258181)) (lf 3178841)) (node (node (lf 88253503491431971867082756) (lf 6346436652957855711262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 1130493676355878932) (lf 140750441922744) (lf 140750441922744)) (node (lf 16175177963) (lf 135253084520516) (lf 16175177963) (lf 16175177963)) (lf 131954482741360))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 1144006672785571880) (lf 7315234829) (lf 7315234829)) (node (lf 102762089264516544363790356) (lf 1130522266074546232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056435) (lf 1098986069003124804) (lf 2056435) (lf 2056435))) (node (node (lf 10671497359) (lf 1080956279210246184) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101321375) (lf 9002749773083725561864) (lf 15101321375) (lf 15101321375)) (lf 3522847)) (node (node (lf 12416360585) (lf 6346436651858344083484) (lf 12416360585) (lf 12416360585)) (node (lf 2056363) (lf 1130485978969063432) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 10066903062) (lf 16443547813) (lf 16443547813)) (lf 3309923)) (node (node (lf 88859811084653856798556166) (lf 9371729702649489375262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543813) (lf 1130534358420930582) (lf 15369543813) (lf 15369543813)) (node (lf 17114734831) (lf 2097232) (lf 17114734831) (lf 17114734831)) (lf 13087506460))))) (node (node (node (node (node (lf 90117) (lf 878297595452440606) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 7896017198347805163550) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 16845684774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 134155988795496) (lf 17114718439) (lf 17114718439))) (node (node (lf 9740205152082650513412) (lf 963875879145463872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 9371729710346070769708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254343) (lf 1130537659237564472) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 1098986069003206724) (lf 2089087) (lf 2089087))) (node (node (lf 11745222791) (lf 810742500590780460) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 1080963973643927606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826975) (lf 1153012773199069192) (lf 1826975) (lf 1826975)) (lf 3326245)) (node (node (lf 118757323341960) (lf 6420241642551826022428) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 6125057705276382412822) (lf 7047274567) (lf 7047274567)) (lf 3342697))) (node (node (node (lf 1335431) (lf 774711505823563816) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 8265105202209998159902) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 16846323828) (lf 57730333745221) (lf 57730333745221)) (node (lf 141303419363561) (lf 8560118002699601379364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 110512261177481) (lf 1335380) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 1144008871808499756) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 127553751547974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1157564758318907584) (lf 1062968266563715152) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 14161207443) (lf 95667176308782) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9371909865326282195008) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 1107960283043250184) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 810733700471226396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 1130484879725854732) (lf 4362592311) (lf 4362592311)) (node (lf 62129453998121) (lf 118758262374436) (lf 62129453998121) (lf 62129453998121)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 11543085091) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 95668786282536) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832672909) (lf 1044925283906158628) (lf 14832672909) (lf 14832672909)) (node (lf 16443654372) (lf 9076897052742051069988) (lf 16443654372) (lf 16443654372))) (node (node (lf 95117487743115) (lf 1597564) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155862459154472) (lf 1080959575597416494) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 2056413) (lf 1130531064315183192) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 9076897093423981297774) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 109960827142216) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291048) (lf 131954818023496) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1892547) (lf 135249326424076) (lf 1892547) (lf 1892547)) (lf 3293511)) (node (node (lf 319523) (lf 10469670940) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 1130537656284774412) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110232232) (lf 127555697705016) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 92369916657704))) (node (node (node (lf 4764803079) (lf 1080962877555081268) (lf 4764803079) (lf 4764803079)) (node (lf 7181017131) (lf 1080956277062533160) (lf 7181017131) (lf 7181017131)) (node (lf 1728595) (lf 1044926383417786406) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 101160439038008) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1171471) (lf 864777999537930270) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 864790092823658548) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304989) (lf 8559964864919107715080) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 118208171532435) (lf 139647641436284) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 9371954913417183887446) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 118757188632596) (lf 7852564549) (lf 7852564549)) (lf 3490139)) (node (node (lf 95119098552453) (lf 756691607138664478) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 1130533258775068692) (lf 680003) (lf 680003)) (node (lf 16175177901) (lf 15838576710) (lf 16175177901) (lf 16175177901)) (lf 10939924604)))) (node (node (node (node (lf 548871) (lf 864777994370547742) (lf 548871) (lf 548871)) (node (lf 8486322024707362447522) (lf 819742001921966110) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 16845930564) (lf 48933166964805) (lf 48933166964805)) (node (lf 9372026984762366017710) (lf 135255768875116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731907719) (lf 13087801408) (lf 9731907719) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 107762542051396) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 8707836088069808390212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 79724123619464) (lf 94567664353324) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508531) (lf 9371909859828724056118) (lf 65424767508531) (lf 65424767508531)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247)) (node (node (lf 118759605043336) (lf 774704903452196892) (lf 118759605043336) (lf 118759605043336)) (node (lf 4094074909) (lf 85221278531592) (lf 4094074909) (lf 4094074909)) (node (lf 7449927719) (lf 747680006213517334) (lf 7449927719) (lf 7449927719)) (lf 3162479))) (node (node (node (lf 1597579) (lf 810740302842593320) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 9371954882630858309662) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 16846340214) (lf 48933703852041) (lf 48933703852041)) (node (lf 140753663541480) (lf 9002893903664964468772) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 9371954890327439704108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348809) (lf 138004682096710) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 140751984590928) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 1080962876280012852) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505322663) (lf 1080969472007602240) (lf 135802505322663) (lf 135802505322663)) (node (lf 843843) (lf 1098953083654373384) (lf 843843) (lf 843843)) (lf 3506497)) (node (node (lf 990895282651873428) (lf 100066027552796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 1130494775330652172) (lf 4228309039) (lf 4228309039)) (node (lf 13282128667113555558440) (lf 135250937036836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 810743601377476654) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (node (lf 14765555852) (lf 1130534359360454692) (lf 14765555852) (lf 14765555852)) (node (lf 2023543) (lf 7969876236634862157862) (lf 2023543) (lf 2023543))) (node (node (lf 11610988683) (lf 139648916504700) (lf 11610988683) (lf 11610988683)) (node (lf 7717953587) (lf 8855446057362144362542) (lf 7717953587) (lf 7717953587)) (node (lf 1826971) (lf 1130534363923857512) (lf 1826971) (lf 1826971)) (lf 3293449)) (node (node (lf 47830836371463) (lf 13422952520) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719529) (lf 14362001492) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925283) (lf 129751902421006) (lf 1925283) (lf 1925283)) (lf 3211601)) (node (node (lf 1368227) (lf 963856090486456348) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 13153910852) (lf 16040960235) (lf 16040960235)) (lf 95668451541038))) (node (node (node (lf 2617434119) (lf 98966986260532) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 8855446054063609479208) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 1130537658029604902) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280234678) (lf 1098979471933440056) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 87420906365067) (lf 86871083286558) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 1080962874132299828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523620447) (lf 107761266884616) (lf 8523620447) (lf 8523620447)) (lf 3391773)) (node (node (lf 118209782210711) (lf 7084261378811794538524) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 131956428636256) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 7969732111551181389844) (lf 16443580645) (lf 16443580645)) (lf 3408225)) (node (node (lf 6641602578041397330052) (lf 774706002963824670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 16845553686) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574767) (lf 2097222) (lf 69826572574767) (lf 69826572574767)) (lf 734173611149213724)))) (node (node (node (node (lf 548883) (lf 1080953531370700830) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 9371810767442782191646) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 1269840) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211049) (lf 17181868148) (lf 7584211049) (lf 7584211049))) (node (node (lf 13490004103) (lf 109956800512067) (lf 13490004103) (lf 13490004103)) (node (lf 3154436111) (lf 8265006130714777223212) (lf 3154436111) (lf 3154436111)) (node (lf 135804250415315) (lf 1044942876092203076) (lf 135804250415315) (lf 135804250415315)) (node (lf 9408965512754617893054) (lf 130849266335814) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9731948680) (lf 810743600102408238) (lf 9731948680) (lf 9731948680)) (node (lf 65424767508503) (lf 139650191573046) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457315920) (lf 8560172030501967134728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424565)) (node (node (lf 1286299) (lf 774704906136551452) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 1130522262853320712) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 1044917583902015510) (lf 16040927463) (lf 16040927463)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1130494776941264932) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662547) (lf 1098968476817080356) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 98967723868206) (lf 7583686701) (lf 7583686701)) (node (lf 14564384969) (lf 127553751547984) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 140753058463824) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 100065222492214) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 963880277192114248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 9076842994153359736840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205)) (node (node (lf 10551960982613777399822) (lf 105563585773596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 137998105100300) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404841) (lf 118758396592166) (lf 132506789404841) (lf 132506789404841)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1080959579020197934) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 100066832859176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1949918) (lf 882796796832153638) (lf 1949918) (lf 1949918)) (node (lf 69826975162423) (lf 8707908129171172032550) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95118293082253) (lf 756690508969213980) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308936883) (lf 131953073193006) (lf 16308936883) (lf 16308936883)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 12282159251) (lf 14362476630) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 16107044948) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 6125057700878335901710) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 29140078370853) (lf 1080949680798302236) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 85221681266702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792429613) (lf 129755526299716) (lf 68726792429613) (lf 68726792429613)) (lf 9664364611))) (node (node (node (lf 10134560903) (lf 1080963977066709046) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 9372026945722454507560) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 101165472202808) (lf 64327403610133) (lf 64327403610133)) (node (lf 1024123) (lf 107757508804676) (lf 1024123) (lf 1024123))) (node (node (lf 96216999387271) (lf 810740301567524904) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 123157382692916) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523603999) (lf 129751499767816) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 12416376969) (lf 8264852999531353325596) (lf 12416376969) (lf 12416376969)) (node (lf 1466523) (lf 139654083887216) (lf 1466523) (lf 1466523)) (node (lf 15906676933) (lf 9076843000750429503508) (lf 15906676933) (lf 15906676933)) (lf 3162467)) (node (node (lf 8412526040113556504708) (lf 7895990176750040891422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1130504671606538262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503584177088541540398) (lf 15972810832) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 10469269532)))) (node (node (node (node (lf 1204357) (lf 89620801880094) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 900806795214782494) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 15570526312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194641) (lf 8560036937906308562980) (lf 7584194641) (lf 7584194641))) (node (node (lf 11342520453) (lf 109964250021960) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 9371846803936382615596) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917878962176150) (lf 10402529350) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141303419248833) (lf 140751984590918) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3422740499) (lf 95667175981102) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 12885590080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709958095064) (lf 972852292208869384) (lf 123709958095064) (lf 123709958095064)) (lf 3359035)) (node (node (lf 1286173) (lf 783712105391308828) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1130534357481406472) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 810742501865848876) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 8264916056523206393896) (lf 57728185999369) (lf 57728185999369)) (node (lf 118760746287240) (lf 90170355925028) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007157) (lf 8707908128071660404772) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888517) (lf 16107724912) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362444841) (lf 8265006131814288850990) (lf 4362444841) (lf 4362444841)) (node (lf 778323) (lf 138005084799056) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 8781713156148537688168) (lf 3416479) (lf 3416479))) (node (node (lf 10537312389) (lf 1144014370574942262) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 1153055654153191432) (lf 1876163) (lf 1876163)) (lf 3162439)) (node (node (lf 999903581552459926) (lf 109961632350236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 1130531059214909452) (lf 12953575583) (lf 12953575583)) (node (lf 1080992019110461640) (lf 135251071254566) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506559))) (node (node (node (lf 1105927) (lf 95668451377198) (lf 1105927) (lf 1105927)) (node (lf 1044936279962452104) (lf 7896107275837910876200) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15973728398) (lf 91269867634726) (lf 15973728398) (lf 15973728398)) (node (lf 140204310421687) (lf 9076897053841562697766) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537246853) (lf 10470162460) (lf 10537246853) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 864790090139303988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 81372987424776) (lf 8389369941) (lf 8389369941)) (lf 3326223)) (node (node (lf 14429708439) (lf 16107307120) (lf 14429708439) (lf 14429708439)) (node (lf 516157) (lf 17046683732) (lf 516157) (lf 516157)) (node (lf 7047258149) (lf 90169885884436) (lf 7047258149) (lf 7047258149)) (lf 3277145)) (node (node (lf 88255274414894044227608610) (lf 6641584558137745408030) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441906360) (lf 1130494775867523092) (lf 140750441906360) (lf 140750441906360)) (node (lf 132507057873069) (lf 17181474884) (lf 132507057873069) (lf 132507057873069)) (lf 1179683))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 7379481350381815316524) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 1044936279022436408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 140750642266180) (lf 2056427) (lf 2056427))) (node (node (lf 11745239183) (lf 11275468840) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827031) (lf 747672309632122888) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 14563844233) (lf 6641584557038233780252) (lf 14563844233) (lf 14563844233)) (node (lf 2056347) (lf 10402988040) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 10066984982) (lf 15369543845) (lf 15369543845)) (lf 3342691)) (node (node (lf 88859811120682653817520134) (lf 6715425577628246376478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 1130538756467507222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203907735727) (lf 127557845188696) (lf 140203907735727) (lf 140203907735727)) (lf 107212853706780))))) (node (node (node (node (node (lf 286725) (lf 878300893987373086) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 98966650126366) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 12349300792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203773452463) (lf 135255500439656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9740205152082650513412) (lf 12885426211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 7084360466799689891884) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 1130538758749208632) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 1107993268392165444) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745353871) (lf 819749699845537836) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 12214501430) (lf 1499191) (lf 1499191)) (node (lf 17114587295) (lf 828737102924939272) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 118759605059732) (lf 6641602571436743295004) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362575901) (lf 1130504670667014152) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 6789140491931134230550) (lf 7047274535) (lf 7047274535)) (lf 3195245))) (node (node (node (lf 1597575) (lf 878296496611885096) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 117658348077086) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 16509747227) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419347177) (lf 8707691955289546227748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13490266249) (lf 688195) (lf 13490266249) (lf 13490266249)) (node (lf 855780147877691534) (lf 117659287601196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777753) (lf 138004279394374) (lf 1777753) (lf 1777753)) (node (lf 1157564758318907584) (lf 1071975465952673872) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 14161436819) (lf 1144009972528431150) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 8855446067257749012544) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 972852292208951304) (lf 942181) (lf 942181)) (lf 3375425)) (node (node (lf 103914386137229) (lf 8855247889082935050268) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 738675560435449868) (lf 4362592303) (lf 4362592303)) (node (lf 13282160193960349040712) (lf 127554355527716) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 11544059948) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 9371729708147047514152) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906414733) (lf 1130531060825522212) (lf 15906414733) (lf 15906414733)) (node (lf 134706416615604) (lf 1153055656032239652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731940491) (lf 17046986878) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 11677630510) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 1130533263338471512) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 1153056760509939822) (lf 3211529) (lf 3211529))) (node (node (lf 30238650327059) (lf 963880281084444744) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 13422788680) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515)) (lf 3342663)) (node (node (lf 352291) (lf 85770229153820) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 1107970729880502284) (lf 12819226783) (lf 12819226783)) (node (lf 1080992018976014504) (lf 129754720993336) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 107213659177000))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 11274977320) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 135805189939383) (lf 1044936275599605816) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603750411) (lf 86871082958878) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 9371810779537410097204) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810589) (lf 90169080578056) (lf 1810589) (lf 1810589)) (lf 3277079)) (node (node (lf 118209782145171) (lf 6198817663272125448220) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 131955757547606) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 127553281785876) (lf 7852564517) (lf 7852564517)) (lf 3539291)) (node (node (lf 125905692598437) (lf 9371702681051725103134) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 1130537656821645332) (lf 1614019) (lf 1614019)) (node (lf 15906676909) (lf 15972810822) (lf 15906676909) (lf 15906676909)) (lf 13087408252)))) (node (node (node (node (lf 155659) (lf 107212987596830) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 864777995511398430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 573467) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 135255903092846) (lf 1974385) (lf 1974385))) (node (node (lf 92918464454791) (lf 105561438289955) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763625100) (lf 810742499248603180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151174) (lf 138001863278660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106334) (lf 8781623064364780814404) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 79724123619464) (lf 1080958478233501740) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638441930791) (lf 123157516910646) (lf 34638441930791) (lf 34638441930791)) (node (lf 12986944728738600517712) (lf 882780298453483528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801)) (node (node (lf 237595) (lf 7895981168451274506268) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 137997836664840) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 7231952421693516349462) (lf 7986798663) (lf 7986798663)) (lf 3211631))) (node (node (node (lf 1597587) (lf 810740296400142376) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 131951999451166) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 2097307) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753663525096) (lf 972867685371658276) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 131952938975276) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287332425) (lf 138005084799046) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 1062977062656868432) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509587) (lf 12080775220) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968320663) (lf 12885917760) (lf 135801968320663) (lf 135801968320663)) (node (lf 876611) (lf 1107960283043332104) (lf 876611) (lf 876611)) (lf 3522881)) (node (node (lf 990895282651873420) (lf 819740902410338332) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 1130504670935449612) (lf 4228309023) (lf 4228309023)) (node (lf 13282160193960348811304) (lf 17181212708) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 810740300225347624) (lf 128104447385737) (lf 128104447385737)) (node (lf 15839297676) (lf 1130537657895387172) (lf 15839297676) (lf 15839297676)) (node (lf 69826975260759) (lf 1044926379994955814) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86321394720901) (lf 139646433460291) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 123156980039726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056403) (lf 1130537662458789992) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 47832447049751) (lf 1144024266179592264) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 15033172052) (lf 12953526455) (lf 12953526455)) (node (lf 1990851) (lf 134149948997646) (lf 1990851) (lf 1990851)) (lf 3244369)) (node (node (lf 1400995) (lf 9371909845535072895004) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 882790748645785614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1126030764565946538) (lf 13153992772) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 107214061830190))) (node (node (node (lf 4764917767) (lf 1144013272338382900) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (node (lf 1089988771729391762) (lf 1130538757541249062) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 8560262128882793775160) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 96216999387275) (lf 1144001176435408926) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 12080283700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510338079) (lf 9127378952) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 7379409283991684235292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 15033401440) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 828743700665794580) (lf 15638241477) (lf 15638241477)) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 8264916051025648255006) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910847266882) (lf 738675561106538518) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 69826438324271) (lf 14496235600) (lf 69826438324271) (lf 69826438324271)) (lf 878288799225069596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10940039198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 900806792530427934) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453641) (lf 2056272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211025) (lf 6789149506826970382372) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731907717) (lf 963880284506996808) (lf 9731907717) (lf 9731907717)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 1130531062973005892) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358904033) (lf 134148203872326) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 9731932296) (lf 819750799357165614) (lf 9731932296) (lf 9731932296)) (node (lf 65424633258007) (lf 7896107289032050409536) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585320401323098192) (lf 8707745983091911983112) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567)) (node (node (lf 1302683) (lf 7379481341585722294300) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 1044920334828765192) (lf 12953559221) (lf 12953559221)) (node (lf 16577798375) (lf 9076843001849941131286) (lf 16577798375) (lf 16577798375)) (lf 3178869))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (node (lf 3825541129) (lf 1144001175227432990) (lf 3825541129) (lf 3825541129)) (node (lf 128106595131529) (lf 828752501791981604) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 8560262117887677497380) (lf 16577880243) (lf 16577880243))) (node (node (lf 765696608578928779) (lf 123156242071648) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 4362461225) (lf 7896026214343152943150) (lf 4362461225) (lf 4362461225)) (node (lf 15101272265) (lf 138004279394384) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 1071986461069115472) (lf 3293443) (lf 3293443))) (node (node (lf 10182981059645083369476) (lf 1080963975791640630) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 1080973869248577608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892581) (lf 1153049057083326472) (lf 1892581) (lf 1892581)) (lf 3227973)) (node (node (lf 86441664369572064459407374) (lf 864776898684125212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 85221547048972) (lf 8523341855) (lf 8523341855)) (node (lf 128108608430249) (lf 127554489745446) (lf 128108608430249) (lf 128108608430249)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 11678277678) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 8265006128515753967656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1818766) (lf 1130511269750145062) (lf 1818766) (lf 1818766)) (node (lf 69826975031351) (lf 9003056034351061729318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537279629) (lf 783712106733486108) (lf 10537279629) (lf 10537279629)) (node (lf 12282388627) (lf 11677958190) (lf 12282388627) (lf 12282388627)) (node (lf 6510321749) (lf 1130538762373087342) (lf 6510321749) (lf 6510321749)) (lf 3162383)) (node (node (lf 14429642899) (lf 117657408864342) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 131949717749844) (lf 12416622761) (lf 12416622761)) (node (lf 7315726437) (lf 738668408912248846) (lf 7315726437) (lf 7315726437)) (lf 3424599)) (node (node (lf 29140078338053) (lf 10469998620) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151800) (lf 1044920335231418382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429788193594314408036) (lf 130855037943876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 117660831580246))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 11275305000) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 138001057890360) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040507) (lf 972885277557702724) (lf 1040507) (lf 1040507))) (node (node (lf 9731956871) (lf 900812294115098664) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843423) (lf 135249057988616) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 14563860617) (lf 86871887822876) (lf 14563860617) (lf 14563860617)) (node (lf 2056371) (lf 17046683772) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 1153055654958497812) (lf 15906676901) (lf 15906676901)) (lf 3195235)) (node (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 85222218055702) (lf 15369576645) (lf 15369576645)) (node (lf 16175194347) (lf 16375513168) (lf 16175194347) (lf 16175194347)) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 107212987924510) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 963857187447930910) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852101) (lf 16846225512) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161873) (lf 9002758795676143108132) (lf 7584161873) (lf 7584161873))) (node (node (lf 13490004101) (lf 1144024269602144328) (lf 13490004101) (lf 13490004101)) (node (lf 105015105872015) (lf 963864884029325356) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571222) (lf 16844980294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304291786976) (lf 1108013059601662022) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 82814444134824463330082835) (lf 963865987433283630) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 105561438453824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668572) (lf 1044909887320539144) (lf 140752589668572) (lf 140752589668572)) (lf 3391803)) (node (node (lf 10478164980977407000588) (lf 9371729701549977747484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 1130537656016338952) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927)) (lf 3277175))) (node (node (node (lf 4630618117) (lf 878307491996762156) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 9371720700947792756776) (lf 101716168335525) (lf 101716168335525)) (node (lf 127556839309448) (lf 137999715713060) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727329415253) (lf 9003056033251550101540) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1206980094170578948) (lf 131952335093872) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583670313) (lf 105564793733166) (lf 7583670313) (lf 7583670313)) (node (lf 104576584825608356753915930) (lf 138005219033168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 9076897090125446414440) (lf 3449251) (lf 3449251))) (node (node (lf 12147990677) (lf 1080969473349779520) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813353) (lf 123158724870216) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 1153056753664835592) (lf 1876131) (lf 1876131)) (lf 3211591)) (node (node (lf 999903581552459918) (lf 900805695703154716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 1130533258238197772) (lf 17114341567) (lf 17114341567)) (node (lf 1080992019110461608) (lf 17181229094) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 1144009973803499566) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 8855337967672552390696) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 137999850012710) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805995245751) (lf 882806686732550200) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11610988677) (lf 85771571658780) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 7896071253637961613364) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (lf 3490067)) (node (node (lf 12282159239) (lf 1144046256412147824) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558540946620442) (lf 8855446079352376918102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852630117) (lf 107762072190996) (lf 7852630117) (lf 7852630117)) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 7379454321087469649950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1130504671472320532) (lf 565315) (lf 565315)) (node (lf 15906726061) (lf 655430) (lf 15906726061) (lf 15906726061)) (lf 1335440))) (node (node (node (lf 1122313) (lf 107214598537270) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 783720898799976492) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400518164) (lf 1130531062167699512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050675347516) (lf 972885277557784644) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671480971) (lf 92368641425448) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 8265042165009354391606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587351) (lf 747672310303211528) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 14564139157) (lf 8855193845887406506012) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150015983770) (lf 16845438984) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892455) (lf 118757322850326) (lf 1892455) (lf 1892455)) (lf 3178857)) (node (node (lf 88859811120685952352403462) (lf 7084360459103108497438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 11007123492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175194287) (lf 134154915053656) (lf 16175194287) (lf 16175194287)) (lf 1144003926019784732))))) (node (node (node (node (node (lf 548869) (lf 819744752982736926) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 9371756724247253647390) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 16845832248) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 17181769832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1188989886728839174) (lf 12886237248) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1062944631225090188) (lf 810742496564248620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254295) (lf 107762541969476) (lf 65426915254295) (lf 65426915254295)) (node (lf 14093884496544365527102) (lf 140750642348100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6420178585566483398790) (lf 864785696119324716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 1144014369366638646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 828737103596027912) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 972878684649324680) (lf 6715389547731715719196) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8389140541) (lf 882790748243132424) (lf 8389140541) (lf 8389140541)) (node (lf 7986864231) (lf 738672806958759958) (lf 7986864231) (lf 7986864231)) (lf 3244397))) (node (node (node (lf 1204363) (lf 783718705078321192) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 9371909846634584522782) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 16510050422) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507124990184) (lf 882795691616272420) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7379454313395251101828) (lf 1597524) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348821) (lf 138004547862598) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303352131776) (lf 1098997064119550032) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7748434236364146507923) (lf 819754097892048948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 827459) (lf 1044909887320621064) (lf 827459) (lf 827459)) (lf 3408193)) (node (node (lf 846763051944411276) (lf 98966515908636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 1130493675819008012) (lf 4362592287) (lf 4362592287)) (node (lf 13282160193960349040680) (lf 129753378816036) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 7084360464600666636328) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611341) (lf 1130533259848810532) (lf 15906611341) (lf 15906611341)) (node (lf 16443654324) (lf 7231952430489609371686) (lf 16443654324) (lf 16443654324))) (node (node (lf 95118293049483) (lf 17046683715) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 8265105211006091182126) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 1130538760896692312) (lf 1827027) (lf 1827027)) (lf 3227913)) (node (node (lf 47830836371475) (lf 1008916277358231624) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974313) (lf 139651399532616) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990891) (lf 90169483231246) (lf 1990891) (lf 1990891)) (lf 3293515)) (node (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 1130538755796418572) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 135252279214136) (lf 7449976939) (lf 7449976939)) (lf 94568939913260))) (node (node (node (lf 2617368583) (lf 12080144436) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 8855401018067335692328) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 1130533259983028262) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365782) (lf 972878680488017976) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 25840603750407) (lf 1080950781652107294) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 900818887158333492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 91268592222216) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 100615985488007) (lf 6420178592157042720796) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 14362312790) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 99517145063557) (lf 6641602572536254922782) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 1130538756333289492) (lf 1728707) (lf 1728707)) (node (lf 1080994218402152620) (lf 16375513158) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 139648916652158)))) (node (node (node (node (lf 548875) (lf 963877533244899358) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 105563719991326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 1269830) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211053) (lf 17181818990) (lf 7584211053) (lf 7584211053))) (node (node (lf 110510650499207) (lf 1144019869408149568) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 9371765739143089799212) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 972885282054144068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445881521099733975230) (lf 1153040265016705092) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 79724123619464) (lf 11543904300) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348696) (lf 882780299124572168) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195187)) (node (node (lf 253979) (lf 8855211860285916020764) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 85221278613512) (lf 4094009373) (lf 4094009373)) (node (lf 7986798631) (lf 82468741365782) (lf 7986798631) (lf 7986798631)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 1008898686447255592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1080950780309930014) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 2097403) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986913395) (lf 1044925280483328036) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033287691) (lf 14362894422) (lf 5033287691) (lf 5033287691)) (node (lf 3154485289) (lf 11543740460) (lf 3154485289) (lf 3154485289)) (node (lf 1549287205854937160) (lf 138005219033158) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3219847) (lf 1071984262045827152) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465157) (lf 98965711192116) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 139650862661696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942147) (lf 8560262102494514708488) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 9371765730346996776988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 882790748511567884) (lf 8523341879) (lf 8523341879)) (node (lf 13282160193960214593576) (lf 107763280150566) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 864786796906020910) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 7379517376979811090472) (lf 128105521160329) (lf 128105521160329)) (node (lf 15839494284) (lf 1107975678689460260) (lf 15839494284) (lf 15839494284)) (node (lf 69826975260727) (lf 972868784883367974) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 95117487743109) (lf 139651063988348) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 1008901982364893230) (lf 12282405043) (lf 12282405043)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 1179732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639145) (lf 123153624596564) (lf 12416639145) (lf 12416639145)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819)) (lf 3375445)) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 85221681184782) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 118760409858116) (lf 1941613) (lf 1941613)) (lf 100066498052150))) (node (node (node (lf 4765048839) (lf 900827140072210486) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 9371954888128416448552) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610181) (lf 140754334040102) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050110474928310) (lf 8707908139066776682552) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 9731956875) (lf 774711504548495400) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 8855401024664405458996) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523604055) (lf 9127460872) (lf 8523604055) (lf 8523604055)) (lf 3522845)) (node (node (lf 10134659209) (lf 711654508668895260) (lf 10134659209) (lf 10134659209)) (node (lf 2056383) (lf 139653010145376) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 9002893894868871446548) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 94568603549726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 747682760361295894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503521126143666995246) (lf 15570108496) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 878296495806578716)))) (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 8265042151815214858270) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 14496784472) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722695761) (lf 747687702794911780) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 92918464454789) (lf 13422362659) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449468943) (lf 900814489111822380) (lf 7449468943) (lf 7449468943)) (node (lf 135804250415255) (lf 1130537660042870852) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358904001) (lf 135247849717830) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1543675923) (lf 864786795630952494) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 109964048269376) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345490649) (lf 9002893888271801679880) (lf 141302345490649) (lf 141302345490649)) (lf 3211577)) (node (node (lf 1269907) (lf 8855220867485170778140) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1130531058946473992) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 1153055655092715542) (lf 15638257831) (lf 15638257831)) (lf 3228021))) (node (node (node (lf 4630585349) (lf 92369916493864) (lf 4630585349) (lf 4630585349)) (node (lf 7046897705) (lf 7379472340983537303592) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906121) (lf 1130504672546062372) (lf 128107668906121) (lf 128107668906121)) (node (lf 16309182643) (lf 9002983975657512042532) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (node (lf 7583686697) (lf 100067235512366) (lf 7583686697) (lf 7583686697)) (node (lf 123159866687688) (lf 138004547862608) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326211) (lf 140753998102608) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 12214992950) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 13422461000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 9003074032256896827400) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 855771350710796430) (lf 9371810766343270563868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 972862741059141644) (lf 12953575607) (lf 12953575607)) (node (lf 132506789388457) (lf 129753513033766) (lf 132506789388457) (lf 132506789388457)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 11677491246) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 105564391079976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1949838) (lf 91269867552806) (lf 1949838) (lf 1949838)) (node (lf 13798700558169410289718) (lf 1153049059096592422) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11611021453) (lf 819740903752515612) (lf 11611021453) (lf 11611021453)) (node (lf 16308953267) (lf 139649654702126) (lf 16308953267) (lf 16308953267)) (node (lf 8389402717) (lf 1130538762775740532) (lf 8389402717) (lf 8389402717)) (lf 3211535)) (node (node (lf 10671546503) (lf 1144031962760986710) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 1144046255204073556) (lf 12953526441) (lf 12953526441)) (node (lf 7852597349) (lf 7969732108252646506510) (lf 7852597349) (lf 7852597349)) (lf 3490135)) (node (node (lf 55528894341157) (lf 139648446742556) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922748) (lf 10403086356) (lf 140750441922748) (lf 140750441922748)) (node (lf 13429734148749317144620) (lf 134153572876356) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 131952335257712))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (node (lf 102762974726248130400632900) (lf 138001057972280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089211) (lf 1062957271447289924) (lf 2089211) (lf 2089211))) (node (node (lf 96217938927759) (lf 92368641097768) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 12080611380) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114603743) (lf 17180983304) (lf 17114603743) (lf 17114603743)) (lf 3490079)) (node (node (lf 14564139159) (lf 711654511353249820) (lf 14564139159) (lf 14564139159)) (node (lf 1400987) (lf 1130480481410842632) (lf 1400987) (lf 1400987)) (node (lf 16443547845) (lf 90170020102166) (lf 16443547845) (lf 16443547845)) (lf 3260771)) (node (node (lf 30239724216359) (lf 95668115193886) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495621) (lf 137998776188950) (lf 13490495621) (lf 13490495621)) (node (lf 16175194343) (lf 16509747280) (lf 16175194343) (lf 16175194343)) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 1144003926154002462) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 1080950779504394270) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 15838961772) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192107241) (lf 1153012775078117412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342585993) (lf 131948912214051) (lf 11342585993) (lf 11342585993)) (node (lf 131404458746023) (lf 1080958476085788716) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108004270019068054) (lf 118757658394694) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304291786944) (lf 1108019656671526982) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 10134659219) (lf 1080959577745129518) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1144019866924777536) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668568) (lf 1062924286098456584) (lf 140752589668568) (lf 140752589668568)) (lf 3506491)) (node (node (lf 10478164998020038606868) (lf 6715425576528734748700) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 1130538755527983112) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365787996326) (lf 11006427172) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342711))) (node (node (node (lf 2483200005) (lf 900814494413422636) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 7379481348182792060968) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557845983368) (lf 972867687720615972) (lf 127557845983368) (lf 127557845983368)) (node (lf 68727329169461) (lf 9076843009546522525732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1206988890263601156) (lf 1335420) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7583834157) (lf 864786794288775214) (lf 7583834157) (lf 7583834157)) (node (lf 1827037) (lf 17181925456) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 1153056760107286632) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 12886081600) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558569) (lf 1008916276016054344) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 129751768203276) (lf 1925351) (lf 1925351)) (lf 3227975)) (node (node (lf 1335331) (lf 9371846795140289593372) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 1071941932861472780) (lf 12819292335) (lf 12819292335)) (node (lf 8855486620552901755048) (lf 12348604472) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 1335363))) (node (node (node (lf 1543577607) (lf 1144021519413788718) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 109962437656616) (lf 3154485291) (lf 3154485291)) (node (lf 1513271053890756680) (lf 972868789379727398) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140204310323415) (lf 7969876246530466807864) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11611119757) (lf 1144000076923781148) (lf 11611119757) (lf 11611119757)) (node (lf 31339638579221) (lf 8855301945472603127860) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369885) (lf 675614715594063880) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 14429642887) (lf 1179772) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 9932685332) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 8264898036627138740254) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 85222083837972) (lf 581699) (lf 581699)) (node (lf 16175177957) (lf 14496235590) (lf 16175177957) (lf 16175177957)) (lf 1179715))) (node (node (node (lf 1188972292462395396) (lf 1144014371850010678) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884133) (lf 8264925065921484406828) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 1044942872669454404) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745222795) (lf 1144006673993547816) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 8560036922513145774088) (lf 14967038111) (lf 14967038111)) (lf 3227941)) (node (node (lf 14564139145) (lf 92369446043676) (lf 14564139145) (lf 14564139145)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 127553416003606) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 100617059377319) (lf 7379508364282998194206) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664485213765386246) (lf 16845668388) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114718443) (lf 135254426697816) (lf 17114718443) (lf 17114718443)) (lf 1144021518205829148))))))
set_option maxRecDepth 524288 in
private def p24359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d642574fe980de3fa47f8500b80de402a7f4cfe90e150fee1f283faa02f03a436c873ea02b164403784a0a0270edc197836107a140462cb82471f2f10d47cb500f808211c408b83f3029e1cc4370c7a30dc140361898656a0173f9c7f180889fd73fac042408983860222804c5c70bad401e23f866aa00b045c0a750038a861514017500187be0c5c7e78ff11fc73f8c3a1444388861342195c58908010ca6194832b06f93ffe2918f7c9ffb1c8c3cf4ffb8f4a1dd42994ff98396083a7cbc56d0b81163e0e180610113163c7cb4087810e00040444ff7864a083a7f7c3e51fdd3fd62c88f7c9fe703ec0894f818dd61bca399cf810e6506960d281409fdf01547f74ff1838616440fd4f458b2e3d127f7c43107f53fb614981f89fd71b347f4c7230e8a3e327f3c3df0b1a120c2014fe5879214140dd44a189421c2a7f1c7670e113f862d58fdf9ed21df27eec29503f13f6e1ee856308de0fca250c7230e8a100224fc49f098e12827ecc47107e53f461ee806d081a122c7e78fd1029d3f5e07781109fab15dc7b84edd87ca3b727e9c3171f813f4618187409f9f163424584029f9b3ee403186cb8f02021419bc7670d950cd619a8369066d3f2e2b585c09eab07047aa4fc183863f027e4c3bd1d953f1e0e18311044a07ec7bf85ac8db31e6c36c4fc58386088c0fc8fc3892a02127e0c58500d607ea181c78f0dc90bfe181836105fd3efe27a851c9f7b14042fc868c9e530f1c7944a8d951a2b8c1c88a84951b0e1c1c083831519370e7de8fbf1b4a08bc6e14fbf846608ec6cd4fbd99e233a41188ce49f77072402781ea8c9318fc4e146478c9214e43234fb98b0616aa7dbc57b03e53ed605880e09f6703f40174fb18bd2114a7d7c3bf065d3eb629a85378a6e182a7d5c4c908a91e0e39187828d57161403785ab0d561df27d4c0b1020d3e9e27d84d08cdf19dc350466b8cd6150433747a986ba1ea43d34ef3832a3bcc26842118b3a08427d2c4e11eb13e8e1dc8f2c9f4312fc229452189ea114a28fc521097e147a390c35d0e5e1c8218ec31d0f731ee438ac7a10e293e7e2cc868b0cd106f61e281bc9f3b19a4333832d093506b60c981ac9f370ee43054f99839a099c0174f7d80c63df27cbc31103f53e561dc83d09f2703d40894f918d861aae355873b08013e3e01185509f1b1644200c3df08013e2e1ef806f08053936167837c9a3b072c2cd855099ff393468e806f19fd393603080631c99125638286c28247048c24a846c9f1310d42dd4f8789ea11527c2c2430b3601d41064f8381061bf637e8f818f4a1b127bfc7050ef93df61ef84011ef7020c7bcc73b0f461b0a7bbc42d08262e327bacc8305c22f927b9c7ad0ea31e843a84f7187ca10cc02583fa9edf141c3534f6d8b2616f23d4c7b50e351aee3d486bb0ed6143a7b5c38507990fc61ee83f087fb0f7c1fe4f698f461cea7b3cf671b6a08546d24f67845a08846cc4f65898a112a7b1c009017d07760e081dc8cfb19cc33e4f6180e211527afc5930b753d5e33c8f569ebb0f742ac841f07e13d6e36986fe9eb313d428d4f578c6613427aac2e10ab600fc0ef4f538ab2108c2d540b384ca02cc0834f518a0a0f243484edf87823b7a7a7c67709fa198c3474f4d8eda1dbc39541bb832a06ea357c18d0a1e11cc0cf43db839201242bc82f5049207c21ecc3db06be0f62356c6c5002a1abc3564f4b8a221a1c7a4c7b30ed13d1e1e386929e8b072c1918245041d3d0e309857f0b593d062ad81dc9e7f02cc14c81069e7b0b3c1984f3b8e061c5a349c6770d251c663c787189e730f940e48057005d3c7678e85aa8f171e8c3c54f1d8e061dfa39bc7670e6d1c0e3d286fc8d731ae438140b5833202d23adc78f0eb51bc678e86f09e5f3cbc3784f378bd20aaa79ac59d041d3cce0e582109e6304141554f2f8f6a1da2796c26505553c7e78f85109e570d5c78141bd8a06065408281bc9e37064c78d4f298cee140430486909e4f1cd4369c79b0da51b7e3c786de8f0f1e6c3c34f2589c2112a791c7a50e653c86375876a9e3f3b5c3b54f1d8f6a1e9a3abc76f0ead1d5634b8b708d7b1af43aa4f1b89ca0e640d64f198e6e1d9c3804f17872e2522376c4e50dd93c5639987a50efd246615c89189e27172c2f34f118e261e843d64f0f84ca0a9a786c5950b75079613285e503ca0a122e2c5350cd1170e2e185350b893c2e35f87ae9e1302dc2e789489e0f16643344eef871e3bba782c7b30f4d3c0e1cb83d09e030d5c1e84ecb86a63b2a77fc1cd039e0df24a4c2650511242648489489dfb0d8c1534efb85822522770c6731dc13be677383cc9def1c9c375c7ab0dd53bd60f0839b05053bce09181ba9de30f9c268449188ca1242145c0dd03d20a2a777c4df0ba21a02776c2cf1dd709941cd837c9dd3063426f819e92130afc4844ee79dae1c9a772c39d027a06aa771c34f03113b8626f867e9dbf06540ac81ba9dbb15dc1fd472d8df61c163d187048d831b0439647738d561dcc2994edb823e00ba76cc19503793b5e3d587a89dab1c94769c7b50de13b463dd86f78ede1bda3d9c7b50f653b3e05b82889d9b0d44765c39507a13b263d987b50e491bb60c980df073e06b235fc6bf0dd906ae0c981aa9d8f063426c8385033d14560c784ed074e06c2289c0a5031512e628a84b90a25) (q (ReplayFast.packedGroup 6 0x1ed46c1431f8f3a0a342a98075128a027c4948947206e05e40e5804508ae131c2cd8f851ff217f4182831f069a35dc0938e1b1b3e2c546b58e351c723d4c71449479b3635dc6cf8da3090a296c11b8da48f3b351c2a98929051a36844a2809f0f3a36646c389471c6a08846a94947890a3d9c52d479d928e1e726c3c0671b0e36241108f409f8b0c3c7f44e238bfa170a2a9cda10aa62ce270ac6230b75154e2a98d469227091c03a80a68aa736842a9817b1f89154e2a98e150ada40440bf8fd505fe115c2c98f970b76027c2fe8d5b1b3636646d482e50526244a70ac929008a3684718878e8f4b1e9471182211c293f3627281a8925324a414f844a9673367c2048d9c8d631b6435849299f9a41040bd817f1faa044417f89291b36356c1728da88b5f1df42d6c5af0a4616b258ac48514b62c541608b38a0833f34088828d128b251481fcd9f1b4612146bb50258ae6113a80dcb3b029a2bfa7e6c5531f8f012c718c56d07f538be61d8c3d09a1389e504833d1409385e28181b89aab406c1f849438ad2187c2df428d9aaa250c1464d55851a012c6d081750f3d251e71782211c2d250e0ba8095128a3e1c4a38943094e368a3cece2f1aaa385c3ce85851aae1c143be85a915ce155471384451c61355e03382930b0a07e2573c5590b51154e7e68da0851b0a340b98d9a851b3684146817502de154c22b8fc50b262b9c2df86231b592b9e6ad8da3067215b42b58d9d05fe36a423882e515cd154e6d18da11b4a10a46cf8d57065a08dc2a94d57885236641128a5e851b084c7e3828d048e40026a9cd531aae3d0470c50019a8e367c6cc8fed80d23d02385c70b1f190a360ba8fc70519356630e861b1c75154e2c1861d0b5a1df47b4840107fa01a46ab84831ab10a36109816f1b46351c6d28d9f1ab601a42c1828d0aa636727e3c1751f8d131e26384549f9f0efc1984fcd9b4a104c6cf4fc79b423f166d184111b3d3e76060802e9e833e342c882930e153bbe34d83d89c5b13e476c478f8f1e38b42098e349c370f94062802e8f6b3e342c88293043a1c2e3a2870b03f11eae31185c28f4b08dc10e8e1a8f4713d422c47a18b3608323cfc79f1c5a1024714479f883a1044713479d8c3a38ba3cdc50307923b6236fc6df00291e3e21484111c5d154e2c184011ed21df47dc855307f51abe26c86ae8ef716747ce47798b0a3f1a3bbc0611f891dbe20d8fcc8edb15543cf47678c1e40923b2c0611fd91d8e03790008ec30f7c7e741c183823d020cfc18d033d06ce0c781b283b707040ed41d9838207620efc1c103bd06860c681a0834706340d1419d831a06721f6c3dd07d90fbe1ee83ee836b063c0da41b1831e06c20d7c18f035d07f60e181fc88070f7c20141f9838607e2344c6750d111a1633a86848e5f19cc777467f8ce619fa202c3df08091a0633986808d0f19d434346f98e5e1be2377c72f0ddd1c463b78710823b1dbc08e47238ede1db235bc7230d6d1b6e39186da8d9b1c8c36644418ece110235ac7670d691d0e3b387428e271e84389470f8f561c3a36ec7ab0db91c763da871c8d671e3c359475f8f1e1e723a6c79b0e990b363d282cc8da31e9436846a98f461aa2299c77b0a651d763bc85328e8f1ddc29944bd8eca12f238fc76109791c763ae84bc8e231d8c25e470f8ebe12f2220c74708810d7638f835c8dbb1c741ae42cd8e1e0b32359c7110599047636e811c802b1acc00a46b18d620052354c6a900291ad635a80148d6f1adc00a503d8a8e179a195c06906553fc60378ff09f6f07247db4f8583963e12091c3e702453ef633b8fbc9f1b01bc7c64f5584623d52781c3b91e053cfe03c8f3e824f065c09346398cf218e2346c6770d191a3e33b868e8d2319dc348420d83960832105c1cb0415069e0c981a68353064c0d441f3839207ca0f8c1c903e107b60e481ec83df07240f74209839608222e6c67b0b990b6e0e782da88db0f9c23641eb839207aa0dcc195037106de0ca81b69dc30e4c770432d80f60cb27a3c5011e8d3d1603d8f449e9f0f0c7a74f518cee3d426a9c06900de354a81dc02f0a86083278ac151005d0a362118f14850f0a1c1b1828ca07304a40c24eed81f6044214fc4bf08a90a6e1df8eec841f090c03a81cb1f0a166c14d829f041d40de03a82431fed1c2e391870aa05f1a2c335479f846e1e7a107c20f1ffb0c7c1be4fd989f611527e8c599205d3dfe7bf85a88943160c2504f53822e3f4278ac0411ea63c547ec4f358cae1b9e7fe86e6865b072c1968f34a06b072c192859d041540ce28184529fef072c7fb4fd987ba15647ec502787be409a1f9c3dd07e540c62ab85aa83f7070c0fd4f918b063e42817c68b0ccd084603d81cb065a0842816c583080140ae0198084a05303fc0175027890a100a7eec1c31fb93fde2ce8ff68f071b343c185a89e971e0c3664f478c123d1a3cfc6190b511e6624a807e801b0034074477589d63d2a008c5870b8e195c3cc879f0f4a1c8c3ba86e70a6600440a747858f4a1e1236ac7a30da9409613c855f2011408e2c8806f03860a542e381f9204317bc38587230f253fbe2b68feea03f1a5438dc4f70a391b963da871b06b91b26372878f0d9140761de869707ad3fb60e1821f1fd9406e2918400a0331b34391874507ff0f7c1ff4759877a3b3239dc73b0f46) (ReplayFast.packedGroup 6 0xe7c06981a7026e04ec045809f1f32437a87ac0cf21e943f613280fb0c120f1c15550fb8f420cd287cc5970b7543de2f58686a1eb030c01750f381de02d2878c2cf05f9147e28f851b09ee1a7a877c44b21db15cc1fd50eb8e221eba874c0d70229439e34a851e85d70e34175867ea1cb166c10550e38bf60f1c1538079055542c61cf90b0a1c31ecc34347538dde1d4a858c4e32161437e06981a705120a0c09d857503e143761ab80910311436e1c984df0b9e1a0286cc13d05f9435e1cb90baa1ab18ec17e41f783ee0c6a869c12905fd43462588f58a19f01e401750c989c64322866c7af0e46142a865c5e301ae0a22864c69b1f7d431e27c8edea16b0f1485a50c5876a1a14861ced10365430632a8b6485d73c4417550bf877a1a641eb50bd8e221eea85dc3b907ad42e61dc82aa928f138c4a350b78caa1a120d1c133034542d607b8e2ca1670d5c1ec47578eae1eea858c0d3035942be02981eaa15b0ed40da86852157050c3258332a15307fc15250a78ade07b26c5c1ed03d614d400b820c99f7138c0d64cdd876e0d341ea406b9b1601ac037806d19b901ae6c58cfb00d6337a6c5c05f00c2018c6c54f7980c210642c880851ef2100a82ec56720b942962b790a3809207ba79dd06f05c63cea850d05b0dfa021a7edc04320de3c647ed4edb80ee3b6a84fc11f1e7142767c1905ca1370cdc043509980f2351a84bc0351f06421284ac5850ab6424e30e85a8a12315bc2de479d88ea1e7238cc47f060a1c623d0c0790f41423e2c285aa834b01340d281411dfe3e721f9c033084a0fca846c04f03dd41ee2bd907a8acb08ac2b282e700fe1bf40ef507180a641c20d2c04d0349422e03d83231ff10bde029857905ee07c2844c61d0b59421e019876ea10b156c82e5083a092020a840c3b71d95412619b90488f07160c20d80350ab61e0a83fc60d0b5941362ad857f0c26413482e507d80ba020a83dc05707f51e0e3c18082a0f3015c7ee507780aa3b72817c56520b93f76120902e8b17162c7ee50758e9a1b1a839c275017d41c6125856f05e70bcc0f8506f85c641ba2f9c56b0b7517c62f885290be541be2b281dea0db159c1f8506b8b1241a60188f7ca0cf0b3c1994f3b9e760d0a832c56d08621702831c5970b810bc603d902e84fb0bc413e50618c3a104c2d4505f8d521b3c05f505d807609d40ee505b8082416617081dea0af15e40f8504b8086103482581dea0ab0b3c1df8332a0a70e6c4a4505182aa049a827c24d009201d4817504d8e061dfc2d4504b8e061dfc7dc50498f0216b2823c0a1013e297a39cc0430ace0fcc17086b98e721ae40ef504580de16447ee43f388e20fca821cd850df541066c385a884fb09f40f5503f890a10442014e158b263852817c5970ade3fe410681f1053607ba813c57b03e140061cb83d106d60a227f0c57b03dd3f163af84850e753d5602481ea9e3b3d542ad8f1c9f0b13ec22c4f538a0606ea7a0c04b086a029a528c339066a0c3c5284f27827a0e7471cc4e5035538d62d4877f1c533c8c1f84e238b0a089c0fc4e218b2201bc14a870a87df01041f74d8992a625646bbc4a7129d35ae2f186269ab73e842254d558b06104c6b54d4785421ed62cd8f328f430a843d0475f80da409a3a0c34d07a1000e0018d468db30edc1e94657807a0cb22c6c50f0e1e1daa196c4610e961d247918f691aa90cae034832b052e405a146c59d0419019e093802e8007367c0348da100ce0a34001832d206e101c6d18dab086e10cc2c68da51b3a10042ac8f690efa18742d2452589961152196c0031b3e01a414684071b36368c21b84331b4a367411b8d8280070a340338d9f0f6a356c2528d7707d210e403a85971ff20c14106828f094a101c0018dab065a40fc0508952800701a42c68fe709061cf439f87411e461b643af80e90cae000c29283f09aef1ed41468d9d086a36926adc2471b491ed66cf80691b420a34203858308023da43be87b500ce40dc6d0828d080e160c6c48d5b1b4e36ac6d6848316ca188422b4d5b8c3a36823dac0690b0610047b4877d0c3a16b411b8d9a8eb70eec1eb406780ce351a2d7c55f015600f413c80bf1e4e0fc2257c5930ad2187c2de40679b32367c14684071f1a1d043ad87b502fe05cc0bc8067086a368c2038d9d1aee12142578d5a80cf05fc14684071b42019c2d747b5851a101c3da90008b5f38d411085ae9c3713944a344af88e212ba1f7c47107dd019e146817302f2019a70cc5570b49019e03384a5080e367c6ad903f1aee3e343a08303200a0c1418b8dab1b5a40bc22b4d898aaa185c2d245af9aae187438285ae9b0f1df46c2cf691f19360e2c184010ab23f8258ac4e1089124a623a8b328f3b158c1f9471983f63f8c20146b18e3200522a9c6b101d10c7e2ca85c0851b351c18f817f0aa624a4022828d1b061e7404f808b162a366c6cc821d20011e760bf89131b3e1e746cd8d99043a3f123cec17f0f3a367a6c1cd9f00d236846d285830c3a35ae200873f1aa71d342304947873206aa4a2c3bb036d0c7e6a3831f0aa60a344a2809f0116251c58ac597041a388c22b4947851a154c4a2809f063e251c0bc8d9f1aee368c24284570b262ccc7e58d5b08e636a24a3cd9f128e388470c821d1aa5251e6cf879d090a296c6cc87b5843a366a3cec0691b0a))) (q (ReplayFast.packedGroup 6 0x2f5c6048c2700da24f27b0cc4f17bd3d7e08481d09e97084c038807517be132c7a54b9585022e527a5c4af08b53b5600b804503a12ea60cb8199175133062658f6099531ccc8154c8f8ace010c639cf8303b9315e27981b29893137c1c9868097eb3b541e64bdf983608846004bcb843e08e4631476d9e961db236fc41520d504d636f8134975f12147bc48258086159c412905c974b2ebc5d2840d0846327a5d7cc871926105c6474ba5974a328a5d4c53b0a7a00ba5d2c40b1981209678c83f08647104c20f8c8683a313140e88323039620925cac04922b92e3e31285bc96ff2ff41148c0486470c8c6074a9797aa0a4c631483f98620a4c5e5482588960cb60cb819907ca012c0174323865a0d941bb91810506304c0e89157098a20948bd8a97089645640cb8199009600bc5bf883f17fa09d419180a30f8d20fe41f827517f92dfe20390ec952f455c0e8856922e2187c7c48f64904b132c5d48ba51eca20945dc84350dfa114a412c21508261d2e6c39094865b13141f2844a8647065c0cc8823104a00ba0e8c1d1171e326c031832d176a0c8c5ca84cb08a6115454b86cb18b61e843a58213212e368254bc323172a455c20386fc8ec3314c365c21f1fe90cb60cb81990d963ce46a341d1832e13140cc832d03a245fc5bf474b84821e82004c409007a118432b874b00121b4405f41d18996114c1b2837703a20a0c8ab8323172a15a42e5861f0bcd1bf62b48760865b455c1918b950ad20cb420384150dfa32a43b0c61f1ebd1bf62658fb0865b455c1918b950ad2065c0cc86fd1762018c3b08213043e08ac5d48ba51e7230d46a38baf0c1a0cb23b0c063032e06643b08ba51e72351c5d7898981061b147918fff07e11d8603191570ad200d404186c50d861b1c7918f690e9a41b45d78bed177e187c62b8f8d17511bf6262844b17ea1d841f2836506ee0744141819703321bf401781150f8d1bf61b2837703a20a0c1158031032601541fb8989152e31245ef8133010e1bf40ec4c49845600c403190968ec300c41918b9522ae132c26284cf230238bc0318c49046a1d843a286cd0101312603180310ad241ac0418c490d86187c7b4909c989f084c61dc4cb095e114a61ac5970b792fd61918b9504ea2fd43618f69187646043b04bed8c2a11823b0c4cb098a133c7178c3500c631cc1228f451fee2fb43b08c4e98772fd43618f6904ea455c1918b950ad208d461d906b2302312430f909d9eca315c639cf8d1861315e1f28593032e06640e5802f07ee16ea61dc275032e13140cc917f18752fd61918b95213a018c030805f18ae2fd47a28c73046a021a84ec03101012e565dc8b951966328c0cb84c5033242748bf8c42a13b018c20a80310456425e7ff909c9aa718546a9504d81f623d27adc2dd0c8d1e6603087990b1531ee11a8c7a9a8f00c401b8bae927b11c439d491f86ca0db41e849178996116a483c917123e241c159893c923f0ac415c890c922f240448f82bf122d2f3e2c48f7c97173d6c05f472d8e5a162a365c03500622e92191c3230d962e3c2098b8a8d971b2c1914b87970e109c8b04b87971e107c5c346cb885a106c64d432396f608e41918bb50c3a1b2a191c4c50332065c8bf8b7b22d608e42d084cb098a133c7179097209a018402e805f1952315c5e78bf50f42351c191825aa303065c262819922ff3ce422546cb832e06645d8917f0b06018c79c8baf006e1b2c573516b806245aa8bfcba517621e0e0318782a2fb020c0318c0ea2f7132c229432b81560caa842c22d210945e603184028b57172c68e45818b0216aa8bbc1e9050545d60319173845e0212801c1970332400a8b8c4cb0b26114a8b7c7090e8610128b6c56d0862418a03fc6fd00fd45ae11c9154a2d3017c03f5167815602fa3c4c3f10e66020a39bc7890e6e0fc27b1cf6300fd45962769142a00b017c80251638b2e08328b0c42d191545760cb819922b9457e05185b9087945760f781c90a7600ba8adc3a7079945668ac822d044230c28accc43042a318a8abc4c5089d45562c18f7c8e77120c39d8fe6a2a707fc1a782588bbf12b44a545d98bb2177c2a8515187ce126a394c7150e5105a60e681cb0549058e0b18169005d453e2758675031a1364387514d84d60aaa8a5c3e5089113fe1e084ff02d606ea8a4c3c102b206da0dcc4ff02b606e28a3c4ff02b606ea0b3c3c102ce06da8a2cf210a1d450e0d991419e5e143a89fc7b31da60ed488d81b30bd2038c22d4a1389d613b4509513d83fe0aa289dc08d02250bb678882eca273027c08a42ad8c120aa6156836b055144661ce9118a26f03ec2fe82aaa25f1a542fd912ea23b198c88e513595d20cec57f50eba1d643fa899c15f031144c61e1866ca25f0f1c348512d89c63b92895c0d5035144a62ce820aa24f4264089512588d2049a891c3b91e010f561ca835307a9448603c8208a21344243d6511f8bd6446a88ec1610665446e1da84f30d0d446609e81a6a22f15d40f750d58252435288ac3b91d95444e271871b8d321c6a79bc0e31e6d07b62ba81eca223138480f510f81aa3c6a175c63f05d544362fe80fb08b1442e27b8692a2131d4423d5107840a3eba2f0c65b0cc2176e2f085db0aa1441604a8114a2070ea43424741876e1d02880c0fb054943fe1c6863f0cfd0d2e1a583d0a1bf) (q (ReplayFast.packedGroup 6 0x42ac0d850618a0617f40828458a0bb073c7b05035875240d279bd11b1e6e315a82dcc2d185e0a6a825cf0b0df940fe2698ee4a06b1e9c3d89029976e327a78ac1571e293ece03880a6820304047d946918a021a42812c0df0505400e26f86809fff0ec40d94ff7820640a2775c19705a23baa7f0c4df07263f840cf4ff5896606227f0cf0b1dc13ede03d820c9f63190c17e4f8f8a02114a647c5b9191d3e26272844e9f070dc41b182fa9eff04e40174f6585f60bf402981ee9ec30b4401742d387363bac77f82d30aa13d7e3d38ed3036533063308cc09e970a9c1558f1f80f23fe22f0c5f90a020f0c2f086929e330f1c7964ed585a60df2717c3e5087138b629c85350cd9388e3c386fe9b0701d41044d5783d20a1a6a3c50507921a4a660c65b0aa132ce13485cc99470e8c77c4c9f8d820f3264dc4f10365324e0a684f1036117de31e8ffa8beb17d42fb8550991f02942654c8b9742437a2b2c03f0ac9195e20486568eeb19d43ba4799843e1e62643c41922e931ee2b3904a98c7160c83042f184820bc262fc40d1b05316e1d990f6892313a42484c538aae1602627c3c32239310e0199168987713cc8624c39873a436260fc06d207d1e0e1198782832300ec836411d83220472359c1c70d650b360e382cc88830f842204bcb89e62f2a5dfc3af177d1bf61c986fc983713842274c17808641b2602c4db21fd1e76020879c84fb013c13e4c018442355a5f6c3bb1c590a062ba828097d3015c7f04bd7849a42925eac0571f6d2f4e1dd9146979b0a5c88d4bcb876a1a125e4c39309be1bac76b819f21aa3b825e2c1ff1f5d2efe27790b6976f13cc76987b303620c4c3424bb589d6143a5d2d02508952e86069911896f71a9c7944a9789d21364287491786be0a1209ac0ab007204d241fc5030fb303e476c47cd8a1e3d243424491894e12423e2c3bf21511dbe0ac83c1065d1d8615382ab0162433a37ec4df0341149602a90ec899f13940d644cb83c2096a140c04f050207ca262c5710b55116e01b85590edd0dce0308e22865b15d413f81ee83f3065c0cc8bca80e73dfc0fc405b80b601cc5bd432386ae0942039c0730a4a01c47af42a19812305c2058c0e80e73b541968c1f032e066419181d1088a01cc0e5802f0542091c3e240739daa06640c9832303a203841368c1f088a2edc0398407065a06541b98fa9051e13144c48ba086e70c8c0e88ed5183e2edc0cc8377032e0db41528373107e1f2c3e6802e86e701cc2038c1f1daa0c8c0e884450fb10c8e0498073865a0c8c03981d106da01d41bb8071054a132c22d8a9706e6024447a437386e6104c2148c9e89970244478445b80e6074460f86fd08b501ce76a8323183e132c2678bb7088a1d84801807500e201cc24d80030fb22e942c989168fb306640c980e104da0cb44c48bb48ec3307c76a84450ec23304150cc1f0332064c070826d176e0a84191832d174a1f646218c931313159c4c447619daa307c0cc819301c217943b046b98ace010c35c4bb9814e05fc1294761854216ea191c05b16f61d8460f8ed5198207442228bb9064607441968c1f0996114c22a80fb0bfa2edc3ec4bb9832a132c0cc84551ebe041a191c3231936103464547618ec2306a5dbc19303320a040704bb5990e314c7f68bcc8fb3064c0cc80e104da065c5da802f176e15644c487d91b412ede64587d98c3a1f625dac195039614947d4828f098a156c4c48ba1990e1c2c62944c5899613142678e2f18621c2e037870a9313010c5e946b98f3a0b9c35c476180b62f5c21b8b7a8d17010c2b381dc88b7132c038845a8543064c0cc85e301c1016e60f805b0542101c5ea42a1981e016c1968c1f00c60a8401880330ec207446a38ba1176a3fbc5db80870d861b1c7b4874d1fce2f142ca8bed177e1a2c5e44761983e2ee4150d17b17d2307c02d8569065a132c2e5861f0bce1114136828101ae262422a82a100c6323c3b042a1833206541508079020d2626031898918712fbe0128f8e97d3074402d8be90a4a01dc03c8063065a020c3618f6900c61b2c1ff8f6517de12142188c5e97d3016c5ebcc1f17ab1bf48bd4bd387e23c640ee468b89961a2c08184548daf3e0c36b470b8b221c2a5c3c56721411b5e2b3905a80b701f460f805b0dae11145c38c1a97970724027802e8daf306c02d8c1f0dae2ee601b844518111b5e5dc86d719352ee61968bb90d8a45f25dccf2317723d746044bb9888a307a36bc32d22a9016e0e8852500f21b5c02d8ca31772318c5cac0310d95016e19686d703a2016c5ca85831efa1004018873f176a1d345d8c61d08c12e5619681d100b6326c30e8ca31762326c018842d21052dfe2ac83f08ecb16443b2468b8b961a2c310860a8daf1b5c20d841519651b5e651842d193518e678f868086e7316c1498bd2865b307c1098c4f065a2dfc49e81d1179601e419684cb08b6172c627821306e6133c5e58b95047208ac6518bd51886018c2ba893d03a22ee40128017006202ac68e81f103de0bd41368639206a0a3c07486d70da2459a5cac23918f524f6027893c971f15a45c7400d801a053a196c32d16f52dfe5fe8233183524f62ba828103dd0cb649e8c0100ea0cb410981d1172a2dfa49ec32d043a3012196c21302f205fc0b98f4b1ec2072c7fb832d18762e945f48c0f182e) (ReplayFast.packedGroup 6 0x342411c8e6c9ecb190c7b24a458caa2c82492c911124a0ac44a0419d8a1e1da43b58ed30dd6315c0ce897493cb291491089e4a4972da42538b5aa4930a5410c870aa48f428435047cd89d61f32922d0a12487141c350523f89ca1122108c211093145060a19238a147072491f50518f960ac43e34d9b81a200ba674c57521450b461689050835f13b48a081ae923b2454649891c8033006400b8106842f085c674822b1b3505b60c58189027205b24e2c4d709b213544e252418146044a7bfc04d1efd48fe0e58250a47b0da41af8300a4770ce41e64059827e01624c9c38507060e1c4c9406782f205cc033523989da45040d84cc199821a4a91bc13f027204028cad195164148d61688139024d48ce03b807922f53d8677f8f6106f948c62ef894ea45f141c6c4522d8a8214d432151698392073c8b4522b8bc64352914ca25094e2882267c0d5099d45a62a7853d22d1489e27681b2a44b13b41d38f2f8a223cbc0d95223963612b458b52218762459290fc4ed035d46562538b1aa28713b41d391428c630bf43188fb1a32a3ec279bc7b31da609941df8f36a43b474c7c08c92a43703e40dc5219813e044a90bc3c1107d28ae1d483a71455480607c879a9edb2dac7b6920121ae0adc56652019eda48045b55215869a0f62900c2bd154d07b65f481ed1f7611327b6d0b314d914de7b685930a6d400e1c986eb1dae1bf480180b724011f6628183bb0fb1484e7828680978b0b1c5e245798af2191236bc0370dad3cfe79f832897df008c5f78550a423036409d81a6a41f05cc0dd4bef97de00ac08347b984a6094405285ba8d130d540f3809b04a107de1d786550d121ee40fb41a3871613740d1520d8412360c03d818092e706340c78972a30f139409d9186a3bf054c8ef520b829a0c72904c15f00e20622903c341164d47b610d8d26a3af0efc8eb518781b606a218cc3870d010a461488318a12b04048c3802e978b097c1c486dc8eb70efc0ff83b509e62f1484a83308b973c4c2e591ec8e530e643ad431b858e0e8c8e68729063548160f191fca4073ba437943f987f21132011c0290046041a8f4c3bd23d148062e78286a3ff327c5a651fd81ba0a0a8fdc63708d20b6a8fcc1ff077e34d2174c2c705d147de25f8458a3eb07fc1df8f0ea13b0ea484e51c1a3822c328f9c67905b20df28f8ced30f663cda785c69d21ad0d2e1db834a8d1313bc3444c9fa3a63c2c60247bd87261edc3de8ee9193d47be0e481cb04a547b629a860a9e030eec78051eb85aa0cca8f4c39707ad479e3318f468eef10642c88776a1570f0c85551e586c20cca8f1c7c506e22f128f0c5fd22793ba61c98ee8a3bf0b545e251dd82b2404a18ec3af0caa0c745df46b7825604bc35b51db840a0a928ecced318ad475e76987b320d60dc479b51d58b9e1132774c6eb1dae3ba41728ee0a3a70e2c26e8133033d474626f813305d5473e39391cd87460f32784c39309be1bac76b8f089e6f0ed479b4c93875a324a784c6fd1e121a028e5c6eb033d472602b9026a38f15ac3225057809e415a8e2c04f009a0be28e1cb0d16de470632a8b5ea327464c39251bf8b72096a8dec02b003e03828ddc4f3076a06c25dbc3b5176d315e1da8c56a373469402482f8a36f04f484691189f1f18247c751b58bfa11628d9c7a71dc1041628281052363182422c50d38c76434a8d7c56f0ad60bfa867c4fb219d46b62f480e3055146ae2b885e6a13b427434351a9839a072c15351a789fa1a4a861d11b076a13cc86151a585f246540f746898caa1a228d1c5690b7a14fe29f85e6a33f1ecc8cf91a18bd2446a8cfc675075a063c76987b318ae0c5407186e504ba0aaa8bad17500f60a9218ac3af09e62f2c18a81b09dab19e476a5175a2ea0aaa8ceccf119ce086c6724f579eae190a8cdc19309ca3bc2846d195211a0be28ccc7a70d01465e07185e91f0941ae27983b51da61ecc835519585f215e417e427384e61b728c9c7b3179546161de9184a323165c7994fb580a23ed21eac3bd0d2e0f528c7c5010bf21162773cee71dc146362818ede8d5b1ab4042518b87763b2a8c2c6970d211dbe3b7918519d145862c99160a3133bdc1e6518782ae385a8bac6071ff20a92883c15d220d0bbe1cd82ef22e9425632581432129461611c821f1c91460e0808e16a3030e4c774517f8bc618a22e6c5db0b9a15428bec69d07b141b61da84f320da446a7a5c5fd0d393b463048f470b3a3d2a69ac3b51da1340e68182211a6945ee167832ea2eb09ec1be51718f4e1ecc5df516b970a08dc5cb51698c860bea8b0c5950d2502ce0598fa90511457627d8452a2b31654334515789e20ed45df814d20d9085e10b822f0446366210bcce7042e33923b7c76f044a088c678476f9b6a08ec673420d82b208343b751558252061a852c5030376429476c420d866616741068079036d447632586889da309941528f0f01c617a47688c56a1ff01d414650f785560a942cd90df80ea3fe23dac0750f693b46768911a9e630f1479850d9a1ca44847c250d581be3e22867c4c709354316168811f05f142de1c3867ea157198c34950a98cde30ba798c5fd1e6142960a881009a8f178c1434605878e1814153859d1a8d1a462fc8690a14314042fc8452a13b327c3de509782be127a84acbcb20db3b440d8506b9796)))) (q (q (ReplayFast.packedGroup 6 0x16cc2c982a7094601ac6428c6d17f63354187867080d701ac1b78375065e21bc2028ab586f20dbc1538c59198e32aa202c37906de0a9c33b840517e231a4189848b156e2c2c2f58b08880b022418887090e8610143388bf890df0de41b782a706ea0cbc6288bf318ea320418b848b15691d8e0e4837506de0cbc20182590ade402c33d867918ee154412c837506de0cbc3b1886f206241fc5cf8caf081e326283fc87b06220c5c5f95031970631642078c548ec70dd41b7832f0426101c2dc8763112a31bc66c889d862221ea44ac36706de19dc1e8869e8ec731445f98c750ec63212437c4c9099a128c1ba836f065e19dc4378895113a19546428c6d061e2fea5c4cb89172632842078c90971340c45c48419191140c620584251719402e33c867722b12ad614a8ab4983330642148c14998f0c44338c295156d100e2018671198e3d0e7a18413083e32227a1cc9d081a3232663c40720f5320e2098cb098e3155c65d4671849a3072201c24d08063294201824d18e208fc6c28c64880708fc8188c711906331c7a18f6904261c142c581fb060a19e433b84030ce216647c68caa880711fc2018c109e8731c41248f431b0a31d27a1c21318e21c147b480891f1a32ba663c23f1805320e11f8c1100de300a638c77d049208fc126821318e2307263bc67b0cf207241f2857b0aa131c67a18c83206231c41478cc70e163224573861d193931c68058c7518e215646318c76a063160c2c28c58a01719ec33b900b0b3241fc305500b998e402c64c8caf0ab2318c65e500b8622423c2ac8fe91911331e62c926b18a9320e33d867903920f942bd85510afa166464185ad0c3a3172641cc83198e16b430e8cbd20163272663c5ad0c3a31da641d27300de331c63c8c851faa314c6414cc7a06249d46588cc70c3a1de293acfd519ae1de430e8cbaa4e732848188fd519593d0e7a19089197149c62ac8557192d49be03a8243014d01ce110806f00e549b613b81dca4d715642068fb8a4d30e640d3440580da122c20243f18812157c200800107e101ce2c28072a4cf467411982271b3149965da8f4d2399498e2708fbea4c317ac3ba525f8722174431c524589da135c7974cc1877e3302395c7270e56415e3758ed70e463aae3578ee09d3713e41dd81ba9d1f0bd482b4e7b9d1e3a6473d841d1d353a3e9228e8f08123aaa922c4112489497606a844ca4af0c143828ff09f1700c47c5525180c23e2e10f80828ecf16447c54737807a1cdc3b3524d883a104473d52459d0e102c74c51f39b4239ac6b6c2e71ad9477e2538a969e4313b42888f4917951436790850ca3ab02dc8ea51dda3023e040d851a9877a1a728c4c3970e814426602863f221144fe03c9162836b0ed40da50d587661f32856c34d23b9321e01a8c8686ef0d3c8ef436586ee016c2e78365051140ee27990ac8ec346a43b0500f89e644fa528c14314a13d961ee900e8c73135c31c45cd870a1732767c19723e529662758a32944f130c22449d989d62764287496385f641dc17c48df89ae13643fd416d871e0682059c16d0c46428428388df01660d5412c909921021a824aac2fd123b0d7c19940b3a142141c92b816d016618848508507123a1a8406b9000923b237c05980ef01ea428428386a1072a3b2c08a8369238a423409c9169005e153429d8f6491bf044c059416da142141c0b686a091b3072c81d48d195fe195459d45cda3120682168c13905a105b605983530fb2420408980f50b9a45740b645cd81660454283915d096e173431284450879173631384311f4211220cec4eb09da13a451340b3833a02cc139c29f1dc906760598fd92142141c3508a590bfa18842e684a5033a42841ca83532102255c46f88d112aa063426c8673072623a428787690ed63b4c37588d91792247437e890f058a0ec4139495789d613b447648df92c623444aa83930d021ebc391850f152e13ac4ab48d98dd61bf405b839b05120dc45e448d797921bf41b88ece91a3236446f88d722ae23427b5c3a71ed53d5e85185c09a1313ec24d45cda4ba06740598f57248a0e543a0843f1fb206240b6807b0ede09642e68d089eaf02cc31184569a13342447d4a61846608647284a598166115a2e6c5cd14b2129c52d45cd895a12ac53042698aa209a42e649e5871e067a4ecd0e10ed1132e1b4835f05f50db60308778833b140c05990a10a0e3b641dd86a081670db41cd89d90bfa188c31080e32142491486a89c506a6132c3d0876f07a240041dd80b7016601dc0c08189025212944f284eb0339260610a822b19f911460e4925086db49744ec84510bfa188c31080e3214249141ca908107a242641b4836d077609643b78019234a04a47ab89c51302129421f924c9eaf48fc2728be905f615dc7ab525d86a6491292dc3a90ee94966264845291bb135c26c88dc92c7135c4aac8eb12aa24e48ab8962a4af0d4c350516b9f42452a63ed16b046a08e463e525587ce15342a186690931494e1c281a0a4a30734142524fa0f61132736c5cf00b50b4623482d093b3428428386a11cda493a4c0c9e509d6143c3b4876b1da61bac4c08c57033e0e3c4ec524f938a038c76583a10776493c8b288e8a49f457491749819302315c4b2524d8bbe23da910c3b522c939b67d08ee49a5f11ac7d84d099a1208d411b8d2e9a13) (q (ReplayFast.packedGroup 6 0x31dc2cc849907a601ac1f28679039217d424b457d899216d42bd80831ee2133424c83d3020e01ac5f4867908e6190c2be455597c22f8c5f3855517b515f66568cd319ae31ac2aac5e30c3a120c1108a66892f18745318b4904421adc62c43d3810616d43cb84351839020e608867b0b6a0f9433c857b0e3216d463b8083092e0f4c30a8b970b262e6a24bc083020e125c035861d0c2a15546688c69106a24f45ca86168aab16d463b849700d6164c6648c65127a2e545dd436d8a0e1a72041c4970b6a31dc0418555020e15f4035858f0b2616646648c65127a087c1b68f7c8b1f018c2da8c770afa125c2c78c690802354c39f458f820e16d42bd806b17d2125c33d86790392087c7108cd1199616c42f18a5c8aab1d9c5cb4083892e15540418b831736088471040838b4216d463b859f020e01ac24b867700c608e42cd858f010600c430b893d0e89163e36192570b1d185e7108bc08b37041c0358c6718d224f436f8baa8aab168408385b518ee01ac24b85990aaa018c11c859b18ce24f41b690828b3716d40318c770b32041c30b8063092e166c92846178b4216d42bd849700d600cc1b6893d1c162f8c3bc82f318fd166e24b8f9086db16d42bd849700d600c458482f306d915562da8c770b3201ac8e4849717062e7c110806f0ef22e1417a8b9d1b0e314a083c5b518ee15f424b84c90f2a22540838b970c2e15545c684530b362e0c1109040820f01ac2da8be90b9e0de41b3828924b216d463b806b2392015c1f284c906ea13340e484550c0e01c408480b1020e3ce491b8f15024d22562da876718ed0db65dd8bab178e0db45d64835843e31a23cac79500fa16d463b8767087e1e5a3cac7950c2e16d40358239106a2fa42e7837906ce0a2406b88f88f2b01ac2da883518ee49642cc859b0f2e10c43ca84970cee32946328ccf0c36087c5398a670caa3fa241ac5b524b215ec1f28679039217d23cbd07b0b691e562da84b320f51e161108c028ee701a481647678b2649623b1c62324b116c62d88a708e33347492c45b18b621c623a2ce2119a11c6641a855087e31dfc3be8f231ed20fc2366cc03044a301a35bc48318d917de031902a864b19e433b859d064a19a2179c05305e5125e203907b092e30442eacb7d081e302a2dac06b0986112c49e84488af33ddc2bc8b90892f125c299c0711f55125e024806b0a660f9429d854303e2101c1b383750baa3d0c24b8fcb194a32542048cb48a6701ac1b383750b6a17dc29991c88b6b01ac2038049014e16d4013836706ea07242ea817b02fe19c487a908d03d519c6261844a8b6b01241ba84cd039200bc2da85f7880e01ac02480a706f20d9c2ea8be92196170c2fb8671193a105c65a46718852104465245f79942320c66145d58baa17dc6508409196117de20e840b193917566448c8d082232422dac17502f6049a299cfd5092d003e3ca87970ee61b4c00780be892f05ec0bf82fc88071adc2994327a092021a035c06b18210c463c285f70ba901ae2018b7d062201ac1208c1c810b406404243118836160c031821308021d14366808683f719e433b859d0ccd01ae601821308060c440fd84970efa1c142da83051ed201ac5c98b8d0cee01bc20b8fe70ece401c5cf406b8622100c0fd806b0426125c3be8705064e2e7c7e9817716f116d67f88b8c864f16d418283271f822de22dac6790cee3c1c5c690451735125e0fd840300d60c442c2821307a6169c2ab8497173912865c8842917250f4e30e8b9083f70c440fd83d30836018425043d383f61c143be83110b0a01ac109867907a616d4638842d211116d664e842d212507ee18881fb085a15e620d8c9c83f701ac33c83d3062207ec2bc85b503f61df46c28c888b6b0c440fd85790efe3c8c01b8b7e8af349c4109908e892f19e41e941fb862201ac1258213092e01842c5858503f60c1433b857919aa32ac043858f8d863da480387668af331dc325859e892f0c44109806100d6125c7c88086892f31dc2cc8c010cf22f446578fd317ee125c19b878118a60f4c656449780ee01847c58083176600cc058909f17c10f4e17a8578862301ac1258c1c80d72c2c60e8719180e01ac1b384c906de0dd426683110b6616542da85930662125c3388499112a0f4c2c7867906ce0dd40b88fb08ce3225433b8aff168e2cec32a8cd88b1f44d458b449786ea0dbc1988497156a32ba24bc415112a32fa188c1c90ade1c64603806b080619ec33c836f06ea31dc2a883111912316401b84971712163c198889d195d163e33c867717e1125e10986790cee125c62c8061195e3f0c2c743118622103c5d1867106ea0dbc198889d0ec622546374671842631b444c85b90ce2388466a4ba38cf219dc24bc66702c219a2188c2130cf219dc62a859106223264333866908fe125c1828b891fe23f8c8bc43118622315238ccb0b180e01ac20181c9172e15bc5d18c770e312e8e5c1837906de0dd42ca859306622e7c1538cc717351c665c68b830cf619e433b855117462e7c38c8b8917e3125c33347198b2201bc10986790cee199c38c866897472e0c188c36f06ea192c188833110f52c2e20185a104b12c260188033174521be01880828ec716e444c46718cf619dc305828f0e1510167b4902c80d70dd41b7832f0806084c1bc84c9099a096480587630afa) (ReplayFast.packedGroup 6 0xecc2fe8850901b0e1c1c8883c8fe30a7c85085e90ffe1fec3f784eb09ae0e442fe86810fe21e9c1d990e0852b203414a889a961702dc088489b89321f92406c4d9053e187c31090a10bd20f9414a88cf103a0ed44ec84a5249a38bc44d429f853e2ad433b8b0a89eb0e5c85f429f8a861524305880d0bd21f840de84a507ca03ec14f8455089613d406a88b3119220643fc83b509b227625c2c06b05092e0e050811296ff0f947438e99081a3aca59ccb390fd92df634e90ba96f30e3c13c81a09693233c0b587fe94b701ac1bc83670509203e2a4853b07ca46f42f3844c901b022444c84398a8614ec1f2843b087216f405187e08e5b296c1f28dcd0e5a3772402c80f101a201425384652211143628691d2967305ac40e4b3587ca187c91f4b0b8a02466a533c3c714cd2c267a683cc956b1fe40b588c28ea709342e0447ba3a61d4c23d4a7387ca139406a844a94cf17ec15546d9868a1b623c9c3950f2529761e4914692531394895489d881e33c244ac35307b11f56050818a8f3f3bdc0cf4793859e0d1417e476783c20bfa180c30102fa0bea383cf23182d1b6e67b82191b791a2e0a1864b093d185e3b58ed71809145e27591028a173d24285447587ca1f52208c0891131102e3c986db01d1077e2b0926c811302240ef840b083a37720efc3e5011237342088dca811311d41f287670426377c30b82470112392c44a8e7b0c1a185c31186250a2e408c745408987ca377c30b84070a8614ec2dd8ddf0812022475184750ece0f9430b82471c9e01bc126879f0086159c127889d0426153430f85170b161c1c381906f03be3a9c16e91c68113377c23a876707ca185c12384091c9e01bc127889d049a1e7c10984070a86153434586fb0e0a162c7f880891d4a0c1475488210bf219a244ece5f0812399a345c2770d15225644e88951bf522766ef83e50e3120d620f8e908ecf377c20385430a7617043b3479f87ca1e7c6d04797872e40723b3c3e50c2d1c662068dce8c2f185c73e840d1d41185e20984091d11145e75284091d1911d630b83e508ea344468d84091a4911d61f28475082a108473a447587ca39f42078e9087a713848a542a189ea13420b5c3e502d611d438c83d30a2e0a8460784090f2d0f4e608840d08120f4c60e45178ece1c641f388350a2e14642684835906a0f4c24247678e3237ac44e840b0f2e380238cc76707ca302c6ed8dcb1812104438c8dce88eb0f9414a8dcd02d60a541e984750e5b10346f7447582d60a541e98de1084622cc25c876b08ea229a1e9cddd1bf21d9c20784070a8614ec2e085bb1c2a084c3128df319de37c4127824d048e157c6e08da11b62010c037872d07a50a560b584070a8614ec52d82950b8120d620e84091bbd0a560b58a5b113a0f94494860d0c46189414a84210812378c6768de50abe093c1268dbf1672010c13b883507a50a561098a5b07ca372c6ea8dd3082a16242e38ceb048e36bc03782952042162a52dc3e514b6372c2098dd094b7102420f8de0925322540b5489d87ca376c2048dea912b101c410c5430a7616ea30bc61707ca208241ace23201120864108d0d0822343a410c41d0816346230bc4250c2d142627883a7036111c60e281c70db905ae28488b302d611c43cbcc13182a1c646fc44718f2e05ac2388dec8fab028421d45098f2e05ac28484b908e311c4453450987ca14223cbc16b0ecd1e561f2915e8ef304a48c0476787ca37320b5c16b11311c6628c85171de1126628180f908a905ae24c876b0e3205ac25284df1166143c27384ed1032115407c87e082d71c640b5474587520f320b5c16b11651c66270871889330f9424c416b87ca05ac3a285098ed612663758ed70dfa4754624416b89ce13b42758767093242848a8925502d6208224cc4e70ece142427583e5087210ec2a1853b0932028c2de449987ce12642a687e90cc645747cf8e008ecf13a427684e7101e115407c87d48e8b1d1445391df115d1d1626f850f07ca10ec29d854d0e3212fc8a88643114e0f940b785b088eb1bac76b918108ea3b8239dc63b02523f8238cc3e52296112c2e780b70d6f412c624447188de11c47f0461787ca10ac20c8e728c2340cc5f7432186423ff22c7c05f0b1d16d6031803518e5166e2ad85a88b1f00d48b9457d8722174426b8680890b163c6fd8ded0826377a239c10902e605fc0508179206e011424f857d090a000c2418a5b166608b46b2847308e2380c76e8dd08907120c6bc84871bd1121681b849f00ea05e4035907b127a07e413e83db041e189c2d88b351666166c2418de10c223792241c485090636022d8c59f1aba11bc6b3459f88e611c46eb457d893e15f46ef8da31ac637fc6be907b07b6122c6e789291bf9166e6bd8ddd1bda37dc036873a8b1f163c6f784171bb9163e21484111bc115f66ef8d491bda37ec2be84131fbe1dca2becdfb1bbe15562ad822d18c5125e5368b6b0b462cf21e9c27704520772035c06b1829041e06b811081070e4c77c8c4880d716d42bd83e50cf619e438c92590b6a15ec0418f7107a6041c0358be9092e331463085e30c3a08845384497899216d42bd80831ee2133463b859909320f4c083806b17d20dbc33b8375092e15f42aa82f3066218743668a7114d2294c53b85e30caa382a24bc4c90b6a15ec0418f71099a))) (q (q (ReplayFast.packedGroup 6 0x41dc2bb82f90c8901ce0c8873310dd019e250842d085e32c2000c0670002012c876801f00ce000402585d5098612140e08073048649bc239844e838313241b7920e80e712142ea80670db20c941bc836f0cee070414782a7054a17a4071860b0b9609dc6648ca718ce156c30e807283831214299806700020c94264867708a611542f480e303820dcc305ca9b218627a2299c5330001166e116821518c912162ea800102fe12120e0c4c906de0424305400180ce1754617806b0c2218840008da11ab231143388b8080031b5c2bc822d0b361dfc3be87031ed207040008035205a2e322cdc22d0dbe32dc64e86190b06166a36fc22d21111b5e65a8cc9172e32942b0822b0b6b10542da4621864a19ec2b985e70c424962308c32500d619ec3088573088a179c30686210dae36846228b81187a2e9c62582390dbd1b5e13a8bbb16ee1e0c5d9461180d6172c30886d7188e332465386db8c3a1e0a36bc61100d609dc30d8c450ce330f40318d548c2301ac5c082771731172e3f68cb686e701ac1b98611188d0dce13b827517790c96035837906ce0a0c222877480cf175460e8a27185e01ac36b8da1191a08b40338cb90afe184c7a187e880cf32340358da10cf619dc31080671722109c338826d0b9646ac1478cbb182e1cc479187050efe0dcc1924671884e01ac4c48da0864b314c19240678ce2019c29e8f1304da3d0c4c440678a663eac00f804506ea133405880668daf289c60586d70db301ac5ff46d7985e107c30e8b430c3a107c3108c210afe1fa2305d20f1f510c9665e832518b9175600f8c2f0cf619e426185d50396165c1228551171e182a308c279174d182e2b684488bab30bc2d58763049e084c608867b099219dc2298e150b2615b430585d5051e1c2c60145ab8ec6170a292c5350ccd10460908ef306be06aa202c4e301aa24a422785250895022604482848333007c1df8265059e0a6c775819906ca4714017923323b50f9e1de91a686b70dc41b182f8868b015c5f49053204d07e633b869e83a3007c0628d9a835f007c0668f9c82d7007c2ba85aa8113007c0fc81d0805b00b4678821f1b6900b611c822119cd007e308802d214222ec00f82b910b1007e36c802d2142007c5bd402d880a00b42528410805b05ac1a2802d0c9606bc044861111920ea436c88b307ce229c26a923902860d6c772416b835e022430886d9116605ac46f9143088f038c7c24345835e0d14464402d8c9600b446486d91166184443d88a710d213541c0833b24c900b604483e702c200b21a2c3451875022620286d9113212dc04444058fc205ac22b80e30c221b644598405088e450c0d7468d859a1b92345c0f7229106be0d788188c8713645da8f4d0871184600f888a8a9b3b4c3d985150d16440a2a4d1430a870a5c4ec450b88ba142c62d453b89ee1a32223ca7311bd10e61c2874487cb08bc36b401f803e1bb455a4141876e05021e9c4eb18b50eee1d99260875f0ee4787434581c605ac22b430181a60a0a0d7c16b206505061a29066805b13ec251402b8db636b2012c7a5045208b410a8e48803f150c29d802d004a007c2a683e50056111c2038439221e028421d84a50966152485087950c86199c0f7811301c606bc0a083bb11b242b41e98301118621a431f88a6860305ac72d8ec31d3e390c9248d38835f0e541d7830082831b6445988df005a007c0a08611069a06040a181ae8c230f4c5a48c3b103115260b585490a761cb221cc44702d615242a1853b0a9a0f943e4880f09ca0e640d5843902f610f42de91230c211f260b583e50f9246f46ad47c98db222cc42383e509ca0e6491f8ee50356428409485cf02d6230c46484d707221a048ae903308ae1e9c40280e323b10eee07b9241077605ac2a180f705562514154836321160f42396c5e722d518463088456888f226422388210e59111e0b5844722d506be0d78b38888f1f943e488990112129436c88b3214205ac41e8447119e1fec24c84d908ae20740719220888f1f242e786d91166135c3f787af0e46226402d8089094a1fe42238ef109ce143a424c3b723ca1d0241ec16b07ca356a3f7c68118920e443f747e58f9205ac00f83e5005603846ad47c98ff2466c27383e5247e173c53988990112129436c88b30f921f941c884d7101b1aec340480387321d0239bc55f0e6d1ffe05081148ff305ac92c47ed80d609dc6d0477586f22e1236cc16b0a410f4e43d88c90caa22ba14fc9811b4105ae0b588b309c20a7c1e986211f7d11d631183d6880b129423a43af86d23b2a1adc4bf09450a561ca86d882d70a5414f860d07ca05ac59a84e5247e112c3108e871d323acc5bf85830ab21fa46d08405127905ae14a829f214217a41f28b4909d61fe426c816b0eea14441ad83b5075e1dac59c887d0dd6068405b844b097e3b7a202c21315ce38d43be800108091fa62ac8043045a38d214ac3e5052a48fc55a472981c6430a14ac729052a0a7c2f185cf214217a43f68a730fd21f943ff87b71dae135c34083910f911ffe275829f0bd2446c34383b30bfa200a3f6c7ff0ff61fbc3f684d707221fc6909911a8e53126414f85cf0bc60a543f886210e5220f43f284d7101a1a0241ec29f0b9e178c14a87f10c421ca485087a70f6620f442488910562418442f483d853e17a427586870752) (ReplayFast.packedGroup 6 0x207441947e991562efc43b47e589ee44ba3e3c7251da61ecc2cd46cd8bfa1b323d4c1cb069245ec1af91688f0b1894226447587460e9423a83231099179e26b90b68b973b9c1e6459b98ae46b488d458589da13641e685cd0e4a02dc76981b301c6043a23ac3a70746201a1a8c5fb054d0c8e0e581cd078a212a157c5bb04a909e63e887c7057e1f5a00ec01d04f20ee442a8833055e211213cc7dd013e0c8a10bc25f0f51007600e82170a7a153c322884506ce0f5c33b82790d3a18343f68001080e152c0e581c9189a31ac13a82771786334c1928445199a325c2c287e884f300741b383d7108a085c29e801d0a961a6c2f3835104f222f430d85ca86a314f42a786450fda334a13cc5d1116d085e76682170a8a14f42de801d106621141b381cb039a0abc42a8475054d085e13c8217003909e61a891ee842f20cc014c1cb03921e142cd8c44803b085c42c885f07320e541e788450fca0d5c3f6853d0a9e19142e78545003a0724014827901c202842e0862d10d21744418883b10c521a643588371077074c41d485f908a1f940e681cf06fa072413b8bfc90b3085c1e883990fca21640e481cb004a084c2a28f970a7a17042e7801d00520284070844c90b320cc40e87dc84f309e413b8d44842f1f9410b81c9108a09dc6d647fb84ee36a210bc7e5039a073c10b837d03921fec5fe4217879e21640e481cb042d21661e790a31065212e07b82a48fcb016c3f28efe9077072c0e48e3d044238723f2c3950fca21942a282130a7a07240e58f670b7a073442281d31b4e187c15782a710a91f9641d883307320e541ab854b039600740e6854f039200a48f783d90fca471c19280e1021237146d38db71c120a946a582e30526212a41dc8330647072c0e483228fcb152c1ec83250a9e072469f8dc51b4e1f948e3883b05c63822428c1cd039e0e5c2288e6d06f9211e933919d1b6a08646d2431d82860c7241ec33b103120860e581cf1f9d207604f90a29033400c8e7480f874e0ea440f480d858e4742402c14323751fee13b88448ff315140e5854f039e0cbc19a83c30ccd1fbe8288293109d1fb645f88650c7e228a3f2c27904ea369a3f0c35f065d05ae1df82650556064c1cf837d05aa0b5c0b580c701b200ba0f1c09b03c609423e6c5fb0d251dd60ff8f3c898b0b3c0cc867900d61dd426282fa8f932fd40d847a58ce6136c38747a389f214723cfc0f91c2d06de1e280f7036d1e5686784570f07050c2f4906c8ef718247d147458732138c67d874503551d8e27486708ec33b2421c47459d3601345f6416b84ca05aa399c2651e5a05ae152894902d60a0a396c4f70d320ef4347440b881617ba371c6091e311b7e1c2879f08711b6607d92188c070ea43e6447b89ba04cc23d45ff8c0617fc12b427f84f609fc1be46d7813a024c017458b843e162a2d2c5830ab210342d2404d8162013400f41ad9db20d7c0d646cd84ca245c78742cd8b26250a08dc11b06120b34371814e8ce313542874135a30204d437e462189e61882337c6e90f4e19ba320c4df0b9a1904041466f8dfa3124320c0b70b9e306a310c3b51da61ecc62b868701c617a43d1451d89c21472308c15302ba0742305c415010d007e00f8eda8beb007c6604269803e09a22f0c01f20b9176e00f92368bb3007c7b045d5803e3dfa2d9c01f212916ae00f8f148b43007c8c14581803e17d22bcc01f214915de00f8ff68203007c08042d3803e0b4a2b8c01f0bc1154600f8760898b007c26244c9803e176a0b1c01f02c5115600f85d8834b007c0d243f3803e43d21bac01f19150c9e00f8f9885cf007c68e4257803e1542017c01f005d07ee2108c16801f003c320405380a63f720fcc61d064d019e65483f28003115400081f903f61b342d0806b00ce095c52f425389ae13ac4064067800207e40fd86cd00ce1684035867906ce130c1ba825302f60be452482e71faa19142b8844888ab15dc0fc41fb83f207ec2bc81fb03f21684000806b04b631f452f41fb985e000403381f900d60d9c264836f09860dd42bb83d10cde05ec17c81ab096205d40fd81bb17d60ccc80d84548aef30442098c1488e711940e0c4db2211019e033800100d619e41b383750382000423944a1851a0ccc1044473894201ac1ba836705f62ba42398bfe80cf12840fc800100d6019c6208c79192208c42bb877f211232c22bbc06b1882010c7918f5d1961019e250806703f2000436c8c0b180e156c33c84c90cee13341188fdb0aee16ac22d858100863c8c7ae8c9c8b572e345ce8f5b18f515de2bb8c108b031dfc2c0877b195d15de11887391fb6156c2c18c7b1f720b743be8f690ebe15dc3238be48aef05bc5f544a1983207e2033c1f90942019c0fc85a1000201ac25082570d9a297a299cf05179512860fc8c1906de000403581f90b42094c3668375094205bc1978a4f17d6300c1878c0689430004035836706ea0be4524864705cd121619d91cc88e711cc60341f9983a07e46178001090a15b42b48a26890b007c035867b0cf212142a88597094209442e144a18b6616aa242c5451ead07e660e8fc7185e00041b7836707a207e43128a2688e70b8c61142e780d60b9c61b8c4d05ca2f62173cf7505c60b9c5ee43258ad20c9222aca1b12da27fc1bccc9f14290dce2cb824721bd0c9631285e68383)) (q (ReplayFast.packedGroup 6 0x44c67a8c271bfe16946d5818300ae0bc2200cc27080e10d42188cf51bfe00cc3658dbb01021b1436187031ed210041ff85230906166e03d8f450b36371c6d5822920b1158605384568a27091c83141d9882a3df2053cd69014e01dc03880791b0233d46f48dbb007636ac019821f175e144a053c0a71b560764289cdff086241ea19bc17f1b8d07666f480a71b56076467a8c270b3636ec10f8d690066018420c8fea83b310d483d40a79bee35a401d8dbb007e15b40538dff0862404467a822b22da09146e382e107f601446a1827503b21bfc38086d3066e3d8a053c03b1b76158428985a519ea091c02580a68b4b129403e822b085623d4122818a8a2712946b4803f080e10d467a8de904562f3c70687a1048a144a2b0d01119ea045411584451c1637a42b082770b6900ee01d8de8898b42140ef8d43088a382a1f8c4211bed00ee01d83f119ea10546fb43f180760fc46ec8495881237da1f8c03b080e3f1c1f8403b892a33d401d8df6892b00d436543f19c0a0fc470284131bed0fc62ad82150d5500ee10a803b0e963812127cd8718c500ee10a8fed1a9e01c401d8d431b0a042437d8731182e376421a84451e82382c127856103be09dc6e3803f03b635a417190771c2100ee10a8e211c1a20946ec8435208600ec2c981df205e382c708861f0be50f9624a854485cf0fc42d242d782de35a2039c07307ca350c0268d68854b10c421b8dd919ea157c01b80630f1108161a6866a82d7065c1f9836482d345241df816904ca0a9410282d705ce035c1b2837d072e1f1452b82650f8a19ec53a90fd077e05a413282a5040a0b9c0b587c512fe0efc0b48265054a3cb4262820505ae17a43e28a77074e0c14836911b20d61eec3de86e90e4a1bdc414882d0dfa460421c8c570156045c01c834300ca1ac233dc2650f8a2782320d1c908990b9e52d867b077e3cb413282a50cf2179417342d7877e0d8416a82d707e61cca262c39b0989172e0a1906c86031bcc7698ed70ed20c6430d8510847708ec843427f87020c02035c06b04fd014e03580528b3701ac83c42f180d60bc22c5c06b1fb91516030858a88f70f1c3e6447588261dca0dac4f303691146035904e86371774659430186760c6a177c3c71da10a9e0fa8a5084d31604134422f80d60bba0e7c22f170d073627d91b482972c2428740df81ae351a014c84500520e5c0e681c90506037c45f81cd03920e5c14180b708a2173c35b87f4805321140e48029050e035c3ee40298052211444385e302961f2c15c87d6829707240e6830110961fd41cd886502960ae415a88bd0fd61b320a5c1c9039a0c043fa885310b60b043f58827109a0d3c3fc40298296221c1478845039a07243f4839714b600041418407088a00a40e581c9039e1c2c619898918a9073e61e89891911052e42281cb03920a9c2a2832308ea052c1a8880f039e0ce440e8837100211ec41c86410f7a166a0e7c3850392073418083cd0e4e400c0e744758392073418087f48297151419182a7039607340a58475077e440223ac475067220ea23ac475070a07240e68301039f20dc04f86910b0a206a0a5c385039207342a2830106460a9c0e590031096052c379872706be0e6c152886501c61fac36681cf08ea208a0e7c3230396073c2e5881d1f5e20044178143243d172e19c915b0b951b364188873069e1ff22a2c2a703921f0436687f5070a1f8c2a2833910321f0c1a787ce8a8b151429e81cb03921ee43e147fd8a8a14f40e581c90f7220c23f5c38510791b360e581c90bc61b323e3c35522d11f060e681c9073e4092394c4e321a10a9e0e682c10e521f5c1a887e30fce0e1c1538f310f811ca60e681c906021ca41c287f48e5307240e6830106460b0439487eb10260d4440d814b101e207c80188110f6e1c9c27591030cce0f34325880706722082394c1c9039a0c0487e82a703921ca43fe915b0e4e400c4654301873e0c02394c1cb03920cfc10e8229068221fc6198c31053621b2153c2c103960724153872906be0efc19c833f043a08a4228802510e6189470f47298f8e456a153c1cb039a0a9c15285e90e5121665e68c5690a30ef47cd484b839a072406b8282905700ec5c581dc9047201c9138870902b0b1c90542af8a8a14f40e581c9013e12d415747f98a8a14f48f790a3014616ea1a8c1cb039a0d423f4c3b910a11efe1d483a510b91ea60a588868eeb05cc0bf849c8d23052c45a4351878e0d42014c3970426072c1d783b908a2214425780288ccf0e4c19f83cc8a1312ac54b414b82960be627090d0834702dc0d1414b917e052c3fa82f90d2a1422320d0030de514262a2854f1f7a44c434842f985f214222e5c5450a7a072c0e482c110020d3c3dc45098c820e9c1d18815218e21da17cc339115622dc15f884505f22194774833b0de621dc86387f9102a050c284447b9056208c17cc39b05f1100e232847a85f70d1c3ba42f9839e07240dfc2fb0e760be20a5c7f50a8a153c33387e9118a0ea445584ef109613bc45f84df0f7e0ea41c281bf218e20548ad87c90106172c36f85cd0e4a050c0a5855d1da61ecc3d481b31796446c43280ab0ca219342e38402909722fc0e581cf06720cd4198814306be0f048b4881510ca480c0d847e98fea231442584390e4a1ecc3f4484b867221dc3ee833f1077) (ReplayFast.packedGroup 6 0x15603085670432019a029c0331b8e00246dd9071080101162578e0a807700246dd821f1c1a00cc6e380091b76018401d8dab20e235a41f2902a806f00cc6e38dff001236ec6f48037007636ac2b7824b043e15147068593095e17041528e0a806f37a400490151b7500ce0198de9001236ec11180610062376401b8f7b0012158201dc00908e900ce01883f11bb100260188dd90012091c67a83f10062376400482411b5600cc38386c4806700cc6b480311bb200241238cf5006e09146e382411b56084c0e5907d0b1e353c6c0804d104a350a019c0311bb200241238cf5048a371c1208dab1bee10840e74009801233d40188dd9006635a40208df7084200ec6e38235008a1e842188e0c808b37dc004803b1b8e33d40198d690062376421081cf1b5615bc6138d4f00ba06041788de9186a013c30686571a8500ee0048cf51e8a360402f80311bb210840198d69008202043628f230f3a384401d8d431d1e07ec6d5403b806237640c88dab05ea191a004c0311bb200cc6b48041184e11446d5803b0012353c6a18df700623764055856704ea459c41586d304521cd46e3819102fe10746ff40098076350c61384511b561e847068df704ea00c46ec8615001237a201dc0311bb2309c2288dab0ace01d48b1859721be0efc18280331ad2011401d87a1053204242a889131bd2101c21b81531bfe360403680548077353c6fb80531bd2360403280311bb2309c2288dab0ace165c86f8305006635a420480551bfe05fc01d405589063d9201dcc2708a236ac0198d690b2e371c0c2803b086e3f2c70840538062376461384511b5600cc6b48f451b8e37a420481751bfe08a439c403b8062376420482290d7100ce019803b19ea05ec6ff816f090500ee6fb80311bb200dc210803b1b02017c0298dab05ee38442b180550101014e1158df70076360402f80311bb2159c21080370f1100ee6f48c2700f6014c6d58f451b8e08d40188dd91bee108403e81cb00c601cc6a7803b02e210ea019c0330a2637dc0188dd9006641c46d5856700863d146c0805f084208ac3c440559c521b1201dcdf701c600c46ec842100fa0212019c0311bb2371c0198cf5007601546fb8421046a021608988f480ab00ec0198cf51b8e44fc11a8df700623764210904c807737a46e3803319ea08d42038cf500c600c46ec8037010900ce0b7807522c60a3c2cb90df077e309c2288dab008e371c0e580311bb2360482a833305aa00bc0548033080e37a4036803b1a9e02c46a18229104900ee80b83fe8067011c0e580750b2e437c16a802f06e2458c1df8c271856244c0d290f2806300c467a80551c0a00cc8088dba806700cc02a8e051fde37fc0188cf5017e05bc241849f1b0200ec6d590711b8e087415340bf80aa38140188cf5017b093420040559bd237dc02a8dab017a1d0c3c08554817b00c467a81db086637fc2038de90b0600cc3af808782de360202ac1db006233d401980551c22029417b405583b6101c6f48583006233d42198dff00aa36043af87430f0237dc30e8e1880ab00c467a816f006500c66f48033047a381408f8dab20e2371c613805503b236041788dbb044601840e18fef1bfe07240948c2518520f7c20c81dd1a9e013400f8d43015200c404386ad0eee3de436286c309021b443828ff1061a0c1c08e80bd017e0e3c12f835c83bb047c6d5823d1c0a309c019805503b236041788dbb1fde37fc20c90711b8e088c3b2909b0e110766019823d1c0a3fbc08f8dab20e201f40a18188823f37a41158033047a38147f78dff0832018c01a811f0906021208fc03b1b76072c019823d1c0a3fbc6ff841900c600d402a811f1e8a01ec6e3802f190e02a436286c30d8e1b4438186d50e9a37dc19b8d4f03b203a423085230566077219bc1cb009a41cc6a1423d866e36ec6fb823d0db637a219bc1db066e1b1c3a68407176237da19bc22703b60bce2038086847b36ac11c8de90b06076c20380330af608f46e382f320d2350a179cde90472160c0ed8407088a37dc705876d0c1508f611e82f283b700cc83b8e11066e105c2ab805520f643b46d58e0b0c3209dc17181db0dfe1c0c3c3877f0bae14a42d34401807636aa19bc4c51b8e105c01990771c22155c02a8401066e00ec6dd824319ea00d48768e0b03be186413b86ff0e061e1c3bf85d70a5216a219bc40108ea090c19b44018ab633d4200841714bd156e0bc803288eb00ec6dd44178066084c20b8dc708ea36ac119851382f233d223ac57b05e5105e11884c4866f100467a41f988ea353a053c237066d00ce0538dab0af607e47b88de903f2029c6d580331c0a37fc20b85131bee18742cd82130b5a156c3be459b9c0a18746f48dff082e160c2cd8d81183e1d0c3c08e191c220f6c0c2459b9c0a02840b98dc7046e23ea2b0cf8d1b75156e11f8d851b75144e05384c5a0f636aa0fcccf50066381411c8df7085a07e2218cbcf1bd1029e0198d69007e029a200c42d1bed029e70280a70e061dfc116855b1bee318c6f440a7845a131202bc61d1bed00ce6f48df7014e353c034856d1ad215842c984010066015c6dd803b0ea636aa02bc56d0a2500ce6b480a71a9e01a420085610b2633d401984150d9636ec02b859b1b8e08d42fb81d90d8a148c0c087030861166e12290648863309c2cd4057814e))))) (q (q (q (ReplayFast.packedGroup 6 0x904275801307c60f848a787b70a0603e441f83a10d0e17a422c4247a30a2282121c385029a13c43e4422f874e17320edc66308f5004e11780131161026e28082468123026c1bb80910051004e00987f681b7032406d802880272304121824d118e09a4452400b8026002c1f183e1031e0e9c38e81db0e4a053c18983cc84d3135c33983e307c2093c52e8f27102e219c0c784ed21d50936121824d049f22b425388a4847b0f8c1f0818f217a0ed411e424d84861294452824d02b6451c1d0824e835f0cec0d7424f89d60f8c1ef83e1093e192c34287b7181a1e92126cf27049e13ac26b867307c60f8438e824c84af04f41689119014e057c0458182849f063c40b424d8f4e301443341d187c60f840c7870f03a1092e34385e922b9064607e81908487090c12088c109ae13ac33a83e307be0f84606858c8487230446382410486205c90087de848f1a3c34985f90d4d090e2768242848b054c0ae80a68487063c1f083e30ce6135c2c6416781e2059a120c8b1045f138412088c709ee146c12088c70fbe0f8c1f088c10ce6090c3fb818d09be12c44569201102e13c411742438fbe230425283e31252133c094824284831f7c1f18fa5094a090449484cf02522304121c39d10ce070445242419f4a129433a83dd07c60f7c1f087f7031a12c445288ad09ba13bc38f87510d7a11e423b848f091a04a4099863b0286192c32a886710f20b3c1a48954847f014476e423d83b608ee2438bca845f1c7433741fb8d060c140fd42238cd60012107c13700e907ee3358655000907e61678349189d0776270871a83b7063c1f183e1097a1be40d841d9870e456a0e8c3a70a5e14ac3db86f30e4e2f2c0d8900d22b5073e050810c83973b4c3d9885883930f841f1870e83870e4c31c41af870e328c85b41a595e62d3431f8b6c8333155c11d4193809610d471841918a06139402e819106de0d9c0dd801f035506460c9841109a105be76985fd20c2286462b816b81c6115a0b1c5e31e2d048626d833d00770b1c175401d803a00ea08fc01d02d5013600e804c823b007436b4101803a184205fc01d0bfd02f600e8744815300740cc40a7803a06ba043c01d03a1007e00e801e810b00742fa4081803a09a203ec01d0bb501ee00e85d480eb00742d94073803a16aa036c01d0b41019e00e858080c700742bc4061803a15da02ec01d0201015e00e857080ab00742644053803a058a023c01d08a900c600e83f2805f007412b4029805e0076029801c8047138c80f401d803a00a415d8886803b011c01187dd003a00a4191888705622152011c53d1066011c02a805700ba153c018864506a200740e587ed00c2008c6dc8d4d005209b43f740619066011c02b805d00621fb429e854f0c8a072c0e4809f04aa188c31281cb039200a40308e591c8234dc76080350f3101860e487fa80bb007437686a709c609e4157851e80af00c43f6853d0a9e191470940559066011c0188833008e14f42a78645117e1fb400e854b0392384c6d4802904ea09dc13683911a82382433e83250f62015406a91ef0d8248ec3e8401d8dda0072023c04700a7014c00e40478fea221c3d4804700ae00a415886a106a2215202bc1c900b9011e44387a903921a9c6d680470052015c45e405d917e36b4014805784ea09dc35b405580aa0ea440787bf06461f9a02ac7d1111e0ed41d988090646213a029c26d0051011e15f802880870e74267404181aa3e2201ec1170072002201bc4d7219a3012019c4b51eb100c61ce87c6801301940558552800b002470280311bb2001420f8df6800b00140188037001210f2002cdf7000a36ec02380331bd100160048e05000a160c6f440058012381402b8005008e00c46ec80091c0a156471a4005808e00c46ec80091c0a156401e8d43008636ac11f893d1c1618642d4877d1ed21dfc79180411ad20bdc708800507ba0fb418885c71c1a37a46fb87a103f1011e02a8cf50012381402980471c1601846dd805d1c1a084c0048e05184e30ac49e8575009233a46a181f1065a09ec11b8dc71bd208bc190832b1b060a746a7406180120884702405d842600247028c27185608e4110822d046e33d46dd8dab1b8e0124196820e808f084c0048e050062376411c8221045a08dc30c8cf51b7636ac6e380471a8616bc39b8d4f0f423832023cc27185609f41078e0d1bd237dc0048e050afe00c41738dd8806f00dc67a804700ab002411c8e04808f37a40188dd9006e33d4004845b1c0900de01b804714bd00de02380091c0a37a42c180371b7608fc1218dab1b8e015478e82d680ab360403680091c0a00c462f8dd8808f0024702804700a708b46d54047801238140188237014e371c6ff83db02e605e424185b1093e2cca022c2d5224900ee023816f005e048424e4037801238141108de91bee00ce0048e05006237642ac824e801300246dd8401006633d401d8dff02fe00cc67a803b1bfe05d46c08437006e00246dd8dc7066a0c3c57f403b808a00ec6b440459bd200dc0048dbb006237647c6873d1e460fba01dc0091b7600cc67a803b1bd2164401b80311bb20bdc708846f1f8a021a01dc03319ea002405e8dba806f00c46ec84951bd100ce0188dd907e200246dd821f0066371c0188dd9001236ec01b80531ad201546d5824b00760184033855f0089) (q (ReplayFast.packedGroup 6 0x4427d83f3005a0bac85587a11fb100b600883bd072e0f4411084b300220fcc47d82f7077a13ec1cb8339069a0d4c10a8647126e00b48b085bd0ada257c4a7892d0b3e00ea016cbdf005a024c04e81730372060a110c01107e623ec1de83970b8648c41e8822102fe00b21ffc3f30a6e45721fac8f911e223f41fa88fe842b36cc110821522c242446d141ada1b606b21fcc45d07750fd647b88d300b20f4a02fc05f0ac90fce00890b30022141c1fa839707e50fd61ab8010847308e410f8e56861f0c3c24f42e381b2060a12cc2e31ad9080e1ab825883cb0ebc18d826509f600bc34e90ab05dd00be13281e5240a080c0178060864f3e8c3bd8f4a828318c40a0412786e2049c19343f3a3520f421b7c5390b890c5684c8258861f119c334416586b63bd2022c165008906e62348327037108866fd82211b6500be767802e860f1bc462442d38de63b4c3758ed70ed23aaa151c28b1d5a184c75a428b8c1e186475741e983c23e0c77a41b9899a47ec1be4183896634220adc38d071626d207fc4d9095a1432034c42f0846343a008c011127d01661c987b720ae1eea029c3f700b1004603480530dda0044034836f00a630bc616915d1fb2181c30080ff05460b44259811d05a60fd421d401191ba11fc0de8f2912ae48c428783070ed21dac3b88ed70d8223a44b08011074e019491c40698a0e01a4350406d8bfa115a034c50721421a9a029c05300d2129437688dd06de178c1ef806d12ae0c1c28780e30ed23e143d985e911d2446c4b0406d85a20e6c8a381b906d60a2c02e405380d2129437688dd09f6014c03684ff12ae143c3b488e900fb403c4b0406d80a601a425286ed11ba0dbc23f83ff00da255c183850f0ed21dac3b88ed70d8223a44b0830f247101b6168839b228e06e41b5805d03d247f2029c0690dda23742838053094a23a47ec80e3228501a60368e0100d21bb41b783f30c960fe2036d243214201a6283836f08221a94700806d12c223a418a806880db06e40ad82d100da01f4918809d030510461b781f91ede01a6700847f2462101c6f58df900d21cfc3a6846108030ae449043ff87460e9448a43fd82e633da1f9c3df07e60f9419c815b037201f40c243f99f7a127c0ad83e487e7236c4b087610a2d03f62ca843e817f141c5bd40538f3603f405f80dd00a63f9205fc79b1fca03f402983c90d4e026c7a8865f0cb202fc18183f885230a4436741db89fa076a1f8c4d909aa26c21f7cb1f15ca474c4db43e195f20f845ad43ed8b6e35aa1b7c6ed06dd0f9e64f8b4487cb13ec25288e912c2114c3c182f487c7253c8e988da87c3474c4eb43df8bf245721eec51107b71dac3b886c105c901a61ff8f8d07fa01a46de85891aa24264707436f91b6253c4968351993e257a19bc8db23a624b2196c32d066e103444e43379bc2109c676432d9b96374420d8cea86570cec406432986aa323a192c4ed1e5d0c8e25985b9014a10fa190cae1165a18fc58d431582c20bd2188c3a90ed240a43b8430f80ca00463d9911b127e00444af430d925a30144a7430792ae143c3b48ed311d2450c62b8940860717942ee802e85ef135c26a895082ab0e0424240d982be0552063c0c701b10bd624f864b1876038c86740118f662f2c76985150bce0c640ec862f0aba2edc00842f18966425a175d0e522520f9a0aac155005109de2598029023a44ca0ebcfb50891036606c802883ab07540eb827685cf053c181801484fb099413e42e5870e3ba48ad42d7827a1d9a157c38b03410a9e29c903c854b0e5c780429d8d3e498a14dc39f24210a667828c0480eb031c260807500e6049a13ec60905de0eba13bc27704f9091e64f8b4a835b1bac46b41918a06461c27281911c2e091c0d642758276036493440e181c209d2004c1270051001e0038008826b001c09a4015800e0052148c0070d510046003801084fb001c3ae427b800e3fea13cc0070e8d09de00386b484eb306c8768f24832b09941e281950cee141423d85fb0c0a0df47878635065219b2134c4d91395093e350917e849b1bcc37a86dd0e2a0a420dfc39b03c20b3c0df4247819201ca0e1c1c30483183c92d423d80ca0394103c6eb000e0e4c26f91810342045c01c905e83930ed433a818f1da61ecc18a86e4820b0b3c1a3875a80ab09941df829b1a6a3b5452d820700a900f626f86e90f4e2de4624400f98ae494c003803d1d8d001e0e488b9001e222411e8007020a0ae442b41c9a14208f2009c3c30cc6026a007c00f000f001c40b400f8fb21f7a005c09f021d001e005824109da004c26c818d07c60f844608673072612f438881c90dde1ebc3b581a11dc21a0428880b70d5e001c4408247048211743e987ff1125001e009818d07c20f8c12084d909da1c443d78ee1097a1bbc0d0819f0d8214c429780070a56149c29683a7001e0f32005c24109da002c00984d9031a0f8c1f088cd0ce60e4c25e871103921bbc3d7876b1dc21abc454423d918e002e005824109d6004c26c83e307c2453c33a818d0b1a1bcc3db824f17a6205c0e8d11b232e315a007c2e516f2003a005c24d04d2205c12083e307c2004c8a787b70a2e136433a818d09d616341c2823d00161b9c0e84269848213ac00984d907c60f848a78675031a163437987b71016446c11e8c570bd2111c441424d8fbe) (ReplayFast.packedGroup 6 0x14540d98ec709fa494a0acc4d70afa117486640b99d960da41a983d9072a05648db401f81420d4c0ec8fd9096604fc077801e807702e41a9839515aa03ac4fb892104421d045d08ecb13320ef401d8ad703720f22110cac504ae2664540892109da0d4c1ca822115920b1456983d90d2e3b2c2a88ad6858b0e4426b857d24be1ebc22e86bf1582067c09481d884af443c4904221894e13b433887690ed63b4c5e48c93059e2ada0ecc4b30fa902e656a80eb060227dc55e80b915022b1412b899907360b141d384ed094e12b41188ac9158207641948339148600ec11086f3156e06cc0b080e3093902e656a8ac512420b1425284ad1582028405c4257958a0b1425284a71592095c49042c5870e0e9c276818f09ae19cc28781e50ed61c8c3758ed70bce0c6431d82c51332056c5bc8a80858b0ce41ce813d187243c41628ab706ba0cfc1388a4305ae2a02180cad509ae03ac4fb84ed12422af456983a7057e0c0454081b31742038c06b899902b62b1425681cf1581056e1cd83a709da135c28781d102b61daa09ac065026a067a173c4ed1da62edc28a81b30b9a1b7c0a2849081730aec52185b9087d00e61c7816d0172067c01c82e68aa30da42a6cbc90371124601c80068893260c15f8996884b011c22443c9959219ac0028ad70caa2ada075c0eb0fb20f2206fc42501be092612490e881d703ac49642db8c6e0b6a1e4c0eb09222b82075c0eb079220fc2a6454f8ed60db2075c4910a9a1f640758b2e84f32c842558b1681d703ac90d82788a9b12448c5893e8767129c4e142798cd6115400242538caa24da08cc3b30cea097c1c784d9031a2a5c4ec90d504a61da43b587710bda19542e986e50dd611c413c8119033d152e90c897a8a13035c89c84248783035c2f1924f01bd08363758ed70a11059e2e7825282b3027c05940eb87820b3c8a4834902b208340b380ea8a8b0ae415a8a708a7b2a8429bc2bf16a511be158846e8a63486c5b2449189321244490450996f20c62248c92d0922058c91584748923257c0b182b9056a0e6c19388db12b623ec1aa83290076252c3b5850888db19545df87570921109606b85e30c82037a176c0d502210a9e04a8179001108ce602863f02660bb2113c2a708d9086e0a991ea843343cc086c1570219026604c8cf91c7a089c70e40998132086c1198d008133395410c8d3080d30264034842481331074214842b1a25023e04c808f0051033e0678d568a5f128419744af8a5e12bc56582b514d514be55d8b25056e2952296c1850302028425b452b89f6036425145298302027c8dc452781da4532291c3610fc1147e8c984388a3712048e9451385760ac4520450d813e3b8a282cb6f0cd647040024485822a121404344ff84de1b9227ec1170262001a173c12d05cd13361e580f8898f140407d91b081f3131c579407380e6025407c445381423fd2075c0eb013e13140c040f784ca03da17dc10b04ce055e07a802880e720fc3cf836b02a2055c039803121e506de163833b241503e63cf80f902a2055c018810a803f007c0c440f7836e1a2c1e280f702a2055c22980310015078e0ff837705f60d3c0f144c9811600a2263d20714d9078e07980ed03c600a2262c139027e00a225ec14322a907861a791e282cb07841aa8164895f0b0415c8a4084cf099c879449d8966433a24ac1c5038e1b92247c3930fe100563598014891b17ac3f8448581ea44ea02ac39b00a9120e2ca8e2d0b8107a60f08ef503d21cec1ad448183961ba2121c33b0485109673f8ea1084a349a23dc6151bf104d608b81348633135c18c42798cea0ecc86a87210c9a194413c44758572256a237c2b9131d119e158899088b719dc1e38eeb04ca0e6c53390e301da047c01891770bb111661b8836305f909e6359827888af2efc49b4455948a2bea229c0f722ea06da223c0f5011e043a21bcbbf141110d601e8387206a07241388c4888673b5c2be4431825e04ac003442f877e3932213c2bf130d108e15f89ee883303ec8f0441793c2074c4f7406d81f601b2208c7d91459019e033862887ff050c8ee43fd876619d45e243f5a30a275a0c1c7d913ed05ae192816b0bd2038c0c142939ca2087473441838526060a1f9c7590d390f967d68e14874713ec8074243875a090a107c13b041d0a2e30d828a85af0d5416b436d894e1d8a0fdc47f03f500ce2718032864f00444a942fb84ca1f1217bc3bf05f50bd61d387c885d713ac2a6423187261caa110c3a30ccd08561188f3a81530e6c0544211874a0e9c4fb4203874a0ea41d389f883cb135c1c3814a83a313641c2814a83731edc37981d0835b0ed427d8ed30f6606cc0d880e30286115c26385e9223a128a0cbc2b91459060e0898df30f6a36c20b1c2b1121d056e19c803a81bb480450740619db20dac05a402d9326056c5464011802200b486b8011005a141c0c1839704ca178c142816301ba17f41938061075e189c08181970b15060e2838011005a0ee41cb869d0dc618240f2409d814a16e410140938422342201dced7035900b6008802d17a6258447483b500222f4c17b802d07ca27648cb9164805b00443cb83f300220e5c01d8cdd21b200b46de8bd312ae024c04e84b307fe381c4b088e9044a089c17a83fd1b9102762e18e0712b6168c4a540938dda0fd201dc36d005b))) (q (q (ReplayFast.packedGroup 6 0xe4434086730ed23b4c0c783a72286079428a82bb04e2038c0a1897f0dca02cc18489aa8013014c08d8008802b13b4287876b0ed2063c91c916508e21b9403280148237271408d412d8a1e1dac05dc6eb1dae2de43404009938a014c05d895f02be13b4287876b0dd62794094838f0ed23b4c1d3914303a2145415d80e30672050c004812d1622475c0598a78825b0c445ba4009878e17ec0968a670a4e0aa41b8836308b20d6c1ea82011f6218cc0f3800882bf4454596412d86920b3c91c91650286038c82a8a6706c618c205dc15f0176274c88a82bf136902ee0af8053138a445405d8b1d057e2d5205dd11509da143c3b586eb02da02ec4f287691da60a3c096853d0aa62cc444684c882bf014c4e284ed0a1e1dac76b857d13a2046e27680c18a1e1dac052ced707221a043758b7880a706f402988e9047248a2029c05311b608e41d94053838e02944af9115165a2d641d3838f094a129c2568b7516ce2d1405085850672028416880b50182061c0b0815f01b22c44043833f00a629d2060c1291d8e0bac37440a5838e03042768507014a4454350894f02360e9c01e8ed30f6606cc07182310abe10d4582834923ad08c6050810f016e1adc2e7862923422d6a08dc43b232902960e3838f09da063c25282dd094e12b402c81270462445405283a1074e00f428a83cd0366019415d83390236411c1ff43a1965e488c8ca8bcb18ae0284168864b01c60bc4043810e814b258440280a4838f428406040a5894a48c41d08355014a062201cc4ed0462049c339838f031e0e9c01e8515079a06cc032811b01c61ebc53386bf04ba1b940e383090071046e339838f1dc2312431e8271023503062a980c10a8914f615f8b708183445406085572329030688a82d101f6156415f853d052203022acc4a50f2a2cba2a2c3a10a8a04144b04557857e2d4c2538b648aa744541fb454589da12949188937074202941d6835512be0ffc397895a899346ec0038c5687670ecc4e4449b89362a9225eca9706da262a24fd1151529126e2538aa087430e8488a893e87430e8447d4447837a23a221fcff90b2e10fa187c30f1ff10fde28390a116f50f568d282fd245a005c7fc405383ce014a1d0c2bb121d0d1e4d589d703b627220cec4e9033a131c4a940b584d603b406280b4861f167424f4269a1ee044a127c087089908e607d8fd8830b472c3b540cf8472340a05cc38f09b2067a059c34723c5023e187849a80fb0fdc047844d234610f203dc76b1dae28b42be89ee803f111c00f80cf072a03ac03e832706a6093c3cb8269033a0f445b38369074228944e48bc90de61dac0d881b30a1e050c07184a5031204440c2808b018601ea03ec447003e033c1ca80eb06a6254c44a86971d962d9c0ce83690742289405c89c917921bcc0d881b30286038c29481390139007e0678343003e111c03e8ecb06d60da41a980a7112a0b441d883950aae271404e80e322ca12949048087090a02cc87984c52371027608981110127022c043407d888e007c06783d51e4e2714008835309f6236c03e84a512c206e43758ed712be460437e8c491dc204a405b85cf0c76113c22682ff09822fa483d8093013901f6276850f00fa1da2223c0cf1f92141c22340cd96a603062568b42814f0b4409e91190182033405380d90116060200fc0cf01d6007a248c0950991007e00f88e8888f1a7444a401f86a60b441ca801f112a0f441b580b3044b02540458029010e43ca0ecc4b303b1007e1a983950a0e3f2434e8cdd2166372400f90d90b8637e45168dbd1c0e117411289dc83b3076405087ff02260136026818885a70adc4f0424f97420c9a093c39305a5033e24884bd032e0d0c2a2855904d2254c283855b0ac20e6c2f190cb01ae033c1338553089e111c26290a1049e130492585e90b96049a2b0c2b11549156e1d891650a92038c8c78b688ab30ac49158aa48a8b12445904315862a18aa020c4e5008203548774491897a065c1a185591e4e0b442a283b109da156c24881b28abf2d6c2568b468abb27141d8854905622ac22adc99309da1bcc76986eb1dae1da41588aaf0bce26443578aa08ab30d0c25e819707620f7c2768fd922ba038c2f481b30dee1eec88d8b2e816302c4014455786d60d7c8658326897b065c1a180eb0979155606b87ff0781154e1e08326897b12f45124485813e121225ec2d1097a151619383c1052312cc14844bd897a283a27ec4d909aa25ba25ec2b113dd09a626b82688237046c37243ff8f4e1ebc76986bf036212f48c0439d8ba20e44246428781ae0a1a0cbc19716ca0d0c0cb82b9164107a626c83b109da48e48b2850f00ca03943b58ed707fd065e1a18197073a010c27e82b913a213b45b88b5304620ac47b58aad0672151406b81e88aa31dac3758b0b24a513f627e843b894a488c168829181423f6421d80f501de0a4227ec343076226cc26c91650923038c7ec43ff8e5e081a0cbc0eb0686065c507439d92a60044483435d81ae1ffa1a1c03b15650c66032803886031f54050812907fe062216bc6150c361fc2122c2cf073a04f488c82450a510b161d3838709da063c26b8673094e0db40f292390ed21dac15d814d028e3b5c1a185e706321c5c31e82710d19088626c83a709da1da43b58ed30dd60882148c3f70051095e14891668443) (ReplayFast.packedGroup 6 0x2e40038119025604c415f8b5702be059e1588ac282bf227c1c284d9074e13b4147815f0e4a1c9c76986eb0a2a06cc0cf84310341057e8ad82bb02aa0ce45318b0302971d6c1b887c4826313641d384ed23a6129c25686e90dd63b4c393876b05620afc28a81b302aa1444097c06508c21d24006c6d50dc20032095c119001204ac54384a71fb22a22095c00902560afc575412b82320afc25380091fb22bba08cc38509b20e9c27681d12472143c19c81430ed61bac81c819e817302ac05c80531316129c7ec898c8173046413840ab81e60024095812f231e02ac05c8a33026227ac0a582b113e1052e8da84fb245104c61d484eb23a6129c37487b30d0e17a47c28a24825f03cc8c782e7048904ae0798423145902ae4b784a7015502e650084a71fb2280a055cfd912e100562338998800f001c8c7801507e212940798a0f09da143c3b586eb1dae02ac05c91d316322a442be8b1c81731294276850f0ed63b5c0048adf150a15f457140ab9366005600384a5002a02e48c780aa822f1dac76b89d5180a270a055c3a709da046426c91430a1e48e43b580650dd63b1c92991d3025e04ac05585371082095a05cc007002a463c07984fd094a0aa41628a970a1e12e408b80b913dd045e50f8a1d08ba12cc50a40b9a3a61bac3938155056202e450491e713ed02e60ce89f2802b129400a84ed04e600244c282bb0a95005607980091409001e25280f30012052c1f88a130a1e1da43b587b30dd60fbc003815f223617a44d9838b23a60abc05b91f7089e059c58e40078f663b4c1f8800913fa2b6c4d08a8510c2446c62b91bb017205b41c785e9022e04c40038f8504be2b740e480148297129412582e709da09ac252824b05ce27141d384ed07020024287814b0ed21dac3b8833b0dd61b044eb8549135608e44cc42e781e613f41548a33176a0b163b586eb23a62882154c0f312e9092e25280f3048a13b4125827389b209ca125c3a709da00244d18985135213543388383062215240a5824b0ed10916004896909fa279c5038bb507520ac40e3824513b109ae26c850f0ed61bac1354119938a0e9c27683812472052c0a1833b06820462139c5510a1d09c600489a5057e2612135cb0b055d092e1a1833923ae267a122c2bb068627ec2f4913d13b5057e4b591d31419046608c815f03c2109c587415f82be25e211cc38122b60ce48eb83e0837706ec163833b063908c6255894a844300244d340f383221264079894e84030ac456240f384022f4c110823101e6327c5964231893206f40b1c1631241088624c88da840312640f2c95306da1dac3758009066d071e1d48675070a06343b4876b0ee21ecc37586c10a2e068421c830b09fd0716004836d0ed21dac3d986eb23a607145df8926838b474c4984147977e3b240aa4141867626aa09ec4a708e50466237844881e706f4075407b816a02740798043810e4414014401f93ae26ac0a6846c802b0ec491c814722ca039433a801521a9002616e800901d601ec00f8f2712e9007e08c813d05ba002403d801f0086270c4ea8991058a26ca09ec07b05ba002400f847f06a604640a084a5076612ac253813d0faa2cda0a0c11905ba071c004803b076201ec00f847f0a0e48e40a1814d038a04f484089aa82330b740e3807b0012007c0a08118838f40fc4e2414188fe3c9c1d9411985ba002401d83b100f64594071827311b501ee16e800901d600ec08c89ef0562283c16e8009003e11fc075811924522a5c3b586eb09b227bc4f281290282141c1ca8353038a01ec16783b70f260d2c318922d1f6e0cc203dc2dd0012007c23f80eb023248a454b87690f66066c2748437112a28cc34b807b146104660a082dd0012007c274847f00760ec40e38119094a12ac2538b59166e0ac48ca8353060104660e3838f05ba002401d83b10282136400f847f0a0e2a5c91c876b02861bac76b89e5056204a40e28119165e42841598b790d022caa08cc2b102322cb20e3c2dd001200ec00f847f038e0794850849b0336157454a41e588fe126c4218aad03d22aba0e3c19b05ba002400f847f093612f43b586eb00760ec426c92390286050428381c50252460455740158c9a00520e2c3530a59050616e800901d623a426c82dd0012007c23f803b076207141678349121e48bc54b92390ed6050c37589e5056204a449f8395028107161d8893709b211fc283814d1b1248e20afc2bf057625f2076c355059e07fc1bb91070d1200a4076826b0f8904d60c58181094a4502004cf270011046e1a482448167273424e89be814b13641d382e7038a072202cc4ed0a1e1da4769923923760eb45834053857e2742004c1bd001227bc004899100122a8416e828f138a002402980a5093e02cc1d384ed00b213b4558824b0935029605283cb07ed02ce1d383930ce613b40c7850f228648e43b586eb08e2088409a40a58012127a029caaf001306f400489750012014c4e281bd0166046c0af8a21014a1dac33884e72219057e0048446823702cc1c7818d0012014c4e281bd222a28448508a350cea2ed4301864307521da43b5864b05761bac4f1816d05ee09bc505830b0dc902ce0de8053001202cc88a85070d4e3ca452c807b938a01ec28740b3801206f45179115057e2842004c053138a00244ea9115136613b4287876b1dae)) (q (ReplayFast.packedGroup 6 0x27140a784ed031e01042878c9f0ed62c1456283fd16b5053e1dc838909da01042878c9f0ed22c148cf8b5a80830e2432489ab12fe0104788867e826303cc09680c1938a0302096c00912ea28141c78a3113c2074c7138233144101f651984371449007e003910f000e03cc00489c500fa04c427680c10712058c09684ed138630143d38ed30f66007c1a69215076e1d0434b836113ae40ec1da868501c6192c10d809c803f007c34183f4818313b40048af70182269a03ec9c501e6002409884ed0296058c0b3800901e604c44e2814b02c6001c0a7834d09da27444e189c902b204f44dd8129014206040ae8153020212140e780ef00fa00a20b1c4ed138a27545ac914523a5053e27689c5029e058c0b3c50f193e1dac2198b5282c719cc1c4818f13a2007c4d5857d075a0b1c3d386e504be057e2638998829f27545ac8b67243a2c420a5c4ed15ee2bd435d857c826328145108a2512ea04ac518412f92da0de450d412b826604f200fc9c3003e2722034cbd51eaa429c03440418712074c020411980261a8205cc22d0456349a032c5c90bde11043c8400780ca001c49f40ab89ae0b5a032c065000e243a032c0ab00ca001c08c80b9057e0f7c4ad40b98172254a08cc3a709da0e0c3b487711da61b0428a81b322b6050c0718339057604ba055c065000e002409580ab09da0c3408c87a6825f002449688fb02aa24dc8f181628257001c4af4119835a2582055c38312a604644a7836d0ee20ac436080aa82331da405cc36d129d02ae3d9915b0672258422b91d71241029630b836c80cb03cc00388e880830cf41744007802a001a016c63f180a3dcc23e4015899e0d8c4948137230e03548798219023a0102003c015127e029400a800700ca13b407d84d901c6002401680ab064202e45968ab90cfe0ec47af40b9a3a6327c3748abf1da63ffa055c4ed15b62b8c1a181271ffd019600a806480f70ddc03d40a59366005600a80a5121d005605580a5002a13b400380e3074e06cc7698009007a02e449740ab81e623a4052c015000e029427680e3074e06cc3798ed30e4a03ec05580b305ca2aba055c11905622b52052c0f3015627bc07980a48233136410640ab81f6001a00ac8db000e03ec00a40398f6e1bcc3b580390a1d001e003893f026204640038009025618348c780ab1222240c006890a81571364004814f05760ac40af80ab025e474c48d412f89da1ba43758ed30f661dac0dc85150a2e052c28740ab8012053c276918f0576057c0e68953025e0ce40558642825f04bc05c91d7038a24ca0afd18f124a23fc2fe81cd227a254c121893a829f463c49882bb056223cc1a185fd039a44f44a99157124d052e2438952825704c408c8007001204ac0a58903121a241c16082ad1e8e23bc0fa864b03fe09fc482414b800e0464098812b0296241c15d82bf055a3d1c47c81f50c9607fc13f8934829700240a7412b8012057c4888903121a0ae40958901120a0b040a588ee82bf00240a7815f025e241c15d82bf11f224d40a5c34f0295057e15f895c829f0afc495413181e6001c4744119800e236a05cc6e9007a474c4a840ada44a0a5c92d40ab870a0bd4243851e814b0ac44fb406581e6283a003c00701e601947ec919480cb0fc45078b1b09da143c3b586eb001226cc8e98ae0807308ec8dd4007800e02ac05c80ad0072045c059400d870a13641d384ed23a604cc37486eb09021b7c76980a50ed60d0428a81b306da0b0c032800d0e19045e55080e9993e2aba059c009151500e60568039022e02cc08c80e9040104be158812a81d30e1426c80e90dd2068415d80b700162992074c385074e13b476987b30a2a1a1424383a709da3b4c0d98515051e1834074412b870a05540528724823302cc8c78b5a822f0e1426c83a709da063c00481d12472143c19c81430ed21dac375819f034204a416f82e104de061c372809f1eaa30fa059c3850c1a0e9c27691d3193e1ba43758ed30e4e1dac15882bb0a2a06cc0aa836d01d22b540598a7708322c4a059cb6703b62c4201cc0ad00122bb41588009022e129c256838509b21834276834300720464095851101661ba40d080b70576043c04f80a1149102ce1c28ed3014a02ca095c675070a13641d384ed031e1da43b581c71da612543758515063206ca01cc4d900722bda08cc00915f1045e1c284d9074e13b40e892390a1e0aec19c81430ed61bac76b819f16f204a43408187013e2932074c7b300ca063c33a86870d0a161c08b86e501d207241658f34822f0984131840a815b26444e289c3044202b43d38c0513a902ce1d384ed0a2a04bc0d940ad89da045c28784ad0c1a144423087490dc20db41108383074e3b4c28a81b302860194056825f01d2463c05940e9831e19d40e486e50592053a056c0650c1a11843a4878b0daa0e0c09780e9023202b40e485f082331ecc88d899913aa18fc0d78346822f045c11040b98156001c05c8119025604c40af8a9f02ce2a8c26382b914f9059e1c284d902ce1ba40d082c1016e002c51c4167874e13b476987b30a2a145c34384870bd23e1454e415f870a13648e986e90dd63b4c3d987270ed614548ad815502860d0455684ed0a220ae430a911b02be131c540415f947a2a3c0f08a828263001c05580b902560464098815f057e131c0b3415f8156) (ReplayFast.packedGroup 6 0x3c27680ab01a61364047801f157a2ca444283b108ba0c9428880e701ca1da43b58ed30362081c596401f8156003c069801f006e0ae45b8804d993e2d4a01bc4ed09b22b4c56a845d07b9007e1a182b915e9003e00680dd01a6003490080f114590036003850701a6003c785800d168e034c0068007001e03dc58b8b43143203cc5a2400f801a2d1c0078007001a034c5608b4307a61eec37b801f1432315c0718106803f2d0c2f5918915fe0e5c283801f17a63c041638b3b22fa297c19c81f6801f00340698ac1162e0ae45a1400d81a6001c283800d1e16003c003800d01ee034c05584d9165e2dcc519845d09da1444160876b0ee229dc37586c103c6494c7638f6b162602dc094833b02ca2be2007c007001a034c2838f0b09d6001c006828f01a602ac26c804d08ba14443b4876b0ee23b4c37586c1006e3c8479b800f176e3dac1d18a44801f46ec26c8afb10ea003a01bc4eb0156001c07b8a0f006e28c2026c0ab000e03dc27584d9165228b41c2804d019a143a026c76906223cdc587400d81a602ac26c8007001a46240268ad716e62c4c22e83ab0fb205ac519404d801a034c05584d90a0e13ac3ec804d0d3a42cc2e180ad1c0e072c3b4850f08521442056c2d3145901362758ad30686117407f8ac4801b034c0068b2f15ae0ae45b9400d81a602ac26c80e9001a2af41fc8b28801b136407e800d06860ae4066804c801b023c056845d001a2d4a07eca2d141e03c615c89f681d3034c003801f01d2485c07882b9161e051c29840f1a4360f22074c4eb0156136455e8b290a16486c13c40d38782001a056c4eb09b202b428883db15a902ae0038555015500c63cd8fe501e20544018913881530d2405440ab800e02ac1cb80d313a202ac003839701d2034e1ba80d3034e09d4085813700b2055a074c0e9000e02ac4cc80fd077a3cac15b897e81fb001c06b87ff137611740748999138a0eec4eb40e9800e02ac8c483970a0e448c13e8b7c81b711a417140ab8156001c069839f034e04dc14d837505f502ae4d989d101d203f44e2811b01b602ac15c899b01e62672055c381000e047407d80ab0142035c08740ab88ba26fc05589bc823b13b41c092250a22038c16087710d82456c0aa833902d226b407989ae82370ae44cc40fd81fa001c03982b912cd03f600380f7058203ec4b280d7001503a607489d081e70e1c26b84ed0156090431c40e981d20ae41a140e9800e035c77640dba1fa001a064c47f08a9030e5d0811a81830e647ca40b381ea3f62047c26d000d01a609282da80770b7401d40598186099a026c3a50a9101061d5824c806f13640e1401d82f6007200fc0f701d5001e0038aa1003e001c487401f8262001c05980e91322001e00f894f000e00dc0348041009a0e6425984e5230e3c6c0d580c9026e047406c805901b60d3417880fd230a13ec0474041800e030400f8953001201044af40c1803e0792034c01f12b601a401b8009000e007c02680c109660e6427291871e3606ac0648137057a00a406c90dd11f503064a98041808224b2034c01f12bd0106020813c80b3461c78d80c904ed0136004801f125a0d4446d40418252386a01bc01f1296007c003803701e6002402088e9125a177c1cc895f061a1e9c3d984e5230e3c6c0649185035625840948bcb038204f432584630a56254a020c01f0bbe03cc47484ed12b605644af4037801200dc256802c806f007c079800911b60e3c474892d09aa04cc096401f800e443c003801f094a0024020804d01422e0c08a8059069a0d5c01b8fbb15da0304532404d800e007c02084a5001201a41ab809f22724864026818a80d32cdc57684a500d229940e98da1083a10ac3c78d9d03263392020c007003e12940798009095a129c01680a117060454071805906720d341ab80371f760104060897f14a6203453a40c183a6339410f8d9880b3028402687d48083269c5028af715e213b409381d903660d341d68ad8805b2ba41f389ba803f00b40039185000e443c02c8007005a007c079804106ae027c09a83bd07a20d84627839109ae04bc0a189c3160a04b41d680c0828730143d786bf23a62744159815e825f28b44ba8a21026607040ec84bb02b204ba09ac05909ae03cc004813480830024079801f000e01640a184d7028a13b40b384d713a201040ac834d02c2114c4dd4145945a0af44f0414389ae04d60a58a0480b30164098d10f000d0166079800900b22bda060c129026901660b18a30806f01e421f402d800e443c003801f138a00b41ab803700b205841db834b06c20dfc199864b029e0302096c4ed030a143a02cc03709da00b404f800706ae27140608163025a143c64f80590ed6050c3758779030104b601b80c102c600b44e2921901c60e24324867f0f5a1c4c3d38ed30ce6063c4d581310fe6275c1d682c70ca6193c0da86e502920514189826104c6075417440c1818200de01680f30012281407989751462288460287af0d7e068c89c402d938a001c00f80f3025a0d340b083b70e82114c1b0837f0666192c0168037029f058c27681310a1e327c3b4906b16b504c632489d70a6619fa01bc0f3000e04b400f8161069a114c060802d938a00243238a05025e28c400489751466288420b84eb0c7e00dc099802d03da1024719412d800e03cc096813102c6)))) (q (q (ReplayFast.packedGroup 6 0x2b14873863f011d042e64f80eb056a2992083ca3316e60e9c0758a77056a01b456b410393a244444eb40f38142170a078c03715f203c457a8a8b057243f455940f1800e444457940eba272486405b80e30dfa3e0464d4037820600dc03ec9c9048e2d9a01bc0eb02061a0c306869f020e00dc557807301e60ae456a81e3058229d201bc0070d06183434f80370f4601cc55340378d06183434f8683057200dc08589ef01e21e9c3d9807d0582078c4f0410b87521ef423d911a820f001c93189ce820703ac5788a8b057207ec5598ad903c60b0452540eb81d62a2c2848af481ff1c9c7b540eb81d6045c4c840fd993e2a82075c50901d503e65188ad50a362d62079ca3104862c42075cb71009a2742074c9ab02822052031c00912a61ca403140e7800e039a031c007034a191c709800912a6018c35040e78c8e069470940cd800e191c0d28e708193001c07c40bd800e2cf2042c007004a29b2019c03909c600248688952801300248968038801324b40648085073200e489180e9017a444c0048947025203ac073864709c61bb40668033129e074c23f866b0c7e034c72140e7871a294c0738a6481d72c4c5ad812114ed00265188a75162200245ba40e990060322019caa108ca070425480331531032601c808501d21f9406480f301d603f40de847f00fa1edc76b80f081fb1f945ba8a31162213e41e281ba81d702143f280ea81e7032401c80e9010a1f94020847f0445032601c80e9218e03cc06488e881e3301451040c98fb6021401c895f01fa0e9c278818f0fca03244a7830d08ca18fc26d87a70f5a1ecc38e87510d0e03c488140fd8fca2582079c085007203a48638a0f031e1f9459783b509de03244428b2d06422c6c23284db180a1e9c3d687b30e3a1d44343868501e3172432686510c1a0a3c0198fa50bde05bc252878d08ee0fac13d40eb926e06dc4b040e980720a747c7808481cf18fc26d80be81cb001c28240df800e29b206ec0071619036e0038aa6818f001c5144085807244b4042892c817f45c433f40a5800e2bca042c191017e288405f80a5146613bc4af80850072080c60287a70f661a1c2f48520817f257c052896100720b7418686210f4d029601c8023010a10044ad4085927e02948648084814b02140068007073211fc401901d0a09022600391c2810b00e44af808511c62384473911311ca23b4277829918b50216490803912be24fc88986ed12b625844a7890f09b60e7203ac007159901860038b4c8073001c4ac402f800e3db2010c00716dd00460038b6c801b001c5934009867a2052003c007037a02fc0108009000e0e6c017800d014a004401c8f090f6e10da01cc075002302fc00480070112029400684d7005e00841cd915700723c244d5400d805e00840428011001a0184052c0bf0012001c88a8507215202a2006c4d9017e00840068009000e44541da9157014a2bec1c280c6814b01541bd80a880230034475800d002200bc01091571271004600380bf0012099488a839b0022141c3518c2d185e10ba042c02f011202144bb80bf0012001c010808922ae178c52d80a9135902160448977005e02fc0048007222a022428380210022455c351905b135901d6044897480c307ec5044021801a01d2003c02100c203ac0068007010a0c9a010c02100c100be006802e80c3003403088e8807313b401c4061811201841a1891b1246327c46a4061811200bc00389c5064e0ec46bb854322c900be4b08011805e018405f80090736003400880a5032a03aa052c00d11d202fc004800d0dda02944af80bf0012003400888db245e056a063c009064e13a449b814d24720bd4118833f065223ea05fc00d00c224b2017c0c7005e02fa063c00d00c20d0c23a80a5801a00bc49f40218042001a044c6ed000d02164a783e30dd6153a031c3df0d4d0186030800d000e00444a980a5129d00be03184c7005e06f4031402f80c6001c1328397077a19dc280877b1e8e182408183af063600bc17780851e7e17940444075864e001a031c063000e008403180eb001a2f4c4a9807515aa26640958ac480eb018c8c28007001a0a944ad800d056e23ea031c0070dda001c0308063001a00444a98343014a2b12031c06100c6003446d4063801a018c474800d000e004400687db245e07a2031c00d230a256a030c00d12bd01762cb83348043018409b820f00ba008406340618536018c1b4839f034e01d40d5405d8a0604ec09b820f00ba0182069c25312c103367dd90af0351032633a867316e902b607d81cc81570d8448e408f894a100a020c0c9165d00ee649814d031e0e0419d82c7008100b606b85e301be4002007c00f05210036006835d000d003e00d80da801b001c00690fd001e0034055819b01a62b045a182b9162e0ef4765802d166d007e9008a18801f003400390fd001a001c0078797077a3b2c795801f06862bd415b8a4a803f0034003800f077a3cac8f480ab09b20634047838b003e13b401d83b1015a19cc066845d248a144407380e50ed21dac7698495040e06c2066c0ab001a003c00391e9077a3cac3cb803b009a02b63aa82b714e900ee56a8037993e2b1200fc00d001e001c3cb83bd1e5610440c187d905a5003e055800701a6003c00f82dd032e00ec2558037165222140f48b2c806f056c15c8b70803f) (q (ReplayFast.packedGroup 6 0x2ca208ec08b1f2503fe2b98f7081a7034c4a940eb817e0fea05ec43d065a007a047c36f063d00ce07f8f86803f2d1400f8a99129600cc58b82bf1686056c075401f929600cc58b801f15820ae41e08b42803f2d1400f8b4700662c5c4a5811d143202f485889bb024a0994784835f073647c404741258f6e1bcc393911b1796315c8dd84390bd2038c1898f2d077e2bfa08ec4991295023e39282e515d100ce00f8b47129600cc08e8a19168a023c56083b9026e00ec54c8b3715fe0e442e884db233e4662047cb45129600cc08e8a19003e2d1c44b8125221e26ea019c01f017a2d0c34d815b242a055a00fc0bd168a252c20289bb011e00cc00f408f811e057c5a1408f817a13dc0ac8b170d321472019c19b017a13d458b815f1686056c59d8033011e324c2e7830682bf02f427b86950a3a02f20adc2f9017903ae1e08a99093228641d38b3b0576297c075913901aa26ea076d07b12c500ce57f811d006603b20acc2bf153103b630689090796013415f82b9058229ec0768a3680672bfc00083cb0066056402683490152056c15c899482b72bfc0df82b9058228fa0accaff1432183448c8efb11ea47e48fa8609129900ce858803282af19ac00288d1168d05561e3910a82a3007401c412589be0e74092414795ea2dc431f8b52824f049c0724137872e0994781813701ae0924141413784ca04da09fcb7321822c3a09cc25b21f2094209bc03b077203ec13441338a721492067c0db0ba2026a01dc13500760042015c0cf214e00aa01dc133026a420401d80a4826704cc09ac0fb1f0d01260f58fbb00920452099d10f00c904c627082a0825f04bc11482371c7504be737822d1c4904b67d08fbe824f486c01c40cd8d420332092c5eb223e41b4861823d0f6d04866d08a6123da33f208fc66b01123b12087c04d064103d607a82c1057a043a057c0af021e0ae40a040af85660afc057404188aa0104591411d817a1f64900860d0539040e06d81d3014903fe27081d71835015629a853e800f00e402a8419000d015601c868b018e0ce4167910701fe116c08f8055004103fe01c80ed01be03f615d80da81cf1a8407340f7857e036a07ac10302160afc07b40d9808e093a05fc56d0ae618b2042cc430d92401202bc6a700ad01ae9168fca80b30a2c15186150c3a3aea02bc5c3028e381a00ec05901ae01ac1ae83c121d2022c04a809f092202fc29c854105b211ac0f885bf01fa03d402b80d9224a0074776828d0109015e02c90e9092202fc235867901ae0d941ae83c100d603d4268808b05b203f42a38541002a3e8402b839710a20f4207ac539012a12fc07f40bf86ba02fc874809506ba035c29a80f501ff0fec22540f5a1d2025404f806b0a6a07c404580d7002a016426080f500ae0e5c141837106d60f4407ec173054d03d6295859922b902fe181808f81ae0544226406b81ae01ac08a407b9a5e48d2035c05901ae044407a80fb027205941cd8365002a12640508095092215540aa85e105a2173c876844b1ab6130426985e9059a48d40ba815302e6431417e806b0c7605341de8121017e04dc6fd807b0e3220d473a407b811e03fc08e848f00f502fe09980fd026a02fc0984121825e04b4090812501d2049c1c9848c826f12a404780ff00f604dc05fc393017d04e602c813f0272124417d415581ae11343ff8151a0f60a1a0a7cc09046e087411482351ba236bc6ce845119d5001e00384cc829b001c257414b800e144a0a4c0070349051e0038496828b001c5154143800e25ca0a0c00714fd04f600389f48277001c5674137800e2bf209ac007160104ce0038b4e8263001c5a8412f800e288a096c007138d04ae0038b5e824f001c5ae4125800e2d82090c00716c504760038a168237001c5544117800e27b2087c0071525042e0038a3a820f001c4ef4103800e295207fc007137103f600389c081f3001c53740f7800e29aa078c00708bd03a60038ac6815f001c55d409b800e2daa047c007167d02060038ad080fb001c555407b800e2d02039c47921a611da032c007139d015e026800c80a713bc33a818d09be00f476987b32376315c5e5911b0ca2122438e80af00c901360038031139e001c579800716da00ee00391fe806300dc018803b00a644440264053a2220afc57a403ba222014a01bc031006e272401d8a25216a0ac4564403b96ce00ec5b44037893200c401b805700e601b4026c53d057e0132039c05700e628c464f8a2080e701cc01e8c9f0c422d6a039c0f916e9015e5028af715f200ee310803c806f00c44eb89a712ea03a41588999006e2744160807b12fd00de158806d133100c6078807d000e03c401b8073139e2a9c5b7803116d60ae45bd8acc8063001c01d8a2901ee00c456682b514d900ee0038b6d074e00ec56685fb1e32038c64d86f31da61c94172403b800e2db4339803b161a001c1e18b6d013617e402b865b0cc2189c040856f07da400c06480fe80e700dc039808f216a480415c8ad6811f00dc039808f155e2dd415c90fd15a9023e01b80f100e6023c081810721fa03f2083cc9f05722b12081ca331562090c15c8b1315ae078c1608a76811f26444eb82b921fa2662039c0f1006e040c047920100e62ac2047c08f16e244445ba408f820e023c3f290fd1559023e108808f222228b2047c10b15a6) (ReplayFast.packedGroup 6 0x7c729821d1cdd004e2e181050b75003e00780070072027c079400f801e054403a800701360acc06d400f9fe600e2005c00707e60f62003c007230a0084007800b002200e4072802900260e54765835306d2029c2a68064802700a400780e509f600440098065201e05248d94013801e00e4887800a801f001c840800f000e0edc01c803b2142009c1a6811d07a20d8400980ef0086006c0a9821b0a5e04cc28681f3014612da009d21902220404297400f8072003c0094027804e42040034027800e00b401c4007801a001c8508020803b18b40158114800f01f4063801d07961a0c005803900c2001c0368027009901b600580390186039a030c4f307961a0c00883870d420ea401c83cd213a1c942f48ed30c52315c2e780e301060bb4032401d87961a0c005803900da007400983230309002e0058061013600e400e86d9015d01860058039003a03d2005c039003a024c04486a100160042014c07d018d002e01c809f015a0054059806105a20d54043800b01de0c5401491910d1102263508039003a0224335808d0c1a3adc0498213013e34f4078816d096e3ae2049c03900da0612046c0390d42007407a809b011219ac75b808d0c3a041475f400f9fb203bc007408d811219ac04d86150c36047c7898e0a810b00f4718407d82360274093403d809604ea015c4450179004e015803d0072004c03e80b5011901f6015803d010a051401c809f0116004c0b0852f06d601f4046c49105a20322042c03906e20b54112407d818a43ca01ec02b028a05841db8129007100ae01c802b069a024c27d81612102247c3a0864702920d9c0558493022a110c03e402b8072007404980130d42058423f8305007a0d241a7817d0c8e00e40a48d751b2e34ec04280f5005608ac0368d8b1c8900f600986a102c200f4055813d059e03b4046413d8026039a01ec01301ce024c24980130d42000401e8c2d1f4d024e09e81610126062209ec16102c60622066c5c3069e041409e40c9828a00e406480cc8253022c04f803b02521d020b1c34d248e1a9a02ec5c1063e017209ec13d00ba16ea0a6cfef030105161a78056827b170c0828f0c8193027c064413b80a2045209bc66b01a7034c002412986c214ba030c065014a0034030832b01b9046e900803882331eac0828e1480c73c9c03140f581ea026a08bc2b300e9033e08b8dcc817f02fc694407f819e004201ac03500fe077a05fc0bf1d01045e67781631bb904361aa804c8217027c083cceb02ce372a082c56d0b6e0414085809a820b15bc2b685690b6e041c086844d24ba0a1c05b810500ca033c35b410d820a00e2085c5691629041e2b68569020e2c5401c41078ade15b42b48b15050e046c04f8ff3056604ea082c5690ada2c5207cc61b01f2056c0b38d1481f339dc0c18d1e8147028c8df40e986c60d7c87b82ab1fa2086a06ccd611aca056466d40bf82c6060c74940bb8642191c05d407d80fa3a5469581631d0502ee04c8a56815333cc6e981631bc5023667b8ddb02c637aa040d1af05fe48b42e0407d80fa39e40b38d1680fb060c09b40678cd600144238053823229a2023c16919dd00f62708039210207e4350816105a200f425f84c10946199432e804700ce02cc05f80d8808b061c0228dd102b63782022c16f02ca372a01ec03d05a2121201ec4c3007a4204353403d852a026c0a680a901e9009e0138151013a004401e804501b6019415880e900a604f2022c03900fa01141588080808b106415d80f8807b00e40088027013a05140328045057e026c15882bb007a020420c80f8807b0e1415f803d013602ec39383cd06720aec0c5841923ae041a022c03900ca004426f8027013a05441c2811700fa063437487250f4e460437e84391dc21a0409480b7067218ec2e7804508b20bfc878835f011a026c057844d020a0d12046d0f3226e042c04681e702190636013807d0746045a0c5c4fb007a0ac4807813c8177137c05d4027801a00e400e8013009a131c013409da42e00e2013c11d0316009c077809c831713140c581530202124408a418b86920b3c0c08529013e0d7c29741879bba37340af8dee81c3009c00d80e082f3112c5d28f71022903c6179907501e105ce1708d70801300244a9416b86ae04aa09bcd2102b634aa095c13704b50466529865514ed01ee0bf817500f5040e5f48b15127a3c92018c4b1006103f61cd828880af05fc7d280570071023e099831e80af037c02b834d011e046402b8093869a3d3c1a480e6811f015c1a4834d001a01341ba80fc80af05fc06f80390142015c0a883531eaa023c3238149020604ac030816b1c6d023e01c808f09223f5c01c8093011f00e402b80a102e605e4892846906c20da41eb81870b861a5c04784fb0ee9061e01c817302fe022c187805706a6037c0a88f551ecd015e01c801d00720614050806d00ad0616085800c81e3101c078401f8b46007a0c1c421003d05be20f801e82db10ac00f416b8952007a0b4c41b003d059e20a801e82cb104c00f4163881e007a0afc40d003d056e204801e82b310b400f4031879600c2029c2bf00a5052e31183e480df1644037404d87960132037c06f22de07f20a0c6950a75042e0a58141056a042a0abc3930ce6085c3974137a0f602f204bc265072e0ee41be408d812e02340144125809a))) (q (q (ReplayFast.packedGroup 6 0x247c0508033044e0232004c741001a00b40048013069a0ee41b0803a80270d34004800d22a6448c0ff81750a4500261dc800d005a000c00985c3015a165c77e91228007000c016800c8007003400180310012001c89c811500ae05ec0368fcd002e41ec7ea8da105fe01740268ae0802f011400180092272045402b80170b82164c03580190c4a022200cc06d022a05ec01282ff08b203f45eb40178ad21132004c0310012428409b40098062002446d894f09ba254c23284a50006463447480170056257c4b08c9f125a0d2400c87850089006616783e920f603b4039835f20d61d3a00bd18d0006020c01c80eb0032010a001c065001a00c4022801b00a23b741fd907b00c204cc00280031bce37746f08d9f003a05fc0ba817b1b7e013c6af8313007d000e006804500360184018805107f604cc0028edd0006254c245804f02ee05d40b88017003a03646f78df5033233ba001c00d000e00c401e801b07f641ec075802900c204cc06a83c11b42000c011800b017200842458b2114d20434095403780ca00be00e8def008e3772007c00f019d00967e68007005e191c0878df4800705ec494802d005e025404f808b02ea05fc0038109018a021c00185e1246a01ec235835f014603a4250917b05fe0204012866b047e014c05340038212027c0bf8007005e191c01b810f0092295c73582290005019603e805f8232020a020c0710036113c01980cb01223ea200ec01d02ce05646f040218042010466f4021804236440ac8d8e80bb01d48f940599f5a020a027cd791afe05946bd403b8106010c01d87a1065d005e00b804f1cc60564732404f82d2059c734404199c60594670403b808a00d40ba817720f6370c47d400b80163ac469981671d3900d60228175022a008e02883fb0a72048c089800100ee2ea404640198bfa0062010c16702d2364a00eccf102ca33b200bcd071a0a0594685400f8152041a003c02d005e02cc00b8007001e021400e806d004205ec0ba809f06e6120c0028023006a04646ed40358136014c0a78d8d1cba391c15a8317091601ba011c0230b260102011c5c11f9615bc8d7805e804300b4027800e803b00b400780850166042c2e1400f802a02f4016802f002e001c007812b022600f4876802100ca14d478f876f14e1003e0958113003a00ac33580bd20f600f48768627015e42643b78053001638fc67f80351a65001e00b802d000e003c04f812a801f001c016800f008a008601e83fa801f001c01d8017005e14e429a800f022a044c00e8021005604cc2128573020243ec3134007802e00ec03680b3005e00b4042805902f605d404f805d0ad646bc2b7805f000e38e4011808f0155017e1908d6f1c56398411482e1148d0166016804f810a02cc083403b802e00b401d85c3019a041404f815d02a604e408a8113009e02c201dc01700b21d041db803b06c2017c05e808b02ea027c297405f87b2009c3a0802f005a00f41fd8133015605d4080811480b3005c016805520f600f476e90ed001e0454089806501aa0314080805f0302132c91984c480ab00b402240418c96026c020401782fe0454089802d01ae034400b835706a60d340f58055088a38c411f83fb00b214d478f8029028e02645384029805203aa02ac01706ae05fc0168055005201f202ac5c30179005e0bf811501a2035c016801720f6027488b83550501005e0bf811501ae00b400b844500ce02f402a801280cf005c0bf8115088a019c30f808280cf05fc05e401782fe0454068817d1252044c0bb802f005a0274718823f07f60194033804d002e0d3c02f86270f4202ea02fc02f0249005e29a83591c5a095403c90991e66189c02f8017027d019e016817f022a03441fd8535047e38c40be8929022602dc0bb8339005e0d541a4923d1e3e3d4c03390a116a6274459484dd045e28b202fc00b1b2a35cc75e8d3300be38fa059c02d002a02a60c1815b19d90166016800f00b2019630d80ae80b300b400780a900b202f483d806504aa096c1a7912680cb00b483d80a900b2003c3068115022600f400d80d50f420fec003829f14ae01940088fac815300b4007860d015a021405440af9bc633cc0b38df08017002c69181591d2d02b62c98012815303e405f860f0151029e74b8eb102be3a12052c35700ad01d612c8172807f00fc10a4031803601d2003c031000d028e08180068143038400340338066001a04ecb15000d026e0a0800681270774003408d8262001a044c12d000d00de01b80068047008c00340838a42001a03fc72d000d01f6931800680eb4344003406d9dde001a032c71b000d018680f800680873e1c00340399e4a001a017c4b1000d00b625a800680571a5400340298d36001a013c699000d008628c800680371384003401782aa001a00ac007001e3e92008c135000d003e00384e11f0e04240bc400d9f4a001a005c16502d234b2003c007002a00e2003c06500fa050c0068151000e026c01c80db001600ec08b400b800e054403f801106a64454005800f01bd004603e80c701ba0eb4003815101b6026c008872f0f4e0e4c33980a5058e055c372807504ba001c01c80170d3a03ec30490b8802f001c017400d800e026c0a880f70019003e00780070036082c104853500aa005c0f7812e8037003c003809b007200943b780a119d2) (ReplayFast.packedGroup 3 0x812002c34d000a00c403f80d2800b0004006802d0062000c003800506a60d5c1a680a50b86044c04990e903da4484102812100a6002a002c00d005a00041ec8027000a027c0b5814b0105001600483d9004e0034003802d0062000c2e18035001e404c3358005027e014c00f8292801f0604000920d21fe2122004c00d005a00c4001817b02e2044c00485c3001e1e84041400f87b2009c3b7901300a619ac0054009801a05ec016816b010a003a000c00d0002386c0be80c080030024006802d000200441dc8031000601f47658013079e005c019809d04ca41ec14240178b9e016c0468069012e028411340139e06)) (q (ReplayFast.packedGroup 2 0x194016802f02ea0054000806300fa00b4001800500aa012c07f907b0086020c7d9804100e242645dc4005805a017a001c001000601f47f2869e800300141ec800d005a00040ba80368003000c0068027000e000400480591ee10026006802d000a001c0a6802e800f003401680650089001600280310126) (ReplayFast.packedGroup 0 0xd005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24359 : (runProg 6 (evenMask 217) (s24359,get4 s24359 0) p24359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h76 h80 h88 h99 h102 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s24359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4190,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z968,(R Z5240 u106 106),Z968,Z968⟩,⟨(R Z1788 u39 39),(R (R Z6298 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2829 103),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R Z4527 u106 106),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1140,(R (R Z5428 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2191,Z6520,Z2191,Z2191⟩,⟨(R Z3182 u64 64),(R Z7744 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4799 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,(R Z5688 u106 106),Z1358,Z1358⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6815,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3495⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5087,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1501 29),Z5976,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2577 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4252,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z996 24),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1831,(R (R Z6336 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2868,Z7515,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z185 76),(R Z4659 u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1193,(R (R (R Z5491 u60 60) u106 106) u124 124),Z1193,Z1193⟩,⟨(R Z2240 u99 99),(R Z6576 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7797 u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R (R Z5740 u60 60) u124 124),Z1391,Z1391⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6853 u99 99),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3596⟩,⟨⟨(R Z695 u16 16),Z5116,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨Z2628,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2628,Z2628⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4341 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z5335,Z1019,Z1019⟩,⟨(R (R Z1894 u38 38) u39 39),Z6376,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2970 u60 60),Z7558,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z275,(R (R (R Z4723 u60 60) u124 124) u126 126),Z275,Z275⟩,⟨(R u24 Z1219 24),(R (R Z5548 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2314 109),Z6630,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7843,Z3339,Z3339⟩⟩,⟨⟨(R Z510 u106 106),(R Z4858 u8 8),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1424,Z5782,Z1424,Z1424⟩,⟨(R u113 Z2512 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z6088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2678 u124 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4425,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),(R Z5397 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z6424,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨Z3043,Z7694,Z3043,Z3043⟩⟩,⟨⟨Z294,(R Z4770 u8 8),Z294,Z294⟩,⟨Z1321,(R (R Z5605 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6771 u104 104),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3422⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),(R Z5855 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3737⟩,⟨⟨Z920,(R (R Z5205 u60 60) u124 124),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6200 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2773,(R (R (R Z7455 u16 16) u80 80) u99 99),Z2773,Z2773⟩,(R (R (R Z4040 u8 8) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4210,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z983,(R (R Z5255 u60 60) u124 124),Z983,Z983⟩,⟨Z1819,(R (R Z6310 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u103 Z2833 103),(R (R Z7480 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4543 u60 60) u124 124),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1145 u88 88),Z5437,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2205,(R Z6536 u99 99),Z2205,Z2205⟩,⟨Z3237,Z7748,Z3237,Z3237⟩⟩,⟨⟨Z380,(R Z4803 u8 8),Z380,Z380⟩,⟨Z1363,Z5694,Z1363,Z1363⟩,⟨Z2440,Z6832,Z2440,Z2440⟩,Z3505⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5092,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5992,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),Z7314,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4261,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1000 24),(R (R Z5304 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1835,(R (R Z6343 u16 16) u80 80),Z1835,Z1835⟩,⟨(R (R Z2890 u88 88) u104 104),Z7524,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z194,(R Z4671 u106 106),Z194,Z194⟩,⟨(R Z1197 u88 88),(R Z5501 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2244,(R Z6586 u99 99),Z2244,Z2244⟩,⟨Z3317,(R Z7801 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4828 u8 8),Z459,Z459⟩,⟨Z1401,(R (R Z5747 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u49 Z2495 49),(R Z6859 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3616⟩,⟨⟨(R Z719 u80 80),Z5126,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z6050,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2651,(R (R Z7408 u16 16) u80 80),Z2651,Z2651⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5342,Z1029,Z1029⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z6386,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7582,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4728 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1260 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3355⟩,⟨⟨Z529,(R Z4864 u8 8),Z529,Z529⟩,⟨(R u76 Z1442 76),(R Z5839 u106 106),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2516 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R Z6098 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2693 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4460 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),Z6436,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3047 u124 124),(R Z7706 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z4781 u8 8) u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1329,(R (R Z5614 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u45 Z2383 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3451⟩,⟨⟨Z556,Z5060,Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3758⟩,⟨⟨Z926,Z5212,Z926,Z926⟩,⟨Z1712,(R (R Z6234 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2787,(R (R (R Z7459 u16 16) u80 80) u99 99),Z2787,Z2787⟩,(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4234,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,(R Z5266 u126 126),Z988,Z988⟩,⟨Z1823,(R (R (R Z6316 u16 16) u80 80) u99 99),Z1823,Z1823⟩,⟨Z2846,(R (R Z7486 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z175 76),Z4552,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1149 24),(R Z5457 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨Z3261,(R (R Z7769 u99 99) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4812 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1369,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1369,Z1369⟩,⟨(R (R Z2459 u16 16) u64 64),Z6841,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3559⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5099 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R Z6000 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2591 49),(R Z7364 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4298,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1004,Z1004⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨(R u113 Z2921 113),(R Z7534 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4699 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),(R (R Z5507 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u76 Z2275 76),(R Z6604 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3321,(R Z7806 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z477,(R Z4837 u8 8),Z477,Z477⟩,⟨Z1408,(R Z5752 u126 126),Z1408,Z1408⟩,⟨(R u49 Z2504 49),Z6871,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3632⟩,⟨⟨(R Z747 u16 16),(R Z5141 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R Z6066 u99 99),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2660,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2660,Z2660⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),Z5357,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2023 103),Z6408,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3016,(R Z7606 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u102 Z286 102),(R Z4751 u8 8),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1286 93),Z5580,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6676,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3373⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4887 u8 8) u106 106) u126 126),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1450,(R Z5846 u106 106),Z1450,Z1450⟩,⟨(R u113 Z2521 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩,⟨⟨Z883,(R (R Z5187 u60 60) u124 124),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6136 u99 99),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2749,(R (R Z7447 u16 16) u80 80),Z2749,Z2749⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4494,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),(R (R Z5412 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2151,Z6496,Z2151,Z2151⟩,⟨Z3051,(R Z7731 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z331,(R Z4785 u8 8),Z331,Z331⟩,⟨Z1344,(R (R Z5640 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u45 Z2395 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3460⟩,⟨⟨(R u76 Z595 76),Z5067,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z7269 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩,⟨⟨Z933,(R Z5228 u106 106),Z933,Z933⟩,⟨(R Z1735 u38 38),Z6244,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2811 u39 39),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4244 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z5274 u60 60) u124 124),Z992,Z992⟩,⟨Z1827,(R (R Z6324 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u24 Z2853 24),Z7494,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z180,(R (R Z4580 u60 60) u124 124),Z180,Z180⟩,⟨Z1186,(R (R Z5470 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2236 u99 99),Z6564,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3300,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u1 Z414 1),(R Z4816 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5734 u106 106),Z1381,Z1381⟩,⟨Z2473,(R (R Z6848 u99 99) u104 104),Z2473,Z2473⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5112 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z6012,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2612 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4310,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1008 24),(R Z5320 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6362,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2942,Z7550,Z2942,Z2942⟩⟩,⟨⟨Z255,(R (R Z4711 u60 60) u124 124),Z255,Z255⟩,⟨(R u24 Z1210 24),(R Z5535 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2297 45),(R Z6616 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R Z7832 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4847 u8 8) u126 126),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1413,Z5775,Z1413,Z1413⟩,⟨(R u113 Z2508 113),Z6881,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩,⟨⟨(R Z772 u80 80),Z5152,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z6078,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2673,(R (R Z7420 u16 16) u80 80),Z2673,Z2673⟩,Z3883⟩⟩,⟨⟨⟨Z87,(R (R Z4412 u60 60) u124 124),Z87,Z87⟩,⟨(R Z1040 u88 88),(R Z5375 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z6416 u99 99),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z3037,Z7624,Z3037,Z3037⟩⟩,⟨⟨Z290,(R Z4762 u8 8),Z290,Z290⟩,⟨(R u93 Z1299 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2333 45),(R Z6712 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3385⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1461 u124 124),(R (R (R (R Z5850 u60 60) u106 106) u124 124) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2525 49),Z7093,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3725⟩,⟨⟨Z904,Z5193,Z904,Z904⟩,⟨(R (R Z1657 u80 80) u88 88),Z6180,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u102 Z2763 102),(R (R Z7451 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4503 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R Z5417 u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2158,Z6508,Z2158,Z2158⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7738 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4795 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1354,(R (R Z5651 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2412 109),Z6803,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3467⟩,⟨⟨(R u76 Z605 76),Z5073,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1497 93),Z5968,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7298 u16 16) u80 80) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩,⟨⟨Z959,Z5234,Z959,Z959⟩,⟨(R u102 Z1757 102),Z6280,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u103 Z2821 103),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4200,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨Z1789,(R (R Z6300 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u103 Z2830 103),(R (R Z7476 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z164 u8 8),Z4531,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),Z5430,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2197,Z6524,Z2197,Z2197⟩,⟨Z3211,(R Z7745 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u103 Z345 103),(R Z4800 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,(R Z5689 u106 106),Z1359,Z1359⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6817 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3496⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5088,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2578 49),Z7307,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,Z5298,Z997,Z997⟩,⟨Z1832,(R (R Z6340 u16 16) u80 80),Z1832,Z1832⟩,⟨Z2871,Z7516,Z2871,Z2871⟩⟩,⟨⟨Z186,(R (R (R Z4662 u60 60) u106 106) u124 124),Z186,Z186⟩,⟨Z1194,(R Z5493 u106 106),Z1194,Z1194⟩,⟨(R Z2241 u99 99),(R Z6578 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3314 u126 126),(R Z7798 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4824 u8 8) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5742,Z1394,Z1394⟩,⟨(R u49 Z2490 49),(R Z6854 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩,⟨⟨Z696,(R Z5120 u106 106),Z696,Z696⟩,⟨(R u29 Z1554 29),Z6036,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2647,(R (R Z7404 u16 16) u80 80),Z2647,Z2647⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4357 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5337 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u102 Z1968 102),Z6378,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7564,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z276,(R (R (R Z4724 u60 60) u124 124) u126 126),Z276,Z276⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5568 u106 106),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u109 Z2316 109),Z6632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z7849,Z3351,Z3351⟩⟩,⟨⟨Z512,(R (R Z4861 u8 8) u106 106),Z512,Z512⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5783 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u113 Z2513 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z6092,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2679 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4454,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R Z5399 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z3044,(R (R Z7697 u99 99) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z300,(R Z4773 u8 8),Z300,Z300⟩,⟨Z1322,(R Z5606 u126 126),Z1322,Z1322⟩,⟨(R u109 Z2359 109),Z6773,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3424⟩,⟨⟨Z551,(R (R Z4903 u8 8) u126 126),Z551,Z551⟩,⟨(R u93 Z1486 93),Z5856,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩,⟨⟨Z921,(R Z5206 u126 126),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2776 102),(R (R (R Z7456 u16 16) u80 80) u99 99),(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R (R Z4042 u8 8) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4211,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z984,(R Z5256 u126 126),Z984,Z984⟩,⟨Z1820,(R (R Z6312 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2835,(R (R Z7481 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4544 u60 60) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1146,(R (R Z5440 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2209,(R Z6538 u104 104),Z2209,Z2209⟩,⟨Z3242,Z7749,Z3242,Z3242⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4806 u8 8) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1364,Z5697,Z1364,Z1364⟩,⟨(R Z2456 u64 64),Z6833,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3506⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5095 u106 106),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1506 29),(R Z5994 u99 99),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2588 49),(R Z7323 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4262,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1001 24),Z5306,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1836,(R (R Z6344 u16 16) u80 80),Z1836,Z1836⟩,⟨(R (R Z2891 u88 88) u104 104),Z7528,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4682 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z5502,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2247,(R Z6588 u99 99),Z2247,Z2247⟩,⟨Z3318,(R (R Z7802 u64 64) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z465,(R Z4834 u8 8),Z465,Z465⟩,⟨Z1404,(R Z5748 u126 126),Z1404,Z1404⟩,⟨(R u49 Z2497 49),(R Z6860 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3618⟩,⟨⟨(R Z720 u80 80),(R (R Z5135 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z6052,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2652 u60 60),(R (R Z7409 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R (R Z5349 u60 60) u124 124),Z1030,Z1030⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6388,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2999,Z7590,Z2999,Z2999⟩⟩,⟨⟨(R u102 Z283 102),(R Z4730 u126 126),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u29 Z1261 29),Z5577,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2321 109),Z6660,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩,⟨⟨Z530,(R (R (R Z4865 u8 8) u60 60) u124 124),Z530,Z530⟩,⟨Z1444,(R (R (R Z5840 u60 60) u106 106) u124 124),Z1444,Z1444⟩,⟨(R u113 Z2517 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5181 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u113 Z2708 113),(R (R (R Z7444 u16 16) u80 80) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4462 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5408,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2128 109),Z6440,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3048 u124 124),(R Z7709 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z328,(R (R Z4782 u8 8) u126 126),Z328,Z328⟩,⟨Z1330,(R Z5634 u106 106),Z1330,Z1330⟩,⟨(R u45 Z2385 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3452⟩,⟨⟨Z557,Z5062,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),Z7208,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩,⟨⟨Z930,(R Z5215 u106 106),Z930,Z930⟩,⟨Z1726,(R (R Z6236 u16 16) u80 80),Z1726,Z1726⟩,⟨Z2796,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),Z2796,Z2796⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4238,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z5267,Z989,Z989⟩,⟨Z1824,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1824,Z1824⟩,⟨(R u24 Z2847 24),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4563 u106 106),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1154 24),Z5459,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2218,Z6546,Z2218,Z2218⟩,⟨Z3263,(R (R Z7772 u99 99) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4813 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R (R Z5706 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R Z2460 u16 16) u64 64),Z6842,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5100 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z6004,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2602 113),(R Z7371 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4302 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5311 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1859,Z6352,Z1859,Z1859⟩,⟨(R u113 Z2927 113),(R Z7536 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4700 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1205 24),(R (R Z5518 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u76 Z2277 76),(R Z6606 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3323,(R (R Z7807 u64 64) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z478,(R (R Z4842 u8 8) u106 106),Z478,Z478⟩,⟨Z1409,(R Z5768 u106 106),Z1409,Z1409⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩,⟨⟨(R Z748 u16 16),(R (R Z5145 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R Z6068 u99 99),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2661,(R (R Z7416 u16 16) u80 80),Z2661,Z2661⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4406,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),(R (R Z5360 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),Z6410,(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104)⟩,⟨Z3017,Z7618,Z3017,Z3017⟩⟩,⟨⟨Z287,(R Z4752 u8 8),Z287,Z287⟩,⟨(R u93 Z1287 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,Z3375⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1451 76),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2522,Z7082,Z2522,Z2522⟩,Z3715⟩,⟨⟨Z894,(R Z5188 u126 126),Z894,Z894⟩,⟨(R Z1654 u88 88),(R Z6138 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2752,(R (R Z7448 u16 16) u80 80),Z2752,Z2752⟩,(R (R Z4023 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,Z5414,Z1105,Z1105⟩,⟨Z2152,(R Z6498 u99 99),Z2152,Z2152⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7733 u99 99) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z332,(R Z4786 u8 8),Z332,Z332⟩,⟨Z1347,(R (R Z5644 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u45 Z2398 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3462⟩,⟨⟨(R u76 Z599 76),Z5068,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1494 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2554 113),Z7281,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩,⟨⟨Z934,Z5229,Z934,Z934⟩,⟨Z1736,Z6252,Z1736,Z1736⟩,⟨(R Z2812 u39 39),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,(R (R Z4177 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4246 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5275 u126 126),Z993,Z993⟩,⟨Z1828,(R (R Z6326 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u24 Z2856 24),Z7495,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4584 u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1187,Z5472,Z1187,Z1187⟩,⟨(R Z2237 u99 99),(R (R Z6570 u99 99) u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3310,(R (R Z7781 u64 64) u99 99),Z3310,Z3310⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4819 u8 8) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,(R (R (R Z5735 u60 60) u106 106) u124 124),Z1382,Z1382⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6849 u99 99),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3589⟩,⟨⟨Z671,(R Z5113 u126 126),Z671,Z671⟩,⟨(R u93 Z1531 93),Z6016,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2614 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z5322,Z1009,Z1009⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6366 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2946,Z7552,Z2946,Z2946⟩⟩,⟨⟨Z264,(R (R Z4712 u60 60) u124 124),Z264,Z264⟩,⟨(R u24 Z1212 24),Z5537,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2302 45),(R Z6620 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,Z7833,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z496 76),(R Z4848 u8 8),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1414,(R (R Z5776 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u113 Z2509 113),(R Z6882 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩,⟨⟨(R Z773 u80 80),(R (R Z5154 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z6080,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2675 u124 124),(R (R Z7421 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3885⟩⟩,⟨⟨⟨Z88,(R Z4414 u126 126),Z88,Z88⟩,⟨(R Z1041 u88 88),Z5376,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),(R Z6418 u104 104),(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨Z3038,Z7630,Z3038,Z3038⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1304,(R Z5601 u106 106),Z1304,Z1304⟩,⟨(R u45 Z2335 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1468 29),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2526 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3729⟩,⟨⟨Z905,Z5195,Z905,Z905⟩,⟨(R (R Z1658 u80 80) u88 88),Z6184,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2764,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2764,Z2764⟩,(R (R (R Z4037 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4504 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5421,Z1128,Z1128⟩,⟨Z2159,Z6510,Z2159,Z2159⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7740 u64 64) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4796 u8 8) u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,(R (R Z5660 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6809 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3488⟩,⟨⟨(R u76 Z606 76),Z5075,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1498 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3774⟩,⟨⟨Z960,Z5235,Z960,Z960⟩,⟨(R Z1762 u106 106),Z6288,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2822,(R (R Z7468 u16 16) u80 80),Z2822,Z2822⟩,(R Z4184 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4204,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z979,(R (R Z5244 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1791 u39 39),(R (R Z6306 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2831,(R (R Z7477 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4541 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u88 88),Z5432,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2198,Z6528,Z2198,Z2198⟩,⟨(R Z3234 u64 64),(R Z7746 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4801 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2424 109),(R Z6830 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3498⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5089,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1503 29),Z5988,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2579 49),Z7309,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4256,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R (R Z5300 u60 60) u124 124),Z998,Z998⟩,⟨Z1833,(R (R Z6341 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2877,Z7517,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1195 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2242,(R Z6580 u99 99),Z2242,Z2242⟩,⟨(R Z3315 u124 124),(R Z7799 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4825 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨(R u49 Z2492 49),(R Z6856 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3614⟩,⟨⟨Z714,Z5123,Z714,Z714⟩,⟨(R u29 Z1555 29),Z6046,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2649 u60 60),(R (R Z7405 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4358 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,Z5339,Z1024,Z1024⟩,⟨(R u102 Z1969 102),Z6380,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7565 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4726 u60 60) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1254,(R (R (R Z5569 u60 60) u106 106) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z6636,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R Z7851 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z524,(R Z4862 u8 8),Z524,Z524⟩,⟨Z1440,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1440,Z1440⟩,⟨(R u113 Z2514 113),Z6956,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5176 u106 106) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z6094,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2680 u124 124),(R (R Z7439 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4458 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3045,(R Z7699 u99 99),Z3045,Z3045⟩⟩,⟨⟨Z314,(R (R Z4777 u8 8) u106 106),Z314,Z314⟩,⟨Z1323,Z5607,Z1323,Z1323⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3427⟩,⟨⟨Z554,Z5057,Z554,Z554⟩,⟨(R u93 Z1487 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3741⟩,⟨⟨Z922,Z5207,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6224,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2779 102),(R (R (R Z7457 u16 16) u80 80) u99 99),(R u102 Z2779 102),(R u102 Z2779 102)⟩,(R (R Z4044 u8 8) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4228 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,(R Z5261 u106 106),Z985,Z985⟩,⟨Z1821,(R (R (R Z6313 u16 16) u80 80) u99 99),Z1821,Z1821⟩,⟨Z2840,(R (R Z7484 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z173,(R Z4545 u126 126),Z173,Z173⟩,⟨(R Z1147 u88 88),(R Z5441 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2210,(R Z6540 u104 104),Z2210,Z2210⟩,⟨Z3258,Z7750,Z3258,Z3258⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4809 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1365,(R (R Z5699 u60 60) u124 124),Z1365,Z1365⟩,⟨(R Z2457 u16 16),(R Z6839 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5096,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5996 u99 99),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2589 49),Z7343,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),(R (R Z5307 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1837,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7532 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4683 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2253,(R Z6592 u99 99),Z2253,Z2253⟩,⟨Z3319,(R Z7803 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z466,(R (R (R Z4835 u8 8) u60 60) u124 124),Z466,Z466⟩,⟨Z1406,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1406,Z1406⟩,⟨(R u49 Z2500 49),(R Z6861 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3619⟩,⟨⟨(R Z721 u80 80),(R Z5136 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z6060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2653 u60 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R Z5350 u126 126),Z1031,Z1031⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6392,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z3011,(R Z7599 u99 99),Z3011,Z3011⟩⟩,⟨⟨Z284,(R Z4731 u126 126),Z284,Z284⟩,⟨Z1278,(R (R Z5578 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨Z531,(R Z4867 u8 8),Z531,Z531⟩,⟨(R u76 Z1445 76),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2518 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5182,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6130,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2731 u101 101),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2731 u101 101),(R Z2731 u101 101)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4466,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5409 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z2133 u106 106),Z6444,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),Z7712,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z329,(R Z4783 u8 8),Z329,Z329⟩,⟨Z1333,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1333,Z1333⟩,⟨(R u45 Z2386 45),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨Z564,Z5063,Z564,Z564⟩,⟨(R u93 Z1491 93),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),(R Z7240 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩,⟨⟨Z931,Z5217,Z931,Z931⟩,⟨(R Z1733 u38 38),Z6238,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2802,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2802,Z2802⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4242 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),(R Z5270 u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1825,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1825,Z1825⟩,⟨(R u24 Z2850 24),Z7490,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u76 Z178 76),Z4568,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1155 24),(R (R Z5461 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2219,Z6548,Z2219,Z2219⟩,⟨Z3298,(R (R Z7773 u99 99) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4814 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1376,Z5711,Z1376,Z1376⟩,⟨(R (R Z2461 u16 16) u64 64),Z6843,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5105,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6006,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2603 113),Z7386,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4304 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1006 24),(R Z5312 u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1860,Z6358,Z1860,Z1860⟩,⟨(R u113 Z2934 113),Z7546,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z244 u101 101),(R Z4702 u126 126),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u24 Z1206 24),Z5526,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u76 Z2286 76),(R Z6608 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3325,(R Z7808 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z483 u12 12),(R Z4845 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1410,(R Z5770 u106 106),Z1410,Z1410⟩,⟨(R u113 Z2506 113),(R Z6873 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3635⟩,⟨⟨Z750,(R Z5146 u126 126),Z750,Z750⟩,⟨(R u29 Z1569 29),(R Z6070 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2664,(R (R Z7417 u16 16) u80 80),Z2664,Z2664⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4410 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z5368,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),Z6412,(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104)⟩,⟨Z3018,Z7620,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z288 102),(R Z4754 u8 8),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1292 93),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2330 45),Z6696,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3382⟩,⟨⟨(R u76 Z542 76),(R (R Z4892 u8 8) u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1453 76),(R (R Z5848 u106 106) u126 126),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u49 Z2523 49),(R Z7086 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩,⟨⟨Z900,(R (R (R Z5190 u60 60) u124 124) u126 126),Z900,Z900⟩,⟨(R Z1655 u80 80),Z6146,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2755 u38 38),(R (R Z7449 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4501 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2156,(R Z6500 u99 99),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7734 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4789 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1348,(R (R Z5647 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3463⟩,⟨⟨(R u76 Z600 76),(R (R Z5070 u60 60) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),(R Z7291 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3767⟩,⟨⟨Z936,Z5230,Z936,Z936⟩,⟨(R u102 Z1750 102),(R Z6258 u99 99),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u103 Z2816 103),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4248 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z994 24),(R Z5292 u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1829,(R (R Z6328 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u24 Z2859 24),Z7498,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u76 Z182 76),Z4588,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1191,(R Z5488 u106 106),Z1191,Z1191⟩,⟨Z2238,(R (R Z6572 u99 99) u104 104),Z2238,Z2238⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7785 u99 99),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z429,(R Z4820 u8 8),Z429,Z429⟩,⟨Z1383,(R (R Z5736 u106 106) u126 126),Z1383,Z1383⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6850 u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3591⟩,⟨⟨(R Z693 u16 16),Z5114,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z6020,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,Z5326,Z1017,Z1017⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6368 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2952,Z7554,Z2952,Z2952⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4714 u126 126),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1214 24),(R (R Z5539 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u45 Z2312 45),(R Z6624 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,Z7840,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z497 76),(R Z4855 u8 8),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1415,(R (R Z5780 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u113 Z2510 113),(R Z6883 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩,⟨⟨(R Z774 u80 80),(R Z5155 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1583 93),Z6084,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2676 u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4418,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z5378,Z1042,Z1042⟩,⟨Z2047,(R Z6420 u104 104),Z2047,Z2047⟩,⟨Z3041,(R Z7688 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4766 u8 8) u126 126),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1307,Z5602,Z1307,Z1307⟩,⟨(R u45 Z2336 45),Z6766,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3408⟩,⟨⟨(R u76 Z546 76),(R Z4900 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1483 29),Z5853,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2527 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩,⟨⟨Z906,Z5198,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2770 102),(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩,(R (R (R Z4038 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4508 u126 126),Z141,Z141⟩,⟨Z1138,(R Z5424 u106 106),Z1138,Z1138⟩,⟨Z2162,Z6512,Z2162,Z2162⟩,⟨(R Z3180 u64 64),(R Z7741 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4797 u8 8) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1356,Z5667,Z1356,Z1356⟩,⟨(R u109 Z2420 109),(R Z6810 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3489⟩,⟨⟨(R u76 Z607 76),Z5084,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1499 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2575,(R (R Z7300 u16 16) u80 80),Z2575,Z2575⟩,Z3793⟩,⟨⟨Z962,Z5236,Z962,Z962⟩,⟨(R Z1786 u39 39),(R (R Z6294 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z7471 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,Z5246,Z980,Z980⟩,⟨Z1818,(R (R Z6308 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u103 Z2832 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4542 u60 60) u124 124),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1144 u88 88),(R Z5436 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2199,(R Z6534 u99 99),Z2199,Z2199⟩,⟨(R Z3235 u64 64),(R (R Z7747 u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z347,(R Z4802 u8 8),Z347,Z347⟩,⟨Z1362,(R Z5692 u106 106),Z1362,Z1362⟩,⟨Z2435,(R Z6831 u104 104),Z2435,Z2435⟩,Z3500⟩,⟨⟨(R u76 Z615 76),Z5090,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1504 29),Z5990,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2586 49),(R Z7311 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z5302,Z999,Z999⟩,⟨Z1834,(R (R Z6342 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7522 u99 99),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z190,(R (R (R Z4664 u60 60) u106 106) u124 124),Z190,Z190⟩,⟨(R Z1196 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2243,(R Z6584 u99 99),Z2243,Z2243⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7800 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z455,(R Z4826 u8 8),Z455,Z455⟩,⟨Z1396,(R (R Z5744 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u49 Z2493 49),(R Z6857 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3615⟩,⟨⟨(R Z718 u80 80),(R (R Z5124 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z6048,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2650 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4360 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z5341,Z1025,Z1025⟩,⟨(R u102 Z1970 102),Z6384,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7578,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z281,(R (R Z4727 u60 60) u124 124),Z281,Z281⟩,⟨(R u29 Z1255 29),Z5572,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),Z6648,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3353⟩,⟨⟨Z525,(R Z4863 u8 8),Z525,Z525⟩,⟨Z1441,(R (R Z5787 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u113 Z2515 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5178,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z6096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2682 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4459 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5404,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),Z6432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3046 u124 124),(R Z7705 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z317,(R Z4780 u8 8),Z317,Z317⟩,⟨Z1327,(R Z5610 u106 106),Z1327,Z1327⟩,⟨Z2382,(R (R Z6780 u16 16) u80 80),Z2382,Z2382⟩,Z3430⟩,⟨⟨Z555,Z5059,Z555,Z555⟩,⟨(R u93 Z1488 93),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩,⟨⟨Z923,Z5209,Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2782 u126 126),(R (R (R Z7458 u16 16) u80 80) u99 99),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4232,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z986,(R (R Z5265 u60 60) u124 124),Z986,Z986⟩,⟨Z1822,(R (R (R Z6314 u16 16) u80 80) u99 99),Z1822,Z1822⟩,⟨(R u24 Z2844 24),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z174,Z4550,Z174,Z174⟩,⟨Z1148,Z5453,Z1148,Z1148⟩,⟨Z2211,Z6542,Z2211,Z2211⟩,⟨Z3260,(R Z7753 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4810 u8 8) u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1368,(R (R Z5702 u60 60) u124 124),Z1368,Z1368⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6840 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3555⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5098,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5998 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2590 49),(R (R Z7362 u99 99) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R Z5308 u126 126),Z1003,Z1003⟩,⟨Z1838,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2895 49),(R Z7533 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4684 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1202 24),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6596 u99 99),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3320,(R Z7804 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z476,(R (R Z4836 u8 8) u126 126),Z476,Z476⟩,⟨Z1407,(R (R Z5751 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u49 Z2502 49),Z6863,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3620⟩,⟨⟨(R Z746 u16 16),Z5137,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),Z6062,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2654 u60 60),(R (R Z7413 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,Z5353,Z1035,Z1035⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6394,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z3012,(R Z7605 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z285,(R Z4732 u126 126),Z285,Z285⟩,⟨(R u93 Z1281 93),(R Z5579 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3372⟩,⟨⟨(R Z536 u12 12),(R (R (R (R Z4886 u8 8) u60 60) u106 106) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1447 76),(R (R Z5845 u106 106) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,(R Z6134 u99 99),Z1645,Z1645⟩,⟨Z2734,(R (R Z7446 u16 16) u80 80),Z2734,Z2734⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4476,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),Z5411,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2150,(R Z6448 u64 64),Z2150,Z2150⟩,⟨(R Z3050 u124 124),Z7718,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4784 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1335,Z5639,Z1335,Z1335⟩,⟨(R u45 Z2394 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3458⟩,⟨⟨(R u76 Z593 76),(R Z5066 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1492 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),Z7254,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩,⟨⟨Z932,(R (R Z5219 u60 60) u124 124),Z932,Z932⟩,⟨(R Z1734 u38 38),Z6242,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2810 u39 39),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4243 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z5272,Z991,Z991⟩,⟨Z1826,(R (R Z6322 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2852,(R Z7492 u99 99),Z2852,Z2852⟩⟩,⟨⟨Z179,(R (R Z4577 u60 60) u124 124),Z179,Z179⟩,⟨(R u24 Z1158 24),(R Z5466 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2225,Z6560,Z2225,Z2225⟩,⟨Z3299,(R (R Z7774 u99 99) u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u1 Z408 1),(R Z4815 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5714 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2467,Z6845,Z2467,Z2467⟩,Z3582⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5111,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6008,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2605 113),(R Z7396 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4306 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1007 24),Z5317,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1864,Z6360,Z1864,Z1864⟩,⟨(R u113 Z2939 113),Z7549,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z247,(R (R Z4710 u60 60) u124 124),Z247,Z247⟩,⟨(R u24 Z1208 24),(R (R Z5529 u60 60) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6612 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3327,(R (R Z7817 u64 64) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1411,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1411,Z1411⟩,⟨(R u113 Z2507 113),Z6875,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨(R Z771 u80 80),Z5147,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z6074,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2667,(R (R Z7418 u16 16) u80 80),Z2667,Z2667⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4411 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,(R (R Z5370 u60 60) u124 124),Z1039,Z1039⟩,⟨(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R Z6414 u99 99),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104)⟩,⟨(R Z3023 u60 60),(R Z7622 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4756 u8 8),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1293 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2332 45),Z6704,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3384⟩,⟨⟨(R u76 Z543 76),(R Z4893 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1456 76),(R Z5849 u106 106),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u49 Z2524 49),Z7088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩,⟨⟨Z901,(R (R Z5191 u60 60) u124 124),Z901,Z901⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6174 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2757 u38 38),(R (R Z7450 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4502 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),(R (R Z5416 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2157,(R Z6504 u104 104),Z2157,Z2157⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7736 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z334,(R (R Z4792 u8 8) u106 106),Z334,Z334⟩,⟨Z1353,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1353,Z1353⟩,⟨(R u109 Z2411 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3465⟩,⟨⟨(R u76 Z601 76),(R Z5071 u126 126),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1496 93),Z5956,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2556 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3771⟩,⟨⟨Z941,(R (R Z5232 u60 60) u124 124),Z941,Z941⟩,⟨(R u102 Z1751 102),(R Z6260 u99 99),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u103 Z2819 103),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4250,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),(R Z5294 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1830,(R (R Z6330 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2867,(R Z7500 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z184 76),(R Z4657 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1192,(R Z5490 u106 106),Z1192,Z1192⟩,⟨(R Z2239 u99 99),(R Z6574 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7794 u99 99),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4822 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5737 u106 106),Z1388,Z1388⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6851 u99 99),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3595⟩,⟨⟨(R Z694 u16 16),Z5115,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z6024,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2626 u99 99),(R (R (R Z7402 u16 16) u80 80) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z5330,Z1018,Z1018⟩,⟨(R (R Z1869 u99 99) u104 104),Z6375,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2965,Z7555,Z2965,Z2965⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4722 u60 60) u124 124) u126 126),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1216 24),(R Z5540 u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2313 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R Z7842 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1418,(R Z5781 u126 126),Z1418,Z1418⟩,⟨(R u113 Z2511 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3645⟩,⟨⟨Z830,Z5156,Z830,Z830⟩,⟨(R u93 Z1590 93),Z6086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2677,(R (R (R Z7435 u16 16) u80 80) u99 99),Z2677,Z2677⟩,(R (R Z3963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4420,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z5379 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6422,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z3042,Z7690,Z3042,Z3042⟩⟩,⟨⟨(R u102 Z293 102),(R Z4767 u8 8),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1310,Z5604,Z1310,Z1310⟩,⟨(R u45 Z2339 45),(R Z6770 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3417⟩,⟨⟨(R u76 Z547 76),(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7193 u16 16) u80 80) u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨Z907,Z5203,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6198 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2772 102),(R (R (R Z7454 u16 16) u80 80) u99 99),(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R (R (R Z4039 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4510,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1139,Z5426,Z1139,Z1139⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨(R Z3181 u64 64),(R Z7742 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4798 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1357,(R (R Z5669 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2421 109),Z6812,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3491⟩,⟨⟨(R u76 Z611 76),(R (R Z5085 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u49 Z2576 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨Z967,Z5237,Z967,Z967⟩,⟨(R Z1787 u39 39),(R (R Z6296 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2827 103),(R (R Z7472 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24359 ok24359)
