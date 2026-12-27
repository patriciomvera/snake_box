import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35237 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 134154915053656) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1080943083728535568) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1080980466318344232) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 82472767504396) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869319544422404) (lf 10200834072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046766601) (lf 105563317338136) (lf 7046766601) (lf 7046766601)) (node (lf 127007083520135) (lf 7379562416274619760686) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307833233580) (lf 82473304375316) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6420178585566483398790) (lf 12080930868) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583686673) (lf 7822239228152575868956) (lf 7583686673) (lf 7583686673)) (node (lf 14295916691) (lf 954863182332723254) (lf 14295916691) (lf 14295916691)) (node (lf 16577872102) (lf 118758262374436) (lf 16577872102) (lf 16577872102))) (node (node (lf 47830433718291) (lf 5829873768000938803216) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 7379517371482252951582) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671256) (lf 76974940848136) (lf 123159866671256) (lf 123159866671256)) (node (lf 3408159) (lf 8560262117887677497380) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 6641539518842936737816) (lf 417827) (lf 417827)) (node (lf 516151) (lf 95669054717996) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 8707691942095406694412) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 1008889887736987672) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745161) (lf 954858786836348974) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957436235950) (lf 107762072190996) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731948680) (lf 109964249628744) (lf 9731948680) (lf 9731948680)) (node (lf 3691421747) (lf 10469605404) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 954868679890862144) (lf 134704738771155) (lf 134704738771155)) (node (lf 8658067569) (lf 129754720993336) (lf 8658067569) (lf 8658067569))) (node (node (lf 100615985488019) (lf 7084261372214724771856) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 10603823134) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693)) (node (lf 3391797) (lf 140748629475366) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 6715389545532692463640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 864785691555921964) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129453998121) (lf 9076770938758344933388) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 10603749406) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 774704900767809564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 8855301945472603127860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507124990184) (lf 127553416003606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004465171) (lf 8322121795) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 783713199668396062) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 13422395464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 1769560) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846101) (lf 774698309066784784) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339638497305) (lf 1080958476085461032) (lf 31339638497305) (lf 31339638497305)) (node (lf 193522637217884) (lf 9445471630853560107016) (lf 193522637217884) (lf 193522637217884)) (node (lf 3547567) (lf 140749837434936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 954842291477438480) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1080958476085805100) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772246187) (lf 134149948997646) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 107213927055404) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 6715398554930970476572) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939107644646129676) (lf 1080962874937835572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329300533) (lf 9076626829067826954262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516339658901) (lf 131954482577520) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 16107044940) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522827) (lf 140753863966836) (lf 3522827) (lf 3522827))) (node (node (lf 828746454143238280) (lf 100065222246416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414164371881738282) (lf 100061329932328) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 9076843027138708570180) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 134155988795496) (lf 1335429)) (node (lf 157234323775510) (lf 6346382606463792283672) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953559213) (lf 704552) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 9076473701182937939980) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 107212585271320) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468875) (lf 1008889885857775640) (lf 3154468875) (lf 3154468875)) (node (lf 1035937878814244998) (lf 8265006131814288850990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206245908614) (lf 1080963977066709046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362444817) (lf 819740902410338332) (lf 4362444817) (lf 4362444817)) (node (lf 48933972369477) (lf 12214517814) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577773750) (lf 140748495257636) (lf 16577773750) (lf 16577773750))) (node (node (lf 47830836371475) (lf 6641530507245635469328) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104703966975552176150) (lf 819742001921966110) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 190221686292554) (lf 78074452492296) (lf 190221686292554) (lf 190221686292554)) (node (lf 3522847) (lf 9445777891021384646692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 810742496027377708) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 783715955963707422) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 711654505716105244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 8855446057362144362542) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211049) (lf 134150351650836) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422740499) (lf 1080973874818842696) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 8855392004271011168284) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 954868682440998976) (lf 134705007239381) (lf 134705007239381)) (node (lf 8657969217) (lf 108864805060676) (lf 8657969217) (lf 8657969217))) (node (node (lf 819738705199775878) (lf 819734300642836496) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 10603905054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1114120) (lf 8389369933) (lf 8389369933)) (node (lf 3408183) (lf 9076870032243798425638) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 8855211858086892765208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 132506789388489) (lf 7305586271203111387150) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049483) (lf 107212987924510) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154468879) (lf 864776894657396764) (lf 3154468879) (lf 3154468879)) (node (lf 5167996939) (lf 98961818484788) (lf 5167996939) (lf 5167996939)) (node (lf 7986913395) (lf 135249997512726) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 14227767363) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 86866519195678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 131954818023496) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326211) (lf 1998964) (lf 3326211) (lf 3326211))) (node (node (lf 10330573028832560988168) (lf 8855220860888101011472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 864786790262095912) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942040) (lf 8781397851398063046664) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162439) (lf 9076897063737167347768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 89619862355984) (lf 11208351879) (lf 11208351879)) (node (lf 7046766631) (lf 7084369463003828371480) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 108861181181966) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080497675) (lf 11544059948) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664260750) (lf 8855220867485170778140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449665551) (lf 7822284278442500816950) (lf 7449665551) (lf 7449665551)) (node (lf 134705544077493) (lf 129752439291926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 5756068777307456864272) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 7084333437505344225310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 123159530176596) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 8707610890496253411364) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667656) (lf 105562780467216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564851) (lf 105558217064488) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547)) (node (lf 3391829) (lf 130855172161606) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 135255903092846) (lf 1335431)) (node (lf 104464276177038) (lf 702645109854011416) (lf 104464276177038) (lf 104464276177038)) (node (lf 12684992669) (lf 123153624596520) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 118756651761676) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 878297595318222876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 8265096191712208519192) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 900815588086579246) (lf 57729259987013) (lf 57729259987013)) (node (lf 909415) (lf 118757188632596) (lf 909415) (lf 909415))) (node (node (lf 1140973581) (lf 900827140743299136) (lf 1140973581) (lf 1140973581)) (node (lf 7583834153) (lf 8265006121918684200988) (lf 7583834153) (lf 7583834153)) (node (lf 48933972254741) (lf 12214829110) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025498287898684) (lf 127554489745446) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 47832447049751) (lf 8855139796094808195088) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 8855301933377975222302) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 81372987424776) (lf 1827027) (lf 1827027)) (node (lf 3326245) (lf 8560118003799113007142) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 819738698689347608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 8855247897879028072492) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 8560181039900245147660) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 819741998096760862) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915460010125) (lf 7084261378811794538524) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 1080959576402952238) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657969261) (lf 9003083046053221351444) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013707411) (lf 109959484866627) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 1080949679992782876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 105561438470208) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926889394241) (lf 134153572876356) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 13745439023113) (lf 6420241635954756255760) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 1080950780309930014) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 130851011411976) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 7969885253729721565240) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 127005338427527) (lf 7084333434206809341976) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 954857684640301100) (lf 581699) (lf 581699)) (node (lf 131957033582792) (lf 9076473702282449567758) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 95118293049477) (lf 13086851112) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468943) (lf 1008892084880736284) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710789) (lf 98964368621620) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 8707601875600417259542) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 1335382) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 1080950779504033822) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 1008922871206674508) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 130856380121176) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507029) (lf 7084360451406527102992) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565532897460) (lf 1080959575597105192) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589668568) (lf 101164197019656) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375437) (lf 118760409858116) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 810731500307120152) (lf 13356032135) (lf 13356032135)) (node (lf 3825541157) (lf 8855256894083166552088) (lf 3825541157) (lf 3825541157)) (node (lf 954873085387358340) (lf 11543740460) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792233005) (lf 118756785979406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 954858784151855150) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362461229) (lf 810733699934355484) (lf 4362461229) (lf 4362461229)) (node (lf 183625824387086) (lf 105565330604086) (lf 183625824387086) (lf 183625824387086)) (node (lf 1103514964915290292) (lf 8560262110191096102934) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283269) (lf 6420151563962208682000) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 8855220868584682405918) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 15033172054) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424537) (lf 9445480653445977653284) (lf 3424537) (lf 3424537))) (node (node (lf 1279072875734867980) (lf 1080943082922934288) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548349) (lf 12885426216) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 135249057988616) (lf 1925283) (lf 1925283)) (node (lf 3408215) (lf 9076843028238220197958) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 9445831962804215513176) (lf 1597579)) (node (lf 1335331) (lf 85772107743256) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803498022609030) (lf 954848888547205148) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020251173) (lf 10201251864) (lf 3020251173) (lf 3020251173)) (node (lf 57729259986953) (lf 95665833738286) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 7305649324896429572116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 12885450816) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124825265393434640) (lf 109961632350236) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762089264516544363790356) (lf 105558888251456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 210015311806526) (lf 108863999754296) (lf 210015311806526) (lf 210015311806526))) (node (node (lf 100615582834835) (lf 6346391609265000529936) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 9076689888258703278118) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 1008889885857480728) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575997) (lf 7822239236948668891180) (lf 8657575997) (lf 8657575997)) (node (lf 16577781959) (lf 130851279847436) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 107212987531294) (lf 42333143965709) (lf 42333143965709)) (node (lf 846771849111306380) (lf 8264852999531353325596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906121) (lf 864790089602433076) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303419363565) (lf 107762206408726) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161436819) (lf 131954482479180) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 131951865233436) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 131954281152576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248813248) (lf 127556637229126) (lf 17248813248) (lf 17248813248))) (node (node (lf 48929945346057) (lf 774698305845559312) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 94563100622888) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 129754720993336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 734173610343907344) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981061849222) (lf 8855220865286147522584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 954857684774584364) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 108861181181966) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523466) (lf 1597480) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 12080300084) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 9076545764274534137878) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 6715389548831227346974) (lf 134702859493557) (lf 134702859493557)) (node (lf 12617969311018801217558) (lf 8322203724) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3178761) (lf 140753058660456) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 810727106085814288) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532881048) (lf 954862082686615592) (lf 105565532881048) (lf 105565532881048)) (node (lf 106994141370981130044981282) (lf 7305793433487435923464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539277) (lf 134153572876356) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40133852274697) (lf 900827138058944536) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 7822284261949826400280) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839069255) (lf 819750795464851502) (lf 5839069255) (lf 5839069255)) (node (lf 131957302051044) (lf 9076897040647423164430) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 96216999387271) (lf 11677491246) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154452497) (lf 98966515908636) (lf 3154452497) (lf 3154452497)) (node (lf 7718232147) (lf 100061330112566) (lf 7718232147) (lf 7718232147)) (node (lf 7986798679) (lf 9445840933719586553878) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 7822104113566684741648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 8264952079822667284510) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493337) (lf 131956428636256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473693) (lf 8707745998485074772004) (lf 3473693) (lf 3473693))) (node (node (lf 120956816359564) (lf 954842294161932304) (lf 120956816359564) (lf 120956816359564)) (node (lf 8389140541) (lf 131948912148520) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 9076870015751124008968) (lf 7047258181) (lf 7047258181)) (node (lf 3293529) (lf 9445840960107865620550) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 135254426697816) (lf 1106053)) (node (lf 34636696838159) (lf 9664692240) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 14227767336) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 7305586270103599759372) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 864774699660869656) (lf 57728185999369) (lf 57728185999369)) (node (lf 126457260597442) (lf 864786791067549742) (lf 126457260597442) (lf 126457260597442)) (node (lf 131957302001836) (lf 7969669061156398088212) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 711647915559436422) (lf 12080144436) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362444841) (lf 819740899860201500) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 116560447045686) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 127554355527716) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 30238650343447) (lf 702640709391581200) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 819741998700740638) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311240331416) (lf 78074452492296) (lf 119311240331416) (lf 119311240331416)) (node (lf 3440927) (lf 8707836070477622345764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 783720901484331052) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 7305793435686459179020) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 85770229014556) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 131951596797976) (lf 7315234853) (lf 7315234853)) (node (lf 12101460469257547055112) (lf 1080959575597432878) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407344877742) (lf 8707745989688981749780) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731932296) (lf 954873085252239432) (lf 9731932296) (lf 9731932296)) (node (lf 3557187603) (lf 85770229088284) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 8265096213702441074752) (lf 119311307530389) (lf 119311307530389)) (node (lf 8658067553) (lf 130854232637496) (lf 8658067553) (lf 8658067553))) (node (node (lf 100615985488007) (lf 86871082516496) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 86869740716062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 101164197019656) (lf 6241820749) (lf 6241820749)) (node (lf 3424565) (lf 8560262118987189125158) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 7084324427007554584600) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 7822284272944942678060) (lf 106115624304824) (lf 106115624304824)) (node (lf 108807456308923179341512744) (lf 9003074034455920082956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017446539126980612) (lf 13087522846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 783712100156768284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258696) (lf 105565196386356) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140753663541484) (lf 129752439291926) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190509587) (lf 13087244364) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864341) (lf 810734797835272222) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 116561655005256) (lf 48934106587207) (lf 48934106587207)) (node (lf 3219847) (lf 1900648) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846089) (lf 6715398548333900709904) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 11543085096) (lf 35737953443865) (lf 35737953443865)) (node (lf 193522637217880) (lf 91268592222216) (lf 193522637217880) (lf 193522637217880)) (node (lf 3195205) (lf 9076770962947600744504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 8855247886883911794712) (lf 57727112241189) (lf 57727112241189)) (node (lf 55530505183301) (lf 11543429164) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071986469458493610) (lf 140747018862606) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2080514063) (lf 954870334929666092) (lf 2080514063) (lf 2080514063)) (node (lf 855780147877691534) (lf 783712102170083356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449698375) (lf 12080611380) (lf 7449698375) (lf 7449698375)) (node (lf 68727329169461) (lf 107762206408726) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525703317) (lf 1335420) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 1015884) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765))) (node (node (lf 972861642219094152) (lf 819734305340571664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 1008906378532012072) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131)) (node (lf 3277139) (lf 9003083072441500418116) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 135255500439656) (lf 1597573)) (node (lf 157234323775502) (lf 6420169582758764707864) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953559197) (lf 8322203688) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 734173611149213724) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745468587) (lf 1080947480969445400) (lf 11745468587) (lf 11745468587)) (node (lf 126457193447558) (lf 8855301942174068244526) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584210991) (lf 107762072190996) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206178758790) (lf 12215148598) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834157) (lf 864776895462899740) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158341) (lf 123157516910646) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926889558125) (lf 101166210285606) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 47832446984211) (lf 6715317483540607893520) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407757334) (lf 864777994974527518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 5534689829625983565832) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 9076870031144286797860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 711652312329994264) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7822230229749414133804) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 9002893890470824935436) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 878297595452440606) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 6346391615862070296604) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 123156980039726) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657969263) (lf 140747421515796) (lf 8657969263) (lf 8657969263))) (node (node (lf 5570224147) (lf 13422362659) (lf 5570224147) (lf 5570224147)) (node (lf 16308936883) (lf 116558702215196) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 1008911876090413120) (lf 121510599237781) (lf 121510599237781)) (node (lf 8657838145) (lf 1605700) (lf 8657838145) (lf 8657838145))) (node (node (lf 819742003801809030) (lf 864770297587630096) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651826838) (lf 86869740797982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 118756383326216) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 9076897053841562697766) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 105564659515436) (lf 140750441922744) (lf 140750441922744)) (node (lf 1080992019110461640) (lf 82472901722126) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720901) (lf 107213926793256) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468971) (lf 85767007567900) (lf 7449468971) (lf 7449468971)) (node (lf 876619) (lf 1008905279020564532) (lf 876619) (lf 876619)) (node (lf 7986896979) (lf 140747555733526) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 954849988058611742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1080973870054113352) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 2015350) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560971784) (lf 95667175669776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 954858784151683112) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958095064) (lf 9002758780282980319240) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227975) (lf 9445831945212029468728) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 107212048400400) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 819738700165857304) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 1008900882853265452) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930605) (lf 7969885230639977381902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750407) (lf 11543273516) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 183625824419910) (lf 864791189785149494) (lf 183625824419910) (lf 183625824419910)) (node (lf 134706416615636) (lf 134150485868566) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 99516339626117) (lf 5829855753602429288464) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 783713201681711134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 131955623329876) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211543) (lf 8781397866791225835556) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850651272) (lf 864770301614358544) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 105558888153128) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515)) (node (lf 3424597) (lf 134153707094086) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 135256305746036) (lf 1597575)) (node (lf 122056462221454) (lf 702645110525100056) (lf 122056462221454) (lf 122056462221454)) (node (lf 1564735) (lf 16107044904) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 900827138327379996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 109962840309806) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 129752305074196) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973577) (lf 107215269232704) (lf 1140973577) (lf 1140973577)) (node (lf 7583637521) (lf 8855301932278463594524) (lf 7583637521) (lf 7583637521)) (node (lf 64327403610133) (lf 7822320312737077985344) (lf 64327403610133) (lf 64327403610133)) (node (lf 14020088509751603462204) (lf 130853024677926) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 47832446984199) (lf 85771570872336) (lf 47832446984199) (lf 47832446984199)) (node (lf 105015777091751) (lf 105563719991326) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 7969660047360073564168) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 9002839861568947552294) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 83567984312344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 9076689873965052117004) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 878301993499017246) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884133) (lf 711654508132024348) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 11677958190) (lf 128107668906181) (lf 128107668906181)) (node (lf 8657969257) (lf 9076897043945958047764) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161191059) (lf 109964250021960) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 10469687324) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 8855446067257749012544) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419248833) (lf 140750642741316) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 10604216350) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 134149546344456) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 9076689898154307928120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 819750800901554310) (lf 783709903146827800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614467) (lf 94563771973676) (lf 614467) (lf 614467)) (node (lf 131957033566408) (lf 9445408583757311688718) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 6346382602072256233604) (lf 5771690019) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943849737030778894) (lf 1080949679992406044) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 9002749780780306956310) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 704579) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 10603528222) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 14227767372) (lf 65426781003799) (lf 65426781003799)) (node (lf 3514795) (lf 134154915053656) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 810727102864588816) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 11677319208) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589652184) (lf 7969822176946659196936) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391821) (lf 127556503011396) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 819738699561877528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 100065759117336) (lf 2751766537) (lf 2751766537)) (node (lf 1026930679425286276) (lf 810743596210094126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016382146554406048989228) (lf 135249460641806) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 1080959579020197934) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154485265) (lf 7822230220953321111580) (lf 3154485265) (lf 3154485265)) (node (lf 1504262753647902734) (lf 864791192335286326) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 134705476960436) (lf 9002983967960930648086) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 6641530511650192507012) (lf 6641512492847125954576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796951) (lf 95668115193886) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287234073) (lf 16107044950) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038557708) (lf 9664299024) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575925) (lf 105561438289960) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 140746616209416) (lf 1990851) (lf 1990851)) (node (lf 3424599) (lf 9003083073541012045894) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 9003083094431732973676) (lf 1335443)) (node (lf 303139) (lf 702645113075236888) (lf 303139) (lf 303139)) (node (lf 532543) (lf 783720898934194220) (lf 532543) (lf 532543)) (node (lf 9003074085041038983332) (lf 7969732107153134878732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803498022609028) (lf 10469269532) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3020251149) (lf 83571205914648) (lf 3020251149) (lf 3020251149)) (node (lf 57730333745221) (lf 954858784286212142) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436268774) (lf 101165002326036) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 79724123619464) (lf 13087801408) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124835161132302352) (lf 954848888547278876) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 102762974726248130400632852) (lf 1008911876090331200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210015311740990) (lf 1507384) (lf 210015311740990) (lf 210015311740990))) (node (node (lf 87421443301511) (lf 6420178585559972954128) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 954849988058906654) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 7969669054559328321544) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 118758396592166) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 1080947480969150488) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575993) (lf 819749695953223724) (lf 8657575993) (lf 8657575993)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 1008895937332641822) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674276) (lf 8855148809891132719132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 7822284277342989189172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 141303419363561) (lf 108861718052886) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 1335372) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64324987412517) (lf 1080949680798302236) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 1080969472007602240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303352131776) (lf 134153707094086) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48932092846103) (lf 7822194185559232315408) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772715033) (lf 954857684640038952) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585337444088905816) (lf 8707601867903835865096) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3408193) (lf 130854232637496) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 878288798419763216) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1163278) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 10939760680) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015105872015) (lf 774704903586414620) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285601153092) (lf 123157382692916) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727329415253) (lf 7305739397988488773654) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 7084324430306089467934) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1080987063388209228) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211529) (lf 135255768875116) (lf 3211529) (lf 3211529))) (node (node (lf 119307280490633) (lf 7084369458605781860368) (lf 119307280490633) (lf 119307280490633)) (node (lf 516157) (lf 98961818288168) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 135253084520516) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 954846689523949592) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 864774697110732824) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912925767) (lf 8264961095818015064110) (lf 6912925767) (lf 6912925767)) (node (lf 1080994218402152620) (lf 9445840929321540042766) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938927759) (lf 13087653934) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583686697) (lf 810733703155580956) (lf 7583686697) (lf 7583686697)) (node (lf 5839151123) (lf 1008906378532192310) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 91270471270436) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 8855121781696298680336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 98966650126366) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307448473) (lf 1080987064193646688) (lf 119311307448473) (lf 119311307448473)) (node (lf 3490077) (lf 7969885242734605287460) (lf 3490077) (lf 3490077))) (node (node (lf 120958896808084) (lf 9664380944) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094074925) (lf 622632) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 9076897037348888281096) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 127557845188696) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 129757942218856) (lf 1138821)) (node (lf 1288063580368977934) (lf 5829873772398985314328) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107741) (lf 123151745466408) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 82472767504396) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 10201096216) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 954846689524023320) (lf 1400875) (lf 1400875)) (node (lf 109964519030918) (lf 7822284274044454305838) (lf 109964519030918) (lf 109964519030918)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 13087703092) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3020234769) (lf 8264961085922410414108) (lf 3020234769) (lf 3020234769)) (node (lf 1089987672217763986) (lf 954863184882860086) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577872054) (lf 129753378816036) (lf 16577872054) (lf 16577872054))) (node (node (lf 47830836387863) (lf 6346382602065745772560) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 8855256897381701435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 6051171642093026263048) (lf 761931) (lf 761931)) (node (lf 3473695) (lf 9076770951952484466724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 6715425585324827770924) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 7969876222341210996748) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 107212853706780) (lf 13624254603) (lf 13624254603)) (node (lf 7315234829) (lf 1080947481775046680) (lf 7315234829) (lf 7315234829)) (node (lf 12101532535098123517960) (lf 11677646894) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1974385) (lf 108861583835156) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 109956934729795) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 954848888681562140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 8855392024062220468288) (lf 134704470319301) (lf 134704470319301)) (node (lf 8658067521) (lf 134152767569976) (lf 8658067521) (lf 8658067521))) (node (node (lf 711652314142883974) (lf 774698303698042896) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 107761266884616) (lf 8389369941) (lf 8389369941)) (node (lf 3506485) (lf 9445777892120896274470) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 774702703892070424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 864785692227010604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282128667113555558440) (lf 82472901722126) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321394720907) (lf 89620801880094) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 810733698323644444) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 109963242962996) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140753663541480) (lf 130851950936086) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 29139004497941) (lf 116561319477332) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 819741997224230942) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254355) (lf 13422477384) (lf 65426915254355) (lf 65426915254355)) (node (lf 3260675) (lf 1933420) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560988180) (lf 7084333429808762830864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511025036863824265240) (lf 94566321848360) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345490649) (lf 7969741112153366380552) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293509) (lf 8707908139066776682552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (node (lf 3825541159) (lf 98966247473176) (lf 3825541159) (lf 3825541159)) (node (lf 42336097181701) (lf 94566322192428) (lf 42336097181701) (lf 42336097181701)) (node (lf 1941613) (lf 6125057700878335901710) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 1080971124496269356) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 7822203199355556839452) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5033746447) (lf 7379562420672666271798) (lf 5033746447) (lf 5033746447)) (node (lf 13724904574675183108148) (lf 8560181045397803286550) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 1015875) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 94568603549726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 14227783764) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667668) (lf 864770298393133072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 1080963973643681832) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (node (lf 3342675) (lf 118760544075846) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 130857722298476) (lf 1138823)) (node (lf 1288063580368977934) (lf 6641530511643681980440) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12685058221) (lf 1080987063388209192) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 101164465455116) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 878288799225069596) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 10201169944) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 108861583835156) (lf 909419) (lf 909419))) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (node (lf 7583670289) (lf 7822284264148849655836) (lf 7583670289) (lf 7583670289)) (node (lf 64327135158293) (lf 131953610063926) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558077) (lf 1359910) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 30238650327047) (lf 7084252365015470014480) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107957927) (lf 864777995645616158) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 9076897052742051069988) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 774702701744554008) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 810742496698466348) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 810734798842003486) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130303739125925) (lf 6420178592157042720796) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 1008901982364893230) (lf 128107668906183) (lf 128107668906183)) (node (lf 70926084186217) (lf 9002983966861419020308) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10109185075051545919507) (lf 13422362691) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12282388627) (lf 954848891231698972) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 1080969471202082880) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926889525345) (lf 118760409858116) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 819742003734659206) (lf 79169937801232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 123155906297886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 127552476479496) (lf 8389369885) (lf 8389369885)) (node (lf 3211577) (lf 107764488110136) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 774702707113295896) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 864785694777147436) (lf 140750441906360) (lf 140750441906360)) (node (lf 131957033582820) (lf 7969669057857863204878) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743109) (lf 95668450738216) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154436111) (lf 954848888546983964) (lf 3154436111) (lf 3154436111)) (node (lf 614411) (lf 1080962874132234292) (lf 614411) (lf 614411)) (node (lf 16577896691) (lf 7305649325995941199894) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 116556554731587) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 86867190284318) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 13422788680) (lf 65426915254295) (lf 65426915254295)) (node (lf 3416479) (lf 2097280) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 783705508321542160) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 95663283355688) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564942040) (lf 9445480638052814864392) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 702645109250031640) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 819738700836945944) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 131952938975276) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129722466349) (lf 8781541969884674048014) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080497671) (lf 13087637548) (lf 2080497671) (lf 2080497671)) (node (lf 8781505959233624260750) (lf 783712105391308828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 183623408467982) (lf 8265006136212335362102) (lf 183623408467982) (lf 183623408467982)) (node (lf 134706416615604) (lf 135249997512726) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117108525670533) (lf 684626310882066448) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 783713202352799774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1080980467123880020) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 9002758795676143108132) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 109960827043856) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 1008911876090232872) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891)) (node (lf 3539285) (lf 135253218738246) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 9076843038133824847960) (lf 1204363)) (node (lf 122058542669974) (lf 8264843990133075312664) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592311) (lf 131949717749800) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 130851279847436) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 85767007789084) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 954846692208443416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 954858784151928878) (lf 57730333745223) (lf 57730333745223)) (node (lf 909359) (lf 134150351650836) (lf 909359) (lf 909359))) (node (node (lf 1140957193) (lf 107215269314624) (lf 1140957193) (lf 1140957193)) (node (lf 7583834129) (lf 105563585773596) (lf 7583834129) (lf 7583834129)) (node (lf 64327135043605) (lf 109964048269376) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658018415) (lf 140748629475366) (lf 8658018415) (lf 8658018415))) (node (node (lf 84023517546404981246148614) (lf 702640715028725776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 864777998195752990) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (node (lf 3309863) (lf 107763280150566) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 954846689523728408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 810742499248603180) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 900806791725080606) (lf 42334217674763) (lf 42334217674763)) (node (lf 130303739076749) (lf 7822131141761518780444) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 8264961099116549947444) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132323242088) (lf 90170020102166) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 123156241842252) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 85770229170204) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248944352) (lf 1622086) (lf 17248944352) (lf 17248944352))) (node (node (lf 48929945346069) (lf 6715389541134645952528) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 783720896249823272) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321375) (lf 140746616209416) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 118759604551736) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 783709903817916440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 1008900880974053420) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 91268994875406) (lf 7449976939) (lf 7449976939))) (node (node (lf 702640716170477700) (lf 131952334995496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 10469310492) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 116560312827956) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 9076536757075279380502) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 1597526) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 86869740421150) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 116556554731596) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 135254426697816) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507017) (lf 7822230214356251344912) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717040857240) (lf 95665833492520) (lf 101717040857240) (lf 101717040857240)) (node (lf 843843) (lf 9002839845076273135624) (lf 843843) (lf 843843)) (node (lf 3457357) (lf 129755526299716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 864774695634100248) (lf 1122313) (lf 1122313)) (node (lf 7046766629) (lf 819738703387082776) (lf 7046766629) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 8264952088618760306734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873069) (lf 9076770939857856561166) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387275) (lf 11677319203) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583686701) (lf 8264952078723155656732) (lf 7583686701) (lf 7583686701)) (node (lf 1728595) (lf 900819986804178998) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9076843001849941131286) (lf 2023543) (lf 2023543))) (node (node (lf 7822122132367603810436) (lf 7084234350616960499728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508531) (lf 7084360459103108497438) (lf 65424767508531) (lf 65424767508531)) (node (lf 12691792317210438467608) (lf 131949717749846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3391773) (lf 8707691955289546227748) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 79173159321616) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 13422362664) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 8560262102494514708488) (lf 1990819) (lf 1990819)) (node (lf 3490135) (lf 9076870049835984470086) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597587) (lf 3178857) (lf 9076897093423981297774) (lf 1597587)) (node (lf 319523) (lf 711652306692849688) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 10940022812) (lf 1006739467) (lf 1006739467)) (node (lf 7315234859) (lf 8855446045267516456984) (lf 7315234859) (lf 7315234859)) (node (lf 48933166948361) (lf 8265096203806836424750) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796782) (lf 7969822183543728963604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 107215269625920) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124835160998084624) (lf 85767678951452) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 102762974726246480931749908) (lf 12885524544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 210014640652350) (lf 118759604551736) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100615985504407) (lf 6641539514444890226704) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 86867190579230) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 9076473698983914684424) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 127554489745446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 10200875032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806492703664705601592) (lf 100067101294636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 8560262104693537964044) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 10603487262) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062944631225090188) (lf 86871887822876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 972888033719779464) (lf 864790090273521716) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303419347177) (lf 1228822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 622659) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 10469998620) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 12885917760) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 135253218738246) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 8855211853688846254096) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 94563771711528) (lf 35737953542185) (lf 35737953542185)) (node (lf 193520556802136) (lf 8781388844198808289288) (lf 193520556802136) (lf 193520556802136)) (node (lf 3506497) (lf 134152767569976) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 89619861667856) (lf 4765048839) (lf 4765048839)) (node (lf 2751782949) (lf 783709906368053272) (lf 2751782949) (lf 2751782949)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 118756785979406) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 13087244328) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131404458746023) (lf 94568469331996) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052438445024641036) (lf 1008905280899776564) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727329415221) (lf 101165136543766) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 774706002426953758) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 15033172044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 140753327095916) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007061) (lf 7822239221555506102288) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 1008905279020367912) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 7969876220142187741192) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 8560262135479863541828) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40134926082057) (lf 107212584960024) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541129) (lf 8265006119719660945432) (lf 3825541129) (lf 3825541129)) (node (lf 5839052807) (lf 100067235512366) (lf 5839052807) (lf 5839052807)) (node (lf 1080994218402152620) (lf 82473304375316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911371) (lf 107214061666350) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 7084369465202851627036) (lf 4362461201) (lf 4362461201)) (node (lf 102158438002440724053245970) (lf 12214435894) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 65427854778423) (lf 101166076067876) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7822230220957885309060) (lf 83572547584016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633258007) (lf 810734802667208734) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622395033) (lf 15033401440) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522845) (lf 8560181053094384680996) (lf 3522845) (lf 3522845))) (node (node (lf 120958896808076) (lf 123154966773776) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094074909) (lf 8322121768) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 81373255860236) (lf 7852630117) (lf 7852630117)) (node (lf 3391835) (lf 129756868477016) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 130857453863016) (lf 1204357)) (node (lf 157232243326990) (lf 702645107438092312) (lf 157232243326990) (lf 157232243326990)) (node (lf 12953559221) (lf 131948912230440) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 7969669056758351577100) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154485291) (lf 83568655695896) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 864786791738638382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 925807) (lf 91269397528596) (lf 925807) (lf 925807))) (node (node (lf 783713206245908618) (lf 900819985864613942) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7583670313) (lf 100066027552796) (lf 7583670313) (lf 7583670313)) (node (lf 1744981) (lf 1080963973643943990) (lf 1744981) (lf 1744981)) (node (lf 135805928259766) (lf 134151425392676) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 6124958618387998687240) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 8855148807692109463576) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 7084360466799689891884) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 8560172032700990390284) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 10201563160) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 95665833820206) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211053) (lf 129752305074196) (lf 7584211053) (lf 7584211053))) (node (node (lf 1543675923) (lf 109964249710664) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8265096193911231774748) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 116561118134336) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969249) (lf 140749837434936) (lf 8657969249) (lf 8657969249))) (node (node (lf 819742003801809042) (lf 783705503087001616) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653869361651925142) (lf 1080950779504410654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 108860778528776) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 9003083055948826001446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 774702704563159064) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404873) (lf 6051207674188580175886) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743115) (lf 86869740642334) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468903) (lf 819740897712603164) (lf 3154468903) (lf 3154468903)) (node (lf 630859) (lf 954862082686812212) (lf 630859) (lf 630859)) (node (lf 140753663525096) (lf 134150485868566) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 864777994169024542) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 123158724870216) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 1949806) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252196339615170568) (lf 7822203192758487072784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719541) (lf 810743593928343592) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345474265) (lf 8707610875103090622472) (lf 141302345474265) (lf 141302345474265)) (node (lf 3342661) (lf 9445795916415010439224) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (node (lf 2751782921) (lf 810731504132325400) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 101164599672846) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603750411) (lf 11543085091) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 783712102841171996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449698319) (lf 864791189114060854) (lf 7449698319) (lf 7449698319)) (node (lf 134706483601589) (lf 118757322850326) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235077) (lf 1597564) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 774706005648179230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 116556554747988) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391763) (lf 8560036937906308562980) (lf 3391763) (lf 3391763))) (node (node (lf 7969822186296669536392) (lf 8855301925681393827856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548459) (lf 12214255656) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887)) (node (lf 3375445) (lf 127556637229126) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 134156257230956) (lf 1204359)) (node (lf 105014031999119) (lf 7084252369413516525592) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 15033172008) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1146892) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 774704902311346204) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 83571205832728) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 864786794288775214) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 1212436) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 13087719478) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362412049) (lf 864776896133988380) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610181) (lf 1080963974449463350) (lf 64327403610181) (lf 64327403610181)) (node (lf 14020102025498824769596) (lf 118758396592166) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 47830836371463) (lf 7822122127965194256400) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107957911) (lf 8265006123018195828766) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 6789068426640514777096) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 101166210285606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3162487) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 810731499300388888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 8264952087519248678956) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 7969885229540465754124) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 6715326497336932417564) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 131953073193006) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194665) (lf 9445795896623801139220) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 1008892084881113116) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 12885606464) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926889525313) (lf 127556503011396) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1253401) (lf 9664004112) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 129751499767816) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 108863999754296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 6715398552731947221016) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 128108541542600) (lf 8781325797102559870990) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293082253) (lf 109964249595944) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 85767678656540) (lf 7449468967) (lf 7449468967)) (node (lf 128656485138570) (lf 12080218164) (lf 128656485138570) (lf 128656485138570)) (node (lf 16443662547) (lf 7969732112650693017622) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 123158389325910) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 1008893184392364062) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003847) (lf 116554004594764) (lf 65426781003847) (lf 65426781003847)) (node (lf 3449251) (lf 127557845188696) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 6715425569931664982032) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 1008901980485435432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589668572) (lf 7305739390291907379208) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375433) (lf 8560181070686570725444) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 8264961083723387158552) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276696404162) (lf 1080958476891324460) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68726792429645) (lf 9076689875064563744782) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3154370575) (lf 107213927448620) (lf 3154370575) (lf 3154370575)) (node (lf 3154485289) (lf 7084360458003596869660) (lf 3154485289) (lf 3154485289)) (node (lf 183625824419854) (lf 8855301946572114755638) (lf 183625824419854) (lf 183625824419854)) (node (lf 134706416484532) (lf 140747555733526) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117110136348821) (lf 6346364587667236257808) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 8264925058224903012382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 14228095060) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408153) (lf 9076545771971115532324) (lf 3408153) (lf 3408153))) (node (node (lf 1279072875734867988) (lf 954842291477512208) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 104466222563498) (lf 1080969471201902632) (lf 104466222563498) (lf 104466222563498)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (node (lf 3359063) (lf 8560262136579375169606) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 9076897081329353392216) (lf 1335435)) (node (lf 122058542669966) (lf 8855139800492854706200) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362592303) (lf 1015848) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 134149814779916) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 107212853313564) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 1080947480969527320) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 11677564974) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 140747421515796) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124835161132335144) (lf 864776898684125212) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974726248130400632900) (lf 954868679756578880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210015311806574) (lf 107764488110136) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 87421443301523) (lf 711647908646338576) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 900806792664645662) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060556353738) (lf 6789077433839769534472) (lf 122060556353738) (lf 122060556353738)) (node (lf 3457325) (lf 108862791794726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 83568655400984) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592313) (lf 7084369473998944649260) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 900827138461597726) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 711654508803112988) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 100067638165556) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107241) (lf 101165136543766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 123158389325900) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 123155772080156) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 1008911877969543232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248944320) (lf 118760544075846) (lf 17248944320) (lf 17248944320))) (node (node (lf 31337759301641) (lf 7084324422609508073488) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558569) (lf 864785690750451752) (lf 35737953558569) (lf 35737953558569)) (node (lf 15034212510) (lf 7305649318299359805448) (lf 15034212510) (lf 15034212510)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583015338118) (lf 8264925054926368129048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 11543347244) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 101164599672846) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 1335336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971431) (lf 85770228793372) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625468997) (lf 1080962874132316212) (lf 59929625468997) (lf 59929625468997)) (node (lf 1108019665060905138) (lf 91269531746326) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 6641602572536254922782) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 704588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3383707) (lf 140751984918616) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007063) (lf 98965710602256) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897432) (lf 819754091852234792) (lf 105565532897432) (lf 105565532897432)) (node (lf 942147) (lf 9076626821371245559816) (lf 942147) (lf 942147)) (node (lf 3490125) (lf 130855037943876) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666230281) (lf 900803493190197272) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 864774696439644184) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276495052932) (lf 98967723868206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057823917) (lf 9003083042754686468110) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87420906365063) (lf 11678277678) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461225) (lf 8855247889082935050268) (lf 4362461225) (lf 4362461225)) (node (lf 5839167571) (lf 109963377180726) (lf 5839167571) (lf 5839167571)) (node (lf 7986896983) (lf 9076897045045469675542) (lf 7986896983) (lf 7986896983))) (node (node (lf 7822230220957885309074) (lf 684626313297985552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 810734799445983262) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 1015894) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440925) (lf 8560172045895129923620) (lf 3440925) (lf 3440925))) (node (node (lf 103364630315148) (lf 116557896908816) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362575901) (lf 123151745384488) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 9445777875628221857800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539287) (lf 9076897071433748742214) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 9445840982098098176110) (lf 7158066364012550996100)) (node (lf 352291) (lf 6420178589958019465240) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 8855220876281263800364) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567))) (node (node (lf 9814001136676590682123) (lf 10469531676) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436268718) (lf 9002839851673342902292) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731948684) (lf 109956263641155) (lf 9731948684) (lf 9731948684)) (node (lf 1466419) (lf 1008892084881031196) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 105561438388288) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105473) (lf 127555697705016) (lf 2105473) (lf 2105473))) (node (node (lf 100615582834823) (lf 6715326490739862650896) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015642742935) (lf 1080950779504328734) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 90169080578056) (lf 8389402717) (lf 8389402717)) (node (lf 3195187) (lf 135251071254566) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049378) (lf 83571205537816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744825) (lf 819749698503360556) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266164902) (lf 8707836057283482812428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932933) (lf 10940039198) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062952877763674252) (lf 711654511353249820) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1153054011731837160) (lf 118757322850326) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29138736029715) (lf 1597516) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638464533) (lf 774706000279437342) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1080973869248512072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 140750776959046) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 94567664025616) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 1008900880973791272) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088905816) (lf 9002749773083725561864) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3522881) (lf 135252279214136) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 783715955024183312) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 7084360455804573614104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 954857687324721196) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 130851414065166) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 900827139401121836) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 774704906136551452) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 131953475846196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329300565) (lf 7969822184643240591382) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 774706003098042398) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 123153624596556) (lf 1777753) (lf 1777753)) (node (lf 3457291) (lf 140753461313646) (lf 3457291) (lf 3457291))) (node (node (lf 119309428007049) (lf 8855256889685120040976) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 12080021544) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 8560172030501967134728) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 9076770969544670511172) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605864921497911300) (lf 1008913529116033048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046897705) (lf 8855301930079440338968) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 819750798014988334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957302050988) (lf 6789077440436839301140) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 96217938911367) (lf 900818886352986164) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834159) (lf 819740899189112860) (lf 7583834159) (lf 7583834159)) (node (lf 16309199059) (lf 100063880249398) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 1343524) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 684626316519211024) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 7084369466302363254814) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671304) (lf 16107143280) (lf 123159866671304) (lf 123159866671304)) (node (lf 3359007) (lf 9076689887159191650340) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651824268) (lf 131951059927056) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107765) (lf 1008922871206674472) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 81373255860236) (lf 7315693637) (lf 7315693637)) (node (lf 3440987) (lf 130856380121176) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p35237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a8cec3e705c5466e21483a307ca110a8ccc4b7230d465e1bc86fe86af115c0218472869f0d5c1a783eea32b195433951938c1612f28c6c62f08b246328c8c38f07dd45c68b887cca31f1164316918d895a12228bac05122e9462e4038832905f089412c482b905620dc41751898c5e12a48c3c60b0c9d461600a80daa3070e6412c51818d6e42d28bbc45722ed45fe8b58678a2fb1dd43c0510985260fba3e1d1090f8545ee0fa817aa2ef011c8bb424b843a18a412551798c62436a8bbc4b308e945d622886270a9211fa8b9c5550d921bfa8b8c8070f2945be2f686a2a2db0b3c124516b8bda1baa8b4c68713fd43ee22c84ab21f5459e03890b2a2cb185429690fca093115c824408181021d76403875c87570754030809687530ea41f483aaa2c700dc08b8708a2c3182432748318dd60cac341476590621d928afc0030349120e22c84828edb20943b6515d897202621b7c06b090d0dae1b783e506d542660389098a2b7058c2d9853aa2b30fe41f983f51869455e39587251821455601b8091001a035a0d5c1ab1d1206fc78e41ab837a070c74841a78356003c0d35153877a45228a8d15122a63c0c13b8f1ea2a709ec1418efca2a336b46d182791b3d453e7b08f09068a3a5a8a6cd8d1b660d146cf514b8446010411e514994ca0f0c6615147825e05ca379c6e316551bbe2d785770b951a0e37985df0ddd19fe34185dd0cfd4516421879790521e5a8a1c1f9025e41428a0c7370ba1191630f8644a27f186412245278a4e165a89ec0a101a544ee36686150dd944e61f191378b6a085a89ac42f074544ce09781a4a263176c34ec5dd0d3944be3e9883f0fb944b60978178a257195c34047098142035a382c7050bce1c22833d0670b2d448e0ad9122a25310ac85345d388ae16bc23b45d18ba6162c2e847b590aa0f843e087b4a24f0e1c892c84f0f5720d43d551238b6607ea890c5b50b95447e05080d48daf13fc36b511d8142040a88dc34f02e54466113828d003d445e2158442a22b00442fb482d904a20b2889c32707dd444611286370bed443e09b8504a21b18dc0318256a217017c08f478d8f1a442641c875aa20f190c124881d8d4220723cdc8370f351f2603f87c9106e1d62882c00f002a040a881c28b05c5440620490c6a1ff21043f5c8350fd543f622b84b521f700f423a483d8c5619323a6c83d0e9a202c2df4467889e119a87cc8370f9143de87b8f1104ba3c0a87bc27504d23bea118c21b04611b3e3678596a1eb17e424d8644a1e7383c0888e5a81bb04bc0ba40d981b2001406e504b8862412a878c41f03060822877c42301de082a876c4030ce21c42875c80f10221ef2874c74f0f0511362268d330e4234da226c7290e4a35ea0bec5bf0a2607ba0bbc177000e05f2225c2230076185c1ae8242813711341f1844a8133026c00180988e87011c238474180021d0c3a050e78cba133a872c06f2149438e2e090e18e36437e42488088ee320d43b850dd8c1611ba86dc225072e096286cc6090c99435e19783eea1ab0c9c1d250d3808e05e2868d0c30f59433e00a81a4a19b409c59080bb15b9432e308846ea193184423b50c785160ae2862c619009211ca3e2c8070f89430e41c878ca18318bc85f479182620fba3a5c74b0f21121622c8484a17f116424350bd8c6a18f417250ad844a42b2859c45921651d563c485c10eaa204a856c2590c6218f4260477fa15a1dfa85dc68505d142e627690b78ea21e12823c8090b811f7e82387dea16b195c34d50b38c7a121a858c63b04b1096e112825a8ef716c43bd50af88224092856c84b101142ae0b6815b003d42a60ab8167003d429e14582e8a04b16cc81250a58c72122e22c848aa12b42542e050a388b218f424550a18816112284fc40908891f6e42587da8ed320943b4509d8d9a1baa84dc8390f85426631e82588fdf212c3f750978eea202a3a8c7510fbd4256821880a8feb20443fa474f8e9e1fca849c40b03f942463e288070f1d423e2049070a11b1e8c41a8776a1171e8c41a8840a11318cc34d508785160b92329c5db0e05194632885db0ca542162f385ed0d35420e2ed85dd0d3542063a98844a0ff02bc3329070a0fb18cc38148278ea2209a82fc40120bd41ee424883aa0f31a1c38b50778812110a83ac3cd205d0bb61f682eca0e7089c11483eea0e30a2c15f506f80be02540028102a0db019c081506ba0ae10f2834c7bb0eeb20fc3ba5067826e08523d0c83f0f41419622d845d0b2d418e27b855aa0c304f436c853aa0bf16b43358710a0bb0c9c82dc28b081a0fba82cc5ad03dd415e82187baa0ab103c0b081faa0a7103415f505183fa07e42078178a09f16b4387504d82d207aa825c19d0429412630a8474902b1e2c350c8370f251a7e34f85e50d410426071903c820f041c00681088f7f1d543df473f8e7e20542ec5047905221423ccc8290f314116097801ea08720fc41e50418f7240fe425877ea07b1a1c81dc42720731c6c81bc20b206b214c3c3c8110f0d21264258848a06702bc15f503187ca0e923abc84910a21d5c3a8883b0fbe1c442c284eea05f101c221502d851640ae20682baa053212442587b88ef710440fe47538ea61dea71cce370d4e38e2813d02718ae02e44df5027816e03044f9502582c607ea811c5a107ee07ba810c4190411) (ReplayFast.packedGroup 6 0x497e3188254a4bb1f543bc525b8076025a3fac7f510a549663db8844a4af185c11f5255899e165a929c7d509bd494606781fc8edf1dd43b7524f85720a3c33c524d808e20da925c60f0dda49262f68678a05f10a41e3902e8a6314c43415247808a08f2922c17f0dea0e9a921c60d047d48562d89092a1f316c40fe50d180de12123a2c4290796111a1f0c1cd22650dfe306837b8076090214fd215068243420c5c21b08a21d6c3ac90c30d4243e4118824b08fe0a7c14c837f06f6062c1f08741099a1d12822c0672089490631482489d9f01a476751a980ce46a40d6523f8082048a91ec7510f65200e0348802a47700fc8bd817b20e6206a91cc40b0885488e02082408f2b1864911475d8f2a12343ae807ea437011490d52378006090a91ac6d1066145ee01f917aa467186402491f6a463095c16e882ea1b701b486d522f808a185c1b18242a45b1fc42ab522b808611c2914c619009211da913c42920e94896097835b02f1488e0248474a44314bc3a151f9809247e229ac0470a69487e26f921d8faa1eca8b6c62522d9486e306921986b6090a90ac3412429485e3028466a42b180c1195213864e0e9a868d0d1078942462469090a42301b48fc520f872a0f5a906c63d04ad0ac61aa82b08ec7018c04b40c38e7a1d8c061402d805a0a84118403380660cfc119520b8fd61f8a904c6170485191601a84910c8a08ca903c327085e0e9a902c40d20e1480e03081d3012d43d63068240903b09a48e7881d21e91916861881f0c8948062d7853923ff16442e547c7811e2fd23a5c7c70e9608ca8fec05d0c5245b2158c2b1047947ee01d82bca1231814118909108d147e6318860d23ef20bc12b824305ba09028fac619048547ce1f582bea3e3186412051ef80c2074c04851ed807608f284cc06521313b564fd89fd0ac227da767c2df0c6e096a161c12f058644ca401c2df100514ae767854b1da9148e29585228cb70f2c22142af855e196c7bf4445885211128f5c54f23d316fc3b3880aa3cf18ec12b51e58ad227ea8f1c32f0dad478614985f6a3bf179433c51dd877a275a7bfc0a305293b367bf8ecca3b710b422451d9a10620f28c0c62b2301475e303864ca3ab0f9c0fe51d3871e06a28e8c635091533d62d78538972f057409d4b8197022e5c0c18cf49703061c0c28b80a39f0b3412451998c5a193a8cac40b03f53e1621682109dab15547c24ecf9d9e152476a4f738c5a46627b1c32d027520164028f7304d23d8a8b8c5930b953dfe2a5854d1efd41262da82128a6b14d4824515380ca121288dc03d220f182c23950e7970e0ecc5bd4f67814a439a425c1fb01b520fe8b8824a90730a6c19a875e906f18442394835885e0e92414c8170ca1209635d86509037031400f4819a10a46d240bc73301352046426904320bd203e2189136900f16c40fc480584fe09947b348038c6e095a3b4c769000105f62d0817c9003188488347ff8d4e46523fec43522a51f06098911a845f086c1174235843608d2119c21b046511fe228847e84930874124409f8f82027a3c4c7c10f111df63e0877c8f3f20443cf47d79022203a3dbc8110fad1d263db87488e8f201c3a347f9900e1fe23a2c8290e891f5641487d48f4720d43d14767907e1d9a3afc83f0ebd04b641f812c8fa720fc3e947b190961ec23d3c84b0f4d1d864128760864b20e4192473d906e1cf22ecc81b0bb11fee40c85d88fcb205c2ec4589900a16223f1c7ff0b111ece40085888f631fec2c4479f900616223b3c7fd0b1113f63f284fc8ec31f8c27e43e18f660f823afc7b107c10c963cf8324825b1d9c096409f8ec2027a3a2c75f013d00063a280008e7b1cf400047478e8e00023a4c749000147362f6867aa39718d424151c98b6244828e3c1df22b9092e02e824aa2eb125c8ba436f88b20dba89fc223227d4436112910ca21f117488750e788b6439a3a1c4570e8547162159076a197115c86550c988ae432286ec45721b90a56113829484af089412b4255844a0952267c45b099d091611182448487088c121423f844608fa120c2230481094e112825288e3115c238447788ae11da198c2290661141622e8504847b088c11e504f880a413a239c45708e511be22b846e874301b41d051c38c7212228bcc06d22f1431622b90c4a3830fb41f583a4a37f0f5420383d6a37b065c00f42c381e6007a15ec2bd07ce0b0a8ddc13d03c946e6032848aa3170adc1f7510784d2441a82ec61106ad1f368c587cc85bb10bc82e425980c60894886863705ae0b7412c50a380c6428a12cc259236f0e341f751b58c661c02883c21d059e1aa488351b3903a190a858c03d096a0eaa1d0c225074242c28c1c225073218ec12a50a3844a460a3f4c83f0fd114ce03890a28a4f14cc2934469889e11a28b6c21d22d91fce2c487f3106a1ffa8d8c06b0915460e31d9182a35f1c2c6bf51ad8cae19e28d3c1d9234d4636037918c8a47148c2cb448988b201bc244448788b201942435195854a17fc26c9194a3571e4c18c51a9802a042a18dc21d0635469e01c8096a2ef182c29791768f5f212c3d783e0a34b10341b651a38d9a1c0284cc4590c5e12c42434541844a426229ec53d0b1a15023e5c409057111d622b84748ecb1d943e551a18b6607e28cfc62d0c991e6e1f682e28637092418d87938f36)) (q (ReplayFast.packedGroup 6 0x7ea11cc40d04724f0614582baa77f1a5c34c85f6a5ab4e7496a481d8c4220729dcc72727714cfe1fc933e8f93125c3e446458c0a1912968c42525a14d6617e9358a6370ffc98d528787fa4a1a8e9c13523a5473e02a91ce8ec311543b044fd88aa13f2192c22106494d0e2009342a4e310849385385880a4e1290bc035242d490602e9240a5af169496b43e180c20f82973c40325cd49462089250a4f716cc93d53bd8c1a090a158c04105614eee21691368717102c81243538c260e2a098c353026147c602491f0a27f012489f53b9a5a64ede86f85c0a76b16742e053438b564d0a9d9c5b50af217329d8c5ab087a41a49a153afa18a417415c53ad83f607f405090aaa75705b40ff53a9884e1c62953c4050b5a1dd482181ef254e413a9d3c5a5028e10140f753a58b4e4c829d1d03f109208241bc8718a46b16ac91a53a18e5616fa963c411258d4e7e02f82e6a73b033c97f539b8b4216fa9ccc3eb07c60aea9cbc40f2049054604e802b02a14e560c28208a7271c9c2e090e310121a1481f912901be082a9c8c5b50e66173a9c7c5bf271b437c38c538b8ac2418a9c4c4c70b4616229c3c19d08620e8a94fc2e505d2028494f53858b5a07c2726c5491c9948d605c81f0a30b153c3b343dd8df635121c5c041056a09121c4c38b07ba0e2285cd0b9040d45ee01f81f5230a45ea098c13124694e0e01a860508d1361e030812f039a06a26c2cd8704ba36129c0c185030e2e1a9bfcbd305fa2fc28bfc60f22fd4df602180daa367000c85f4249a36609229bdc06703594de6033810a900317e424d8800a22b00d430282308f1f004c88a408180ea048a019c033037a02043c740338c0a00ca4b9d37912e6051c4c45379829e05244b4472d8e5a4254388537580824dd29afc60726bd046e085811aa6ef073404853758c260ad4120511b896e446a9b9c9b30182274a9b8c03701294dbe01f80daa6db098403f536b80da0e5c12953698006042a9b3c06902154d962d684050e214d8e877920da08210f28d5c0712419409e813899286331e7418c4769859e46ac8b641518ed205429b0c5e10bde1a029afc6bd0c994d76303864ea637052498d49ad930626b406089a4a6b712e432749c993924d644db82f513cd4d6617882ff137927264d889c9061627128bac6310c991f2602887c922e94d5e2f68680a6ab011c8a353538cae44429a8c45708b213029a7c23705714d362f2868090471c9467147c58cd22ee2233c8230f8a119a3ced0c30f394d2e3188256a6930fdc9a3c41908794d160c28206a68703040f853418c22183c29b533f8e62167c8358710a67b1684943533b8b421d9a99cc29105d14cde2ce927ea66b131425e862f09154cce2d09320a66310c40ce8210a65f10c40d18210a65b1684990932ba12e16fa994c5a126424c9e84b85c0a64b082c991c77f0b7d4c8620080b703e14c7e2ed85e5263b1a04360531b8b4a1b8c38990ff25e14c6632c84cea5e313dc2b2851a8de3109c97842eb8bda1bc2173c2eb07d60b9a98bc16323414bfe20792fea62b1674876c74d21d94c4e26392caa62313dc3d851c1a3820b92284c5090f614c3e3068244a61b16c482a530b8dc6350a1a5c6e306954c26205865aa60f00e404a47578e42109c0718756a5e7109c37d92f2a60b101c1e68446a38701a412950b3a38642cc1d252dfa5be2102981c6892603109c38d47578d0e1d5c95b52ff82c207da97ec61304814a9e09e92a6a5f710ac83a526b880249ac371877d108e4b9a97cc5a90e214bde12683d485330a641a352f5880e49da979c1910e3a4bc681a820ca177037c85d52ef80da094a976c75f0f520e0a975c4070e890ce619c81f2a5d31d4c0f94349864208b41a452e78ce216a438952e590924ada971c5a921d94b8637192c4a5bf1fac28d52dd849a44d296dc6770cea17da96cc41b0e31196e214865aa5af0ffc371870e8ab71fd42ad52d58822033c0fb815302be020c88c92b2a37705fc8dd52cf819a4b3a969c427256d4b46344871aa59f031c00f5253815e494a966c32706d14b2e3cf8844a593131c26d52c78b621dec0fd803f0192054c00f52c587fe422c38752c38f561e0a960c61508e54afe31b8254a57b16c40fd52b588224ad295dc50102754ae612680f905c51fb63be87eca56f1a1c38d52b58b624942959c0cf03ee0afc15c815f25594ac6077820ca55f0ae4956c61304854aae20285ad0cca1c42954c40924ed4a9e36c8368870b091c1c252a5819e07da3d2c5ad0f494a8e26384eea54304f41b5529f80d2007a924c5df24914a761638384a537017c08552998fae16ea94bd0b709dd4a562da904a8f6b1bec19087b4a4cf10cc9335293884e40dc38c52918c72120a947c0ef0d2a13bc3ee87e10ea21d9c3c48851041a154c38e528d898e4a123d2c32107fe1b8c0a7834b0f4a1e8c3a9884103e61c4c0578665057d4a2e34a871aa5131bec6b95287828a07ba845d08b06954a1638d87df09dd4a0e1b683ed05754a0642187d524ff131c26f527d88be04f429c527b82de07ea3dbc7b710a549e63cf88528f6b1ed438e52778856112293ac42b05d114862908596a4e716c48ca52718df61c62937c5910a6d0cee19d82a8a4db497426e526b87f6168c0609269829e07ca933c0fb226d49962bc92638b5e1732930c0fb05d1) (q (ReplayFast.packedGroup 6 0x4472a8ac00d0006035a9d1c42127461dcaa89c4270411544621393a2aa1f109c105550d8866524c07f80610421542ea7a803b06c9485e2469216a9fb058491192fe8d2f1a5ca7e55098c121bac2f3864caa0f101c88b5505a07e05fc1034d5b8ce2356aa81c0d703fd4a8636c92a0aa031834304836aa9ff1a1406f82e68e0f17b42f28706a9fb303c1828c68a9f701b41735441a8821c6aa7cc227044a0b92a7bd2c3070540de2139036a9eb0d9430b8240a28b451415454f38df61c72a78c2d5226953be2f2867aa9db2124a768685260153b620f903f1092082c1be80df0f5e0a1417454eb8346068400f54e9a9c601b4171437d88424ea41be8208a9cf00fc020836aa9cb53945df830d18195396182831318cd538e17482e329c318dc41754df9b5a36841318d9ea9bb000c08254db800a0242a6ccd7d0e4a34d2329c6cd0ca61baaa6bc783038b1dc40e249378bba1baa49ac935126e007a911c61724460d92a6ac83b0e214916213903f1092491230bc3650c2e0da2a69c43107494f2619393c8a9a3214c38e54cf807205d2a66c8492751532e03b81caa993017c04854c7808644f2a62d057209d530e2168216a98310b483a549d8efa5272a3ed47d074d52963b98425207e4fa2141c283294a368aa5fd06908791dbe3b781caa973169ca5c53d3a7a62fb41898d32a8d3522401b9468a97b191c36054bb8b4e0fdca5cc14703dd52de02f806305c552d60cf92dca8a7514c69a53dda7ba2fb417c8c88a93710341a6949aa5e3051c97854b388ee48a402182b8a8b7103411b945aa90717a42f7869aa8e3103411b9470888f10b422354778c5a51dc381544b85f20c4c6544697a8961a5ca41842b1a6952c63b994afa07e4f62a54c593019202b2a53c4052469529614082671f21527ea4f8782a8eb101482c543f8e6a026a6fbc427287e4c0234bc69728e928966fb82751b811a5e51294a5294e0894a41828b081a525434b85e90c6e509494f82b906b607da9f2cda90226396a512d3e5294a0f34a539483051635f4206810d08921c7c34b863704a218c489494a901be303c512807729652896a578a248d2f1034a4194a508920f1ca53828b105e4fe400986970e694f96a4194a7294a0f1c1e6828b021a303ca5882510c6252a49f294b39b5a416c13a834d1b3d52a62069489295152c686d93f1042152be213820b0f0250d459b54ad88424b9281cc427207152ae6e682691bed50d62029434a9534d3c04854a7a94a520c843840d08921cd414586b927ad52968e29482a9470c9c1d154a18d2a407aa4fc771039152764238712a9370ab41f754999b4209746cf5497842a019c10b5483a90632aaa4ac40d02d603440fb54938122522401c81f6a92320eca47c84924e152361308c0ea91701dc6d45489806e0242a43c6eb06cd521618082f91819520e17c8c0ea9031dd49c2547f87da0ae26c1c0e11b0551f631d806904ad5196211872128c9394e0c28e52a8f714142cb5479884e49c40c8943e84bf097c13b826b1df5097e6d0825f1b3d0a0e141826d04d636b2141cf1105063682a3bc5df0c99079e09e81e6a8eb512c69a547380c206a2a38c037057140e614582e3210e037c3429038a8df093c172546d80c6479aa35c2e905c618dc9fdc063105d1a5e11c86970d324feaa34c00d01a9519e01c836aa8cb1a249f49463a06a4c02a30c5130e1d517e219905a847319dc11c545d8b523572a2dc0d10571418e2b29062a8b3060c1c353d58b664f52a2bc329025e0d92a2ac3f90e1d514e54f83c3181d51460b4836aa89f45f491a4f219e423bf41538e0ca89b0fdc91a544b861e303aa24c0430a71511e02f806703c551160eb8214a88740fc20c93d8a8834f3c42a543fa06a0822922d3a9248a0822a1ec22927f950ee1279086a863106ca1850bba60242ec105543989b23eb2a1bd081270950d682187750b5a4e1438880af0cca4812a19c59920a950c641d884727464f3a8dec19b237950be02f8094a85b065c95d542b88f213b2a14c1eb03ca018404a54278b5a1c42a12c32920b5507e2d68405283e07baa02c0ff2809508e971925927a1508672b91c31e15507e840904ea83b303c1db8d0aa83708dc88f5419842e02849f1541780da095aa0acd710aca35a2a09c6eb06d150460ac816b003d503e1b591f10a795036820820aa7a316a433893d0a81713dc9c454098cae0aea8f0c3ed07ce4782a03c3ed07ce0d9aa02c0fd003d500e0aa801ea0cf085483381a8a8030d9c1b493ff808a090262ac66b18a94ff6194801ea7f7103482d9073065617da9cfc063273d4fe617293f105d14fde02184c4a7eb07ec9f781fca3c341cc8f083eea7e7010487a53f180d220ba9f7c03f01ad4fb60fe81fb007e1c229f5c32b07dd4fa6070820aa7cf064410242c185820db29ebc40d27ad4f9603b8a9ea7c7085410b806702094f860218476a7bf00540d4422fa18608ba9eec30f05fa2f3a8dcc4c5237212ea9edc06304a54f66071820aa7af0aec416c34d07dd1f96372882d0fc94f560b781fea7a70c3c18a8c0ca75b16cc9d653d1817649fa9e7c7bf08794f3620c820aa7971dd491a53c988620fba97ec40f06d20d9c0b592fca78f05fc0f24663851e198a93dc40f24f54f160c88208a5f319a497c5321a0be16b4840932085830fb416053c3881e) (ReplayFast.packedGroup 6 0x572e11195caa837103415d941b057d58562bd84c2a7ab106c8714b97881e4f5236bc501172d0cae19586d6abbb127c7e853b188024ec2a08d41103f5189616786249fbb0fdc0f84fcd9f9a3f742498feeab97089c15d4de38922378a7e6c499093e3f324cbc59d0b363252373d5cb132e0c3c3734997abba265ab09d0c508de1d0c30a836aac231baca00516b8c1e45ac340560f8c1218341b346258c4a0c6ab06c6fb1a5d359e6b38a790ad234826b3c56f0ac229ea54ad60d152a15a46b3560d8ade158454d560ba4e233a2160c049058158265d2856117514d5e207816b008607da6e2c5df26ad36e6b048dc504ba36e2b04c27304ce3d92b03d5ed268d581605c8aaaac072d6c9a18ab0972f0ca45cb56018c260dea9a6c5db26994d065ea82f117892c8e2cf85a10b3a2c8a373c9990606572a36bc6e70dad0d8e8f8853906c614da8f2d3410d0114a68f2897c8a4314a429055ff8c221b02afec36b06d2103412055fb8dce14ea596c59f0b42166c5965439a8723ee2afccd1d18964d0c58a55f787ee0fe459e5403807e500aafac775268557ce7f28ffb0932379a941c40d25054f8630893e0abe30fa41f1836cabdf0ca41b655c9972657245a955ed87ee0fd41fc8ade821f396c707810f1b5157ae01d80948eff1dfc1045323a6460822af4c0bb016e2acaa06c4192819579e01d942e905b0d544164263abce57a4131827b1b8957a66dc826f1ec9579e7c08df504c23e8a160c40d0086011c16055e5ab7e2a642b08a92abc7383c08a8da8abc30fb41f3836cab87570c69755df8652055409d55dd86122cfaaedc59f0b3a2e8aaecc59f0b3a358a4d8c9b1176d575e2cf859d1a3d4ff683993fd07dd575603281209e270b441668f12ab8b1f5c2e055b98b723b525dbd5d52b7257145db55d598322f2418289c493632ed44d855d38bce176c3755487844608a4a434b418c9211da4cdc99b2ba60bf41878b409337266c4d082f7132d574e5b482f9168d521e2fa85e3290d574682192e2ab9f1064ae6c5c10efe082aae5cb4716b60c144d055c9876e2e1aae3c4232649229e45c88a725c62322ae2c2ef05e626aa6aac59f0b3a166c6aa55c38ac2349aae0c4192649504e1e183b91351185e30b9412ab7f15a42b78d64936356ec4d88303134d2ed618482fd061e2ed2adec5691a5d4f7e00693deab770bc417b89a4ab730be417789b6a177212481f828b085e42eaadbc5b324a156d6007800302f5560615f804525591a7641e862b0d39509e202877520864e14a1380af2b0156ce0c294d7272956c6968907b25f156be83d8710aa4f16b4a93905eab130c84ac455ada296491c0fb55ab87de0e3417155a9830a527aad3c16303fd00ce0148032ab4b16cc0fe478fab061e3c2fb550380ce0692a79c015000e540a9bdd4f326f5568e068815f03ed37fe6c08e35037e37faa6dc05f29b6040aa6ec00529b956860e98214ab3f00140018102ab0f00ec04854f3802a003c080478f8f1e006408052c3883e0ecc19092c2a24b0394ac3438588421beca799125070949a61fe85a724d1567612993db00da0782acdc3cb013556660c89126aa8752dc04854e5881210acaa1544b877a34d29e9d44b27a54eae2d9841101a24eaaa25d4e52552512aacbc42129e54fa621293e8964f051459350b7a16e4a8aaa2c42f2a8956560a38e96ab2740fc9ca55919c1a452c77e558f8a9a0822ac6c3f90e21562e0218708a117422cac24383858e0e0aac4c28707f61d7aa2cc321076a5162ac3c695254556161ff87129af7179c8b74d5f800a00540bc4d5ba0864be2633c40b23b5315662a8d5f18d619b46bd4c5598ce19a462a4c679ab6319aa27d44f27b154f61a18780a0b354f482c5583802e00440804387876a0e1aac0c66505791b4636886ecaa670ff40a29529250d4236202953286970ff4a9d908d069555fe19783a4aafb10bc843544188365102abdc015000e0352abcd03f109242ea962c6e30b4a052496255778e6a4aa2abac68925e52c9e0a48b26aae70ffc97c5571aa76420496b556d880a55b2ab7c3bf297e4a1aab6c84d10aa4f3e1a193ceaad7177435155698d2a1a1c654556782ee051c7445565830e449aab1c32d074d0cf641d877307fa416419e904eaac310b4aafc409089155760719344aab71b3438155598b5649faaabc3e5074d07160e28776868710141a144ff8a0213fc198555587ce110aa3ec19d2335449e21086fb224e49c20a5c14102961d229c3d331033a51f49c355538c26551aaa8c24d05c5553e14590712a9b0aecaa5c0412779552681f950eaa8f00ec1215545a07e212492283ed2175550e145907f109a1e0485d55418c1219342f386ecaa7f183415e43438eea410c82c8343209d0d2e0a7834aaa7b0d14827553b87fa169c0a781eeaa7316b40a792e0aa6f105421e507f880a16b43ba904320fd42ee21390baaa6b00e40b95533a94e420497c53c5883e4f12a98c5db0dd941fe9c2907f0e2154be21092b6aa5b1dd40f7552b809247d2a94c7770f460d1a961c191070e4b0c1045527908a1d4c9435525800e003c048549d8b5a1014a4e9384a90b0afc15d80412411512ea42944b179d548e22e84570a6d548668586fb1ae1547e8be9342a99b53343dc551d88364adaa8dc00302e954661b4804506cd545e17482e500d2)))) (q (q (ReplayFast.packedGroup 6 0x6f474150418b425b0a493d62720824d1a43cc92710f14d4622c84571e565a9c79a492387ee59a2131c26326a2248a493c569124d53d60c28ebc92230c9ca7a48fd92222452448c8910a1e23f2488c4791221232628788c88edf52e40a3876ead9b11e427554558e625152b65d0eb087957d6afa880aad93023c09056c791b2241411688ecad8b167c2ce8942ad8716f484b933cad83221c2b489548fdb17842f986ed24f61baa28dd53b0fda146ab5fc07d03955af600e800b0822033cadb817903ed5aee7988e90ad7317842f986ec888b0f1c22256b3880e5aca7b6c4931b5936fe7b682671b7d5ade1e6809aad6b023c0f55069a0d207bab59c327078e0da2b58d0970b855abe95187db0ee5598e81f82068a233d5c79985111d2d097e12f9662ad5b410c96b56ab89b214540f950dfa1be16eab4bc45908ae5a5ab54c72512cd5a6e2e8928f8e3e116e22d89669f47131c947494f8e3e2286450896690d722844354939929e24e433888e4929f19a433588e090ff3aec75f487d84ea09747d145738ae621fc2b5894e8ae7159c2b9887ca20710ac881569988763c5ab49c5b52d2316c42e642318c0208c2b3ac2cf11f5445615191149f9f162c0fd4e078aaa381a71fc2a11c7d3f367e68497094212747e74ddf891e12546ef56238e4e1c8c4b04de589363792497cf2d1e6e124c6d54929883e588a450c50f1141224e21982168d3719a47a2445b9e9a5a44449969908b617bc2f489290d3622de3438f4691273d3422d892f0a1e224cb4885e108b2002c22b84bd09760dfc12188a10026002c00c877b256a59d2449d69108b2115c44988b709761aec7a348b788b624ba449c4591e6a5a4c22d965f1e823bfcb4d8893239213a445b92930a92249ab4dc60508b2004c0058457003212f425d86bd1e8a00bc70784e91cb6045c88e91c901a9143e287969b08b75aa422d845d2d4a17142e38596ad4b1164b528f3cad535a4c22c8f3f091e597c7ab56a789223d0ab52c48d0bd21784327464b8bd217843255081a1024d0ab4ac21f04421d7a287d69512b6143cb2fd6911e99143eb2f96931e82143c4a556a381c6543ab2fc92f2d3615dcb2f56a188660852b4fc4072d3b0c9c1e392a6ad375a544ad56998bd2178422b864d23715a5e04784bcad2b24fcb49969510161dd4821938509b24d92b4ac5ad0b8149b605c926cad27115c79556918b8e1714832568f8eee1fac28c568d880e1122b45c41b08795a262f485e10c99597e22b845d0b5e597c29c941f8db204f4a0f565f88ae1174b2f54ef815e50dea1b93648a1f143c288941ea7ef00dc9fb51b7872646da5ecc5db29dd2b360a48145159928be5ec8ac5028e28bab43c4bd0c9d42b6856842f26955a160e994729e033c041398daaad07102c93b431988164eb2016c60305420c640164f3dad063d02764d68516a53aee7648ebb0a9a3cf2764c54b0a923b22798cf311d16143c74a4f318a26144479852c18a724b0429d56858c822ebab41cf43092a3cd2b40c5af0b9546be13a82711f6d1ab635691aeacff10148359364acfb16e439a4769809e099c3b4567b8aee48a2b3cc1df012d4dde0309376acef19a43358c56aceb03549868090ace7045ca4456718aee303ab37c4e30f61455e8ab8bed0e462fca90cc0452431071e3b881c6acdb052c2ec463b8c761c02912c04524491da63538768903b168c3f9405580aa2072af5cd0d077234e28e7c5db0e014456314825d239e205488a424984d201741244231854608c270dc2a31c351e7603195ea863b09d415191150f3a0c72500c72b25b127d6334872c93e327d4500867113e127d6336866b13e9188620581f684931884124426fa9be09ec1378efaacd71a54a68c78729a159a60a381c52971599e34490e2accb100c335872ca6db038cae747ff8f761ef43ba90430fae05f60be904e8f2716d42168214862f0174167916d0f260c5a233c02726d900be26c802f08ce1ffa74dceff1f7a0d161a28e9aacc73bf478582611b4559861db83b914754ede9db92d8acbf16bc29b565d827a14f2b2dc40b2b4959662ca858f0a6d595e2c885c8acab018c12b551b801e546ab29c66d178959460c1841f2645593ea3a917d04115936943917d272955961909564ac970f34a1f56498812196ab23c5a1132559163178482a5bf4b5c37192deac870ff40f7564180d24d2ab1fc427041948de12a82530bb648daa3ec3cb28f94f9e20f93e6888f102c223542d82ae50b2945c42525154ece2d793b2a67b0ff499e563d804e3bfa0c5c05d03154e4e2139392a53f53e494f47b588421ed2947c427251d4ace20892b28587019c161472d8b3e1cb2859c06f216558ee23686d7003d58ae1fb962aa1c343842df5635ac6a036ab1cca4b0ad2318a29ac3670a6a0d92b1bc4030e1d58d600a8174914b167c2d088a4ac6710040f8563187c60e9a4a2d43125c5248e4a289270ac2248ab17c00d0006036a4a2c5670ada2512b16cb190ace2cca1eec3dd19ed58aea5f81f0ac53185423b55c781c2571a840d08125c5589e20c9394a0674a9c9c283ed20655896168950eac471dfc2e04df5901617026f1d51503f90b0616084709bbb3f346ee8de31be958862ed90bea71b4e342e0561f87d20f8c1b3561d802a001c06b561b89b2383ab0cc13302e9585e12e82731b85) (ReplayFast.packedGroup 6 0x73cb5296970a7a233c3278262803300bc009801910de042c067811e90df00bc452850f0812196c43780130032042c00e8e5f0d2a2242437c0130bd2096c00e8f13112121ae06782b890cf060c494450f802621bc00580910206256c49c886710d6143ca4588d890cf040c4ad893910de004c0058889005e10242148443012240bc2f08243075e5b142e0880d0ee22364081895b005e1024b608f010b0216cc0fd813d110e532c433488982062224b60895a9113040c4ad89392d8a17044048849251623ec443802f0516243c081895b003a17a4b2888c3085a4fe2437c10312b600bc2f485f311be5af481787032d82229c081802f11be56dc2c0450f90de143c44448df820619f44ad48d18e464b8a465c3c7242522e6215923891671cd463348ab884e4e52453c2491ea9201640288a184e209d412e8f90912f0f2c0ce845a90b755e4823484b92ce2414371894a8fdb13a472d467d92722282325c42908b7555c32d402f805e4d847a2402f805e216c477402f8cca00bc081895b003a192c361871f08b65a942af884a8c97192c017c5e1001600bc1208efe805f1fb4017801d0cfa225c80382a30d0e239244bc67d005e0a8c35788e48cfb17bc2f0802f0cfa0074806868712bd212e4b3893f262a23b23f6d689005f00bc4a785e1003a17bc42545ff84e23742017c10312b6123400e85ef0bc21164005845700321a043f680d7112e12f42af82411dfe229446582731bda36046ed8deb0bfe00ba452c1031272256a44bc00b00321fb406b801310b60dfc0488eff25fe5b1a3f6c1030816256c246885b0fda225c25c808f2a462294443856f129522962f785e10d02007422c84571fa23f947fe8fff0bfe00bc2748e3522c639c244bc00b0bc2090477f810312b6225c2f484590026115c25e81210abe232cb0b8257105e445c16a91b6912f1c7c00e85ef0bc21a04361962290b700742f785e1263917e6212869501ca4a1222dc92111be19c449941058e9a1c42081d28f2d36004c00c8103020a4aa4ab0810b013604840ef889710b617e2082c45b0bc200742d885ef1149040e22d85b10032002c06a88a70026006495481050205229e00e85ef0bc2229634086c310b6228243cc3cb102d116e22d887908b23cd222dc01d08b64e442f785e10026006408592a91095225e00e801300160484362888d8972025a43cce5b003a13a47a345f98bd217cc38084092552112421482490bf1116e22d885b92be1c844b3484b8d021b0a2fcc0130032042c00e8459203e3fe42748e7a8493243c37d895480bb585c77f401d8bde17a4a41801d12b6092402e87332dad16de83d92e28ae7169427b814925bd0c6e218821485c35aa448d4249a90600744ad805d0e6617bc2f4824925521a8a124c05d0bde1784005801901b61a041249483003a256c399969b01361b1c8e395e310cd0926a41801d12b61cccb4d85e90bc2048c9ad86c6820743cc433405d923600744ad969b2d52597a00ed6c5003a24742db401d80ba219cb6c842b003a017434280130032092438f82e102062234832828b29c50b8600e824929061ae4b6c842b00ba002c00c831b081648e417080d70c420764af1431b929e0926b6c842b003a178400592a9260a22e200ec5ef0bd21a8c124842d12720174a4185ef0bc2007418d86b92abe1a0218dc0190016035422b88d11192143c44b401da9060924216805d003a002c00c840b18ce48e435c82e101ae4fd4310858b0b66085c0bc82d9069d0b8621685e100160a2c15d93d70485092649c805d29061a94342845908ae216c7a68f2b1e6a102c35d96c5111a4d447a190e30bf2104c21384250842110c455824911660a2c8db8f0c80bb24e402e85b92d8a0c6c17089150ae621e218dc5ef0bd21a8c425948300ba1a142f0842b2d061ae4b68888d01f60c6a446d6c5114e170218dc40b222e10ac2f0801d002656bc108858b0352465481792190635212e34296c5109617bc2f4800b0032438c213888d0d4603ec08f812104b2036a425c8a50b6f244c2e042e1922616ea02ec10d29061a9434285ef0bd21a8c16285b701be03ec16f82d905c2212c02e48b984860c6eb638efe80bb178422c800b1e6a3c3402e8629063609741328eff2c363c6a425c72b08361c6c429878711c6543c2ce88b88b6f17a42f786a3023e0484425808f0b7216dcb6288fd11c141961e591c491fb17a42f786a302421a1422c8f3504b223f4471c72b27a923862f785e10016115c00c824101b63bfc3408f2b1e8a419415185b311c2237c23088e29097004c0058019086656bc99882110b16538c6c383e70516212a48ac55f2d2e5b02489c6851012202c42487db0e361c5c20d8913122a131c8c2d18509d5476e20391da888b101c22256b1ad624cf2b6cc5ef0bd21a8ab6bd6830d455b5613a8efeada7037c81d489381f6224aad7c0fb042d2586ad79300923b1cac391891c92870f9c1cb82e292731c8c4b348ef92722584477866d128523760ee853e91a3115c46489429197232c468931511b95b4620880cf03ee0af490c9238ac3720b4121425988120962464cf2b2c363d1212cd10304b24712446c8c911195b3e1ed92f8ad4f4c9c9a153cb88020a940f848a79012202c42490432602229a42dc8a521c617041ed84271016216c44693cb1171548e2d995229d07)) (q (ReplayFast.packedGroup 6 0x22741fb85eb043217d4380890b083653e442b896312a224bc0c78883297e48ec18b967f298a1ee42fe88490e364b6432a86f90dee1f920c7c9630b5a215ca7c841b07ee086494a88bf268e4834b3f94c520d258ac3dc817f031e17f481f8849290e082c9d493011202027437c86f70caa59b2497c963044a08a41d783a9074a05fc49783e3086249bc45f89012a7a0822937c229044649ba485c89d29f2242c18b87b9109253fa485c90b076e235aa7fc95124e2242aa7cc72512c553ae3dc903f1092535aa43c2250452088c1e494a307c649be1b28169290d382eb4085af24dd27c64f88e13054a0a8c70552c586424b12a2ac59f28a95316a62843ca97f0fdca5f94baa9af543ca7f9300a9a705fc2ac54cb8b4210f4b1587b9015e40fc10580df0239520e112822708663d928f3c56f21a51ade35b842b11ee23a417788d692af258c3918956a0b31c849684dbf8d2a03bc979493b8b7e425cb1946b791d21adc4b186711275251e4b189471201253e4a78dbe9ecb03ec17146b78d6e41ca782cf6504d23e0235bc40711ae24042f585e30446089487b864d044e23a41168f050d6e0bbc17288f6928f1b8c4a34f11844e08a46e5c40907dd253e139825d1b9524be1128011003608a40d294d3035109be4a7892e84c309bca6f8f1104c23c0a82bc17f224d3dee3ba90430686416477e4ecd8cf2572a41ac225045220d21c3c6fb070d0d2e190834a9d4b4b5c82b845c9d4306148f34d919b223a942498ea08a5714ac7668f7aa87b168c7d15411898e487aa02c3fd2add22a607280e311513a06214923893e30a941508f04870f0c841c348c3885e0a2c174841107de0cb419788c30192034400f49bd8c5e46c24dcc9f1137226f433489c09b33366476e81bd1d01500e1748d8105c537666ef8dd8a7fb0ba4a7c8f54a7ab55e440453d3801a000c06a53bf838a51d2906d20d04114b7619392dca60b00340019304a75b16ac05c962aa74316943b35361886644da9add6af246913c623c84f0a6ab06142b49322a6a710cc07d8210a6a310cc8fa531d8a3204f49e153058b6a3e4407b82128eab1d54b5152df8ad216fa96dc40b0b6243e496381faa5ab15a49cd52cf8b424e82963c79322224eea94fc59b0e461d363a692d6a51f1cac22e516d8e5645b2461c28b05c641c446182b8a0d30fdc83483168a6f14ec9aa8536a4c340fc810523b88360fcc2d687252add47d62da9137001608528f3c41923c3535c10450618eea410ca3a90610e1d46f681f90eea2db106c9c7451b8b4e053c28d42b3872e4f6a156c2ad05660fba5f9c7210e522fca8afcbef0e4a305289dc08d010e007a88cc26722d94446050803f00151dae10b837387c607f2192c06b090904a60948373064a1dac0ca50eb884e1c8495b50d38b3616fa0a8d47502a24e12855c4f70ab11dfe07184c7217116f63bf85bca1531964822c0a5099d002e00590448633002c18c5035801658ea80fc00b28214076005943c9fff002c9fe4ffd8016500a7fcc00b29d53e4600591bc9eab002ca024f018016478273dc00b275937ae005929e9b03002c9a94d6780164b1a670c00b25b5334600593be999b002c8544c31801642aa579c00b24752b3600592ce945f002c96a42c380160b0a4b3c00b2231257e00591108bef002c2fb401f8016007a4adc5e5099d255639a93d2929f253c6d3848f1b49253e24e84971e51252e29790d2820b167c082493f89ee169496f4939807a11c2499d1e7074e094a494c83b12432124945491da0f64ea248dc3b12a6d2456341913b0a71244e6158af30182331a482c905121e30a43348c30921f19c43358ccc920b334461a866d19c119ee303867a91fb18c49fd467b8d7a19ea233c04f08cd23eeae887ba91df16b4b1548ed8d2a1a1c6514093807201840e6809291cb0fdc2d0932703e123861df892691bf0fb41f3836491bb01248f8920523e9206e00580cb1035236675b8da303623a22467ca3d17be0efc5f848cb959a28ba448cd671121230e005861326a5229e003915e914b1b34abf48919a4634ac2b28a7c911322246d682671e21222614082691b41221e1818c1290df4a2c81a90ee90970f2490347ed875e5512381c5551e6d19f619287ae8be710c40ce83c9242517be07d93308bd313dc2cd85bb101221243f787172cde155a2f0c5a1274243ac18b450f81f610cc853445d87e60efc21e44598d2a438222bc43324c10c5e1fb968a85c33d1c3f68f3484c736a4124cf1b037a3a3a019c2770065002e124928f00161ce2124cf4d00160b82081c40503e5007690c82bc8017002c4af801d116d00663938018805f10a44654019884a599a009c42b210d002e017810312b617a42f08013001617cc287826308ae1c0c12d8019085a41d412496b904860c5c42590af0cf9006600c85e90bde098c2f985e10f1e004c22b825b003a116478988fa88b3004c2f4826308ae096c00e8e552cea397a22bc50f2c9200ba131c50f005e102400e85e9002610ac843865b105d0066287802f081200742f4865b003210ac14593f88033040c4ad85e90be600bc204850f0cb61c0c2f080130016115c22e825b003210b422190750492090cb5c82630b160c5c42588dd0a6d0c5e01786a5052e10d400e84591fee40747d58f8d04ba0c5a131c5e90bc2115c10a95a1288a) (q (ReplayFast.packedGroup 6 0x15f42bb855f1292547444245d78bae55948cb886524da24f2ab2c8c12392227aaabd2792515551e89d87f10ab154762d6844f08aa051cb4793a6a6a31fa428c519792322594a8e84052a8e4d442e8871f0e66465a9a8c57d0b5a07b49a88884aa8f53642da86ef129154de399955eaa3b175c46094f9922e227aa75c5b50b62173aa6cc5d7118149b62278453289a16ac93654598d0e4a1290ed21d09b940f607187212079157622a84510df615729a8c45508a61ec43b993a7113d4c1622a84530b121e2410445d587f24d1a2bac7250832115422987670aea21343c0958f25b115d61fc845508a61d9c2ba85d48baf4c142eb85d0a32f115422985a50f6220eca6c45d78e3e51649a8884d0f024ea44a9854d2a25175620c85d70baa21343c087bb275208248cb9346a9b3257497c893ca92f04f40f5548387ee513aa2cd3051e81509e93c92b6a7071c7c2e853778cd24d929a8c965227616a449e53058afa22142af895325c34b6c3fb878911554b6e22a8451030a1562963c0770782072a959c40722253c16a6c872b29b21c8c69e487d90fa3c12937c2ab105948be17189b0a44b0a2c1f2832d057641c4020801ea40716cc2f8853e8ffb1ff446751f5a07e2124a9b45859cca16142fc51e7a76a475684b8f10a2bf16a439185c0a277114c22a8766a2234b5c42287d723cd40d620880cf20e13ff67fe83b50772330a7feca6507622a027fccd450ada35927c8c81b23aa02b27b7c15310353d5666d8d690dc635f276dc5b51d9b218c10a4225806a089273dc19d2662078407980f70be93996212869521c5373613382731edd370648492029b0b15342a48eda9067007c0b98179019256923fcc32125c10bb61f482ec8aeb15d43fc88329acf3b6c77085491dbd33865f9915e99a309d4119400980124442666c009260930c6004913a959b00249a84957801247d24a3c009258d230e00488c2922f002496d481b8012206a005c00900150c66004831891af002481a4835801220d2441c0091ff9218e0048ff88f9700247c8478f80123d523a5c0091cf51ade0048ce08bef002466845f5801233322f8c009186117ae0048acc8bc700246b342c380120b0a114c0090bed007e004801e844f0ab41204225a70618143a54017809224d2004c0090e3e005a111c58b0429006e1398dcc8023099c6e0400991ae178c11285f50446245c00b800901360f344ab86ed237a253c4a385790ba1002600b8957122e1adc20488d7044e17c42f585e3044a00442fa8223110600240678c6729261e3c4318d8504ce09cc7324009922e1adc204922511063b342f885eb0bc61744224842907aa00242bb864f0f9500262f18009003617d411452258136245a8dec1df0ba1005e48b86b7052e005a48bc8d7237a005c18189169153148c2c148639152218a114c17504511f2e35186c4844f089c11187cb0d6d48269378f08a37b53e448b51af8b5e15dc2e451198b3e17023a6c59f0e9908a63758228a15747c4839c0450a79419e36286570d8d0e7e11b901c873b0e7c1ce83eea03f01bc245473d824e014c39e4fcf9f9e0852789c3510da13c0630c92189d3b00f403284ab0129377e2d484c70b11374e001848492c70f2c3824373842608442c58372926b0d749044909800e000c0d44901982e1c945f848f7a35e3bfa479ce9d0362374a474d39d256523862b090aa91b70fcc47048d5892e377a466c3b52ac9231639392d09177013c88c48af80724dda44ec7292a39222e0e7922490d30fac780485f8c1a551a0c5c25d03152176a4b906690b310bcad548558c1a45d2160d0cb058120d6207901e8df3107ca2c4337a45e0af219ad54515850b2e2cf8c16858f5b2c2df418fa37a202200bc8e9106a005c20495cb044e088c15c818f019e17c42f1867911ee0894839842d2b060b1c35c892e858f3c541668e62831f258c113822308120ae405795cb0cca50dc44e4017906a23a411382230596572c15e902b07e2104448b8901015e22740c788f7082e0bdc00b88db015e089411193850ee61df4423904f066e0d043d782c71df50b2e41a88e9122e0cd442a88f7044e088c43582f70596236a19ac33505fe0bdc46a433591e60c4446642cb882e22741fb8665044a088c9b2967f107621141d787530df251d44808335067e1ebc16382cb1ee21ae47b54857817250da42ac85510be0c3c466485585fa0bdc42e4835906a245c44188e8906b23a441a88d6802f0024008801b002e58aca4385a1126920d6112822704460c3c41a886907f2106c484885908660b94342871b10aa1efc789843c906b089c111886b106a0fdc44e48358446089c43594831212222c462818f0836509c45d884d0f76280442b843d0dea22bc1d7883490d71044435490986220894111955729d60f8c21783af076e099413895cb100a242435e8f70a9d753ac9a35557844a089c17282e30d0a5b4aa9ec321224d54dea8782d126013b362f885e31d99548e2be9120a9ff0c84acc54878b5658aaa0fc57d0ba149be12e82751f493c4e13882651df53c461fe923492a310bc1d6492f9e26396a485c3f70b5607ba45fc72324e1220e2158f1086cb10341b24857880a1cc41db843c8fcb10f43dc884925b11be620686f8845308a411191a48a3713dc28d46f98452088c1b3941f06c908662da8214831f) (ReplayFast.packedGroup 6 0x399465249f587fe27d266bccd7267a2cc24a4cd7113f635dc5d489490b3e1cc49b64949929234ba4aed4351979254e2cf875491cb239408895ce929335c44fd8953175210ac76d96830e3e24f4145895d27aa252276dcedb1aee4aa438f94e516653b6e76d8723166641666319047a102355a76dcb3518ca4ccc752c7731ab340fcb514acda0fe202a4b2d02f18e5254e4fd8ba912a62ea4653894110dd2576215828b175635644a08959aaf222524a9c949101240fc4a6d3e919492526391911892831c8c6bb493d98c60c146044931864e4e1a496c3e5270d24968e1825300da3e1248fc43326c208540cb878e923316c487c81fb007e24362188edb014244da485c67125c6241e92c933692071adc91248ff8d2a4a321c1c7810f061d7c3d5838291f31a2c07790b721dd23c62c08f5691d71a54a2048c787b20ea2451c59f1145230634a88e2916b1a9c47148b18d0e238a456c05301ce030e3ba90430185228e84a92e2818700bc20285ad28ea07c497c81270056030a1bec427207e21241be87ae913f08f492b90aa913316b43b9883b27964d9244ac8092769223e3999682910b57d49da487b8b56109ca4393a31fb921de1e3950690e71fc410b487187ee06449064453883258aa017c02f12b2114c4b2486da1fe14723f9d025262e0f941f180cb018a1fca22ac7d72231114e391859f08aa114c3d890469057104495247f78db25aca0cfc199033e206a3f9d42d0fe21f2c108437386e61fc607b80f3003d175e219878f042115c62ae84310b66084410b81a10b26206c7c884a28abb03dc99744a38be24682228c0652c4243ea227c42d044646521c4c72b08790b061238388805f0b042b8844f08aa254c41585a711321f9c01784510ac61fdc43d85190a2e05fc37d813d029e1b643c988b12d6622b2228d13b0fe20b042b885d7116a1e4c0bf87f70aba1594483929510ed00be4a985711056169c89d878111321dcc3f982c10bae109c9ca802f10ee4f14a9d890725d623fa017c82b084e254c2b885a722761e049ca88990fce1f3c0f682c1089e1154228856309461fdc43d851900ea05fc0c886f5027a053c01781e1079a240a415c87112a615c42eb882b10e6247c44a85630b6221b2439c8710fe60b04227845311321f4426d84dd0cca19c40579215111e10248f9955e90570b0422784531282228c90a80af10551fce4a98873113e0b04399871f0ae2169ca6c88992276243441d884d12ca25743f9905920be23e483288ea90e70b042d89195027a254c2b889650b4a175c227845508a624b42b1920a90e315c42d1893c90db0b042b8844f08aa465409e88c6805f0b042b8886d10e6053c017887090f71154228887a8ae3254c16088f1121625242eb838b125a15c446092e1110923c6478889e921723c4a7c82c091e3242c16088f1129223042bc84270ba21c7c399896512ba16b4a13490b91e20b043c9929502fe25244a9890d2766157438f874f109e49c2478c2c10fe7175c4968953110a1fcc97088c10f2605fc4b285ad0fed231e28c87e71133115422987b090c31ccc2e8482b89ba1f5422a87b285830b0448c47f788aa1144aa342c1858224f23cfc54d2751162624184850bb6000c23942c190c20b042c446e590561b922c4c7f70bae16244608885125a15ac8744589924a1fcc7a042c190c20b042c49317015e25942d4844f08aa114c90e4589913e1fdc3cf88c7270616223cfc7f70e4a23042c4c5ab08a611542c4877d0f3e1ef420d8317260a242c1d791ba90c316d416087f72d011fce4a985718ad62212160c2c10ae2253439285a90fe616c444c926d10c2499c478845508a6555a3f9c7f7224115d6208877b019207ec0688acc8ae315d42d182c10ae216d482587f28aeb15c475282c10fee47222b8c9490bae48b449642c1858225242eb85b90b4623042b881af245a15d4498522d8ac6254a2b8c92d0ae22212160c9490b46113c22a84530f621dcc3f3883b0a2e146436c813d058216c44b2872525ae4f0c48142c18fee175c227889f2a764d0c4818f2d058223aa43dd13b24591fce4a9845508a2114c48686fb0fe6155a3fbc55f10f64b6ca8e931d118222142da841b08aa11444a98865121a10c410a817f0ab21fc43fb87bf08ba240c93d889f0b5644ea432c37110c9547646085b520961c147a589530df6243298ec5d70b0521ee43d92db8e4a259243dc55f089e1154229951d263a55bcab287b10fa21f9c43d8519027a201c05784dc90f74b6c43d556faa3a55bc2d585a3113155bea8e841b0abe115422987b122764c143b987b90fce21349d4844f08aa227c4a4890b26860c5ca9d8517027a23ac1d7837912061b6420692cd12194c76a8e855f035e3a94a8e841b08aa114c98e95650f621ee422e8902a63b547498e95658b46252298ed51d1292114c22a87b10fce16c42af844f263954762af8579110a43a44a952db8af22522874d2db21d2589aa6cc45508a649e4938542788aa114ca134dd39ba611c28cbc68728813a96752889e8baf175ca6c85b511261bbc8cb845508a6259447c89490e4a4a2c9d0884c9d4b2524442844f08aa169c0a3968f2975175e2eb896490cb1c1437d8f4a8baf175c2bb88651292465c392841b0afa157c227845508a61694442889f1d4a16c448193c3027a482e905851890cb))))) (q (q (q (ReplayFast.packedGroup 6 0x59b66e182691bd1599e15f8613057102b600f876d0159597e2dc8f04aca3128424d8ddaac771cac3938d38831f063c2e05627897600f4261551daa3a268ab11c4e91e69586e1cf82b8ac2f2c642b68b2aabeb131c2765095a12a4b5aae8c80b0eea54ec5d255cb8b0a2dca472c5a111c95016a028bb2ab5f16842cd8b0cab57053c83455a58b3a2c82ad1cd1d01722c52ad0d5711a99563e020911eab0b54ec4c955839016204c3df8948a61711b42604f6d807a20da6d2c5f50a752756ab88a02931f263c4ea84911ed9275679c849f1b4d263e7948f2f093236924bcccc5261635324b9c973131e25e40a289d4aaff130c25e860b08ed55be208801f0eda057c0ff4045857e0af402289668cbb1974ab2c0a9099d5526aa48ffd9ffa33c2aabc31505fa32baaa4cffd14e60efc65b51119ac6333c54691111aa5551e6618d3d0dc6349aa8ec86f1395544634a89caa9f3106c40488132a221efc1c454d993ae4b5c4fb54af93ee280c37189d68adf52bc2b789f6a95f280c4eb929f13ed52a619383ac8adf15bc4be528f88364a3aa52c07324be12faa43c6951919246e1f9891aa903552441d476d81921db2a2dcd4d08c235baa16c30f26fd509e2dc87391e992e6e2cd859d173514263718b9a89b7131c28484daa80b2e943718b7aa7fb1c8c50153e98e462eca9f1c92925ad4f6621180ef11fd4b163718a929ee30ed4962401b80363dc29ead1b721ae17dc17252e1801e000c0bc5259abca35c24a8c24f12a1052e0a585d8a16f038cb518687216d495e19683ac8edb034400f4195832a1db400050fb877258aa664c5a10b3a2c725dec06d177924f634592a28a1735dc4fd850b12791a4640c82e48a171a4428589fb21f6102432d8705199210aca9b8f4b21fe0c4c6045147a10a0cc287fd2891a0d43ee4fd8d2f061e3022602c1071cc11a464fd893d1ae21c8c602869121fe33264fd8ca505f23022602cd710e46142c348838b180a4bec3fd86831e91301697089fa92930fe41a193468d2327ec697830f180a27ec6978cc90b3e1cc434885c1101240fc4a44d2ba8625632664c9fb24ae496466491471a563114587872326513326697830f180a1c8c59990fb0b3e170440588130eea1efca538cc9277f0d0c18b50fb881a43ea92cd2591a5d457ea53909722bd495e4fd9257061234ba92bc50b24ae318c7e7c433051610449828fcf0bae1e3c3e594a9042d3f3e0cb81531f9d495e4fd925924ae34aa9d5c3fd03e147362ef91cca74701840d653958516102484782b90c264864a95853ca497492ca425383a0f643aa9b6c5792d014cce1f194189a9f16942d48d4ea65f118426e531da516328a3fdc7fb19b14c1620895a2a5d71cd485052e1994a44ec6ab52b3a0f64b5a3fdc6e31ac91d1e3a387faa0671dd4819526da9021e028c8d4a5294d3b6e334866b18a5142e6bb850b153125269ec8ba88a17142c4a4914713f525361dc94408e7b342437fc1831751142e4a487251292142c39e869113f62ea4a5787b90baa11744a682dd19b11b9609d801e8d2310645d4450b8e7a25244fd86910e4a15d4599841b1aae16b4a02944d01724eb426387730ef21df4a1b83b910921f6c3d887d5108e19bc31392d90d96137482786ff0a161b922bac5b10ae91cf676d8948805f00bc39e4151805e05420a5c02f0295000601780008e9300bc3a447fb805e1fea2ecc02f0bb11cfe017873e8e8f00bc3a34741805e1d028a3c30918c525361dc8d089233104448c4949953225244a68d2e96db2db45d44d59a516306a639c42b08120a2c8c891c496db43bc652494d9aae49b43488b33129a27eca53877316da35645d44b6d93f6529c3bc87d5017210ac39985b50f2605fcaaf9277102e036420383af16da05146fe93bf02ee157c9314b6da7a230b24a6cd5713f6529c3b9903f0fb631cc4a68b6c98e727eca5387730fb602e439985b5085a4eec3c9955f01b24f8c00280a727be4acc8a38dfd028a44946394b6da24a2db2936d26d13f62ccc6b9908d1aad4b6e2d286e32b09356e34384c7254651643ee83db1ab548b60a3964e92931a444fd89491a5e48b4447810717524a960718e5aa45b48b4936c7211ae548b691689fb021235ca916c691242a02bc5d38b9d17b719a42d4872124fe1f443ea884910865b3c95b4743a4561d0c403495d881e24624a4c691122e34ba38bc5ad250d1a466b88a991aee25744a486910e2e27ec18489fb1db60c3c63187310b3e482c2e088130f7e106c398845d17b53b6e92c89fa8e2f1a446b9831513f51a4676d8d2e8c4f1a4438b862709d5482e1458411086608e49f5945b0bee50949fe4bbda84a0b740d4495d953235dc76d89fb177a1c8c905926d12ba48ec1879119101641fc2068bda92bb1c8c9169119267a2574405526da4ae496617e8ca4a4af1c8c2cf8e65190d48b63ba880b22be3462905cb0f061e2b3a5dec72324164ca4622830f1779482e587830915b53b6e76d8d70a3771a0c7a9513ba24a1f7c94550ff881243ec59950e981fe1d2a76dc9fb1db635dc4a490e921fe10b491c91bb227620ce20585b322464eac0fd88330f1e4bdc88151bba4f644eeaf291378b023d0287fcc670e3e318ca118d56a1d327ec599872321d2102487dd07f10164462874c7232652318a855d3eb0e013b6e6bb87230b3e) (ReplayFast.packedGroup 6 0x202c3ba928701f610ccafc828b214e330c11c840d25ab4fac2fb505996b21fdc5b3905925aa219440587752686521c61e4b67a6a603ec2199103214e31cc0368699105d2d663fb859d16b256f42df880b0eea167469793552dc2580a5acd71525aa202c3ba9343101221242ce935524e25d9c5ac9717064e101c1e392a716cd5d9e2049766ae2b4164b8a8409276a202440590bb2ecf41fc5d94ad99612228c56c5765966a228c56d4aafa6aa49c45575355884e4d52bb1c8492ec34a2c646575fa4e22e1a3fbc7f72ebd31e69458c78aebf16742e0880910925d6c938975da51631f2badd28b19495c566848ba921e240fc44a54878b3a416496a880b0eea4d0cb8a95f92d3e31c282cd0591aed1fde2ce87f715d62ccc22cc4250ad211623fbc59d0b82521c40583db084a1dd482181ef19663234943904f027a1fdc63b54878b82438c4058775250e521c817869518ed5d6634a8b7286fb22641fc943106fa0a749b257578b360b1abaac6871bed5d4e1818bfaae9f202c3ba974e8e4f1c9c6b057518b424ee2ba7cb21250e333aba6c97528462a0aba5c66d1a755d2627a87b0ae8f0c241878bc2ae8b1cd47a656f9930a4a1c4d94c35986a5be2ba1c5b92aed5d068e2968707a95cfe9fd8118ae7b1dd4b9c4a41875e5514520573b815e4cdab9cca4b26862862b9bc72318e12ec65b1867117615cd65b293151765444e2179112ae67093c1ea573187862b52b73c6992dcd094612882e6a87710bc208828b019e41c4b3390d70d6e17dca1d572f82da056cb96c0f501f2007ab95c46125915ca621784110516033c81a90d72cce500ab93cce325c630cab70c775172a2ac4a1a96e0ae4b42ec44a572387862d4ab90c2dd22915c7e78287392e370f647939149919e0f048a4486b85165c6c435571d96a608b45b251238816596c891881aae37033cb43571990161dd49a18b64ae2f4a1c9a18b56ae2b4a1c9a18c32ae270a2c4ac56e98306107cb7457118c465b92b87c11f024200dc06d570d81be58fab85c7352ac15c26970886b051a042c08f433b880619c49a180c10ee61de4a4e87af0f2e0ceab7fc17f2c9d5606b7f86c690d7102c067886b2b021882b83c3bb058156262129588ae0b0f5404d5703817602e456e57018b422c82153c2a718ad5bfe9a68bcaadf732cc9718c208b87170c40587752df55bf64da931513c530d6b7e8adf23ce30d2b7ec775294e2b72b7dd343262a2652b02c0bb2c095be64df8a032102264ab3ed67d17655bde2ce8e64adeb16740c74f15859e3c52b3ed2e316c93ede93d83d49f3b59f47a646618cc2133a132cf9d04ca3edab79c2cf1e195ac65158b7d2d622afab78ca4925c62a92b73c6470d891d8600c8bae80031d8400046618cc20fbab55c687254556c68778a5aa76f1c84ad840ad92ce02b26e0c72b276d23fe21288fe8713106c1c44871883e21c2309c1d31b81089e3098226a6b31cbcb734c19983204349ac480188222002b54c56121a533462fd8cd08ffb10d43fe45738aca15cab1dc0632cf10e1e21083868bc31cac2f0444dac761132228c4ab08a159ce02f9672ad0f4714145842b08125aa20c5c62903153dee2028f7aa98b18acb43520d87ee5312465c419241917a62b085e889af135cb5547ff880a1ffa1c3c187070d04163918104853f06bc465427984f20a7a18ec6af06395bb62cf96ecaddf21bc64b56ed87f20b1ab75c5a107ee0b1ab74c1452c9d5b9e334958cadcb413c36496e3a70a4d9405f80b30cce19bc3a348c18b3a2302679c28d051e133a61bccf325c630dab70cab1250e2dd2839c0cd057a43148394a858b3a166c54256df964656dc6aa56dd881a40cab6dc3af20655b660a38cbaadaf17ac08f56d3a1be4a2a60cd6d319160c3460c56d386020bcc62456d18b3a4e329acc31526b20c2460f56cf822a368a197c28b065d5b2e4169506ad8f278c83f898aa81350243515033a08640caa8ed6c5134551c634a89a6a7fb4ff4a8e48df807600e446f9470ad8b03bc4e556c3807a11dab60d6d51e854aae7a182691e1940ce9559032a75f43149d782ba9f4b0a041338fa49f130a041398f889ddf1c8c5534eab9be63bbc0d88eaaad7b1a5465756bb8e4645ba072c0e501c62dcab5cc967057145be59e96c319c541f683e863322dd5ace3918d62a8130a3ca0456af8852435a1a2c34106890cbe126832f07dd563e881838d871a240a461d103049a230a9c9c59d2725372e14584092b1d240e215828b1b950cbe197824f12055aa641682b8ad4b0c4c17c8cae9dcf06dc773553f8c0e54fab4dc3ed0276259ab4bc4c3097a182c41e568f87aa110aae5c7552b951aa63548f468227399c0898dd09003448c3b640599d7a3c347958f431e8e3d0402c8800ad1700f401c8538ad1339840898db2aceb4b14553558fa11e563c15d554daa9a0afa787cf4f04d23c3ab37c03d2c51537e1458409255e423a136cf431e3609b478641ab835636346d181c11b55477e2ed91de82fb1e0481f8775208620240be426b9e3636a41358f0ca49f5aec7a985151e59403692790050d524032927c6a70d5e401a8a3d24f0579015602a8f0ca21301dca6f50678b3e16745474bcb8d8a419c3514bc797962f5496b8bc692bf10ac20491292206451c84290832212257a8a3c42b0516538c894800f228d)) (q (ReplayFast.packedGroup 6 0x4f2227cc47d08f613e4b714987937e259618189ae91870c0c5f348b3898e47a2448c3ed07ce0da243bc30315a920ce63183031811203645889de8fef484486a47bd878630223b0d5c50f79006600c8435284d170e4db93431319156e2ad90d70cee1adc2fb946e8adf1e440bc455b851610c4208907101920cbc1f782e301fe48920e4c2150862276a00cd4270fee072400c44598df6156a0e5d02f13c10726285856f08b2170c2ce85690b7e20343b8840b0ec2445c1d781c900ee305c4518bc2839307240e547618b3a15a42df880b20862024424967c8b87167428593550ad25cd422cc50b0ad216e42e184592e8a47149058833226d11662e1856f0a1616742b485bf10122124938975d205e10b491c83af0b3a142c2b485bf101a1dc422c8bd318ee01dc96381c9839204f40bf844e8b87142c2e1859d26aa16e439a876125522dca2e1c56f0a1616742b485bf1012212493893550b862e1c43b842b1016410c40487db081616745d98b7b07fe1c44332908f0192230c19780df00261a1495145c38b3a572a2b7c56f1406228c4df456f8a1615a42ce93550a1616742df8809109249c44f08429134648e4817856f10665c5c4e543dba5c6265200cc7f70a1616742b485bf10122124938801907b6170c56c850b003240bc2b4859d0b7e202c55b8c348b8716742b485bf10122124938915f2652521c61f43db8b3a16fc40587752dfa170cb7c89852d3e270200cc50b0ad216742dd8809109249c4405889108120f6c00c96c711662abc58448b38b3a16ec404884924e2457c58340198b3a22cc4b2915f1a1e006463f49659a1a006457048b393be00644e143db91225d0c2858891116615a42ce85bb07b62bac1808b3887b7202c3ba8809109248d48af83db0e3635fc3448cb2916715a42ce85bb10161024459887712ca26444ca89f5131122ce2b4859d0b76202c4c38a032d3a22ca4c3c9910032261a557c809109249c48af8d1092cb410483f89d89123142c2b4859d0b762024424927111222c1c688915f13c12246448842d0812110c285902f12ca0a2cac78dcb0cee4f524b2c5690b3a22cc4b2915f22dd25962b488cd8b762024424928b15d522ce2b489932082275a448c50b0b3a15a42df8809109249c49aa8891155e267c8af8b88912340bc4d196b122be2af2433c5b911651fde4b287f70b3a2ef463c8867119a335c6758891190e224c2c5952f24a22134622904325c634c2448c59d0b72231442987d705ea16ec62295b7112123366868d2d24e21bec4668187109e33043a7927b20c63492433c59d10ce15a49aa85bb16fe523c4044867971a219c6754c79977a25943fb859d18f233bc66b971b12b2321a677cd2d0ad25c5c64580fb2e52312498a8d3a98f3167463c8d2f19af15a48f54c7997224d546964bbd92ca1fdc2ce9769177a33bc9da8809101621243ed9185276a202c3e98809109231e44498cd70b165d9c849866d2e7533be5de859d1a1a10846778d7292b303ec4ac57698b3a2ef49da8809207e2124bb493552ebd5da65d490f11a1133be2b486fb271d2ef62dc842925d525964b287f7177a15a42ce85bf1012202c42487db24e25da48c28ceeaed316742b485bf101620243ed8849230a16742df880b0eea2c4c94393432e2e330462482dd191546162638687230a41e25dec5690b3a16fc404884924e22ef4686859d23d716fc40488490fb647aa5dec59d0ad216fc40487db109247ac5de53b9a05e31da5decb390b3a15a42df880b0eea4a1c8178cde92cb4ee43fb859d12ca34b458788850b820064622880b190e1dd421980fb26a60a2c94382e3177a32f24b2d3b90fee25946b993b51012202c424877518f2335cbb393432a5e2c0abb3d52f1875335e216828b2b7931e6a978c7892cb167466b801916664ed440587750b3a2214943896526a640bc6398c2c99af4ed4404880b10921dd49458cd710ee328a9dcc7f7277215a42ce93550b7620243ed8849175e47ae26390790d0e47ac27553b98b3a35cc9dc8ba8aecb084c6c38118ac1b583467849598862085c108858b12b15c6e2dc971711fe224406f8570ae2f1674b69571581f6224c9a9858b12b25c268ca8d8702415b8637d85e8ab7b03eca749352a0b349c49458ae092b315742b881a11036414408c803903f11fde3fb859d0b72256482c95bd0b7e2024405884920865b8407d8d2f24e25c2439c8c371eae15c42c056e18fee256482c8d2f0b3a5b8282cd05901f6224c9a9858b232a424c097881b24b30184090505990d6167492c93b51016410c435905892b316e43fb89592b7a1ce47ab858124f65c6ab84d5b70e7223c2b70d3551725356639c86c492b31fdc4ac96031ab215a42ce85bf1016410c40488492c0659f694596fa9ab34ed4404880b1092410c6ac92e32516329ab01c42d019e4944310858b29860854079800b16b300e409149598b722d642b489590b3a49662b485bf1016410c9aa967c92b356dc4ac8581034e4e0475f4b598b3a2d649da880b208641666bb92e318c52d662dc95b724b216fc4048ca523ea2ea24acc0cf0c4256dc81797088fef1fdc5ac8b1512b22d9cbb2856915ba2ade98a8b3c92b316744ac8b330ad24d542df8aab1016410c9718abe92b310ac2ce828b12b24d5455e495992b22ada5acc7f716b241642ce95bd0b7e) (q (ReplayFast.packedGroup 6 0x1e241778a34971b0a1c19d4a1d8e66111421490a1143a174453c85772b022e34361862b2ad6193a5c6d34d26b929e63418177143229949628e95029e2a4a50eca5d149a0bbc51f47fd953e287453c87fd15012a862d7853a8ffb2a849338a29154e1c943fe8a7328f22a623fec72521761ee42ea82dd0ff92a864be830f147929e653c8a80951710148304a7f876e29ca53dc7891bbd29e652d82f7147929268fa8772943b2a7c5248a1d150129ae1f3829127e928765258a1d061225f250eca8d143a2a0252fc4791e6925be4b78482943b28745254a37a19643743634a1d943a2a9c39290810606281a51aca37281628d252cd3430ee6106c3f693b0943b0fd493385b1154e106c39292e31076211c181903f10921efc21e8a1d14a20ebcaa495451451287607c8121143a018ca6b4a51881e4f0c0ac881b03f9292652d8a4b05e22a024a2c3f50e4a2512518c5ab0cda03049a1925d24fd28ae193836c90e30ec44384a278b563f7224ecfd31ff612746f44a1fa17e0dbcaea4a1787b2444c1eb4a0b953228164328a7292df0c944b7497b9bba3f346ec427b9dfe37b413d900692ef283c53c814f14bd25be31a916705cd25b6262862f09791a6e3fe8a8084b32a7c546896d15462a9c12c867f0d3525aeabc8a2892d325a405d80b9141125a64b480c112dd096612c8a8c855b091c535425995462a9c39082ad04b225f41808a5a855b2a9c4bb82ad12d615d4514496b940a4eec06f8d5a855b2a9c12c8977238a0a2c215866908124234a1b896b015e1e4c8479741055a0ae24bbc28b08562a9cabc883b2ae625dc9399239069e299212cca8d154e096438f897b1416296434f86951e8d282e95a8a1724ce5394513497b84b21c7c95a8aa712f628ac50f8a0b140a109434493bb01be4a3250fd377107621243ed928b143e4eec06f96aa94572a9c12c871f12f64ad45bf88f91415288e41d884925a525ee95a9267145225dea728a1884b32a8c55387211e99054612c9128824f049c0a8496d946225dc4bd896d1542288c54192b514a1288e5418a8f144628ac5248a5186162932524c97f0aea44ec52e4a23821225fa4b6c97b146225dc524896d14fa29dc4ba8a7b144629fc2ba830114a12a263b6877a94ff5d345214a7b821225d24b6ca4912da25ea524c97b146225dc5248a7d14ee4ad452192e31076212495a8a4325a6288c93382f514a129264bd8a3112ee30fc54492b5061629124bdca3112ee2a2c53f8a9d149225ec51d8a7e949329ec6868aa507f24ad452496f12862289c178926714b129ee53d897b14770c3c51d4a7b954a0fe420d92b514925bc441d88470f7e0bc421e8a59075e499caa28a2692ef28c44bb8aa3171a31144b68a7b14ed31166228a7d14ee283c9bb90811076290c4248c791446499c9688a5098f3212485d930314a1311661f8311146530fe1fc92f9183320ec529c8491139293e20d956d260225243c09624946328c43908729150528c653f8725154925de5188a4f15122a2c53b8a53062a25da529d26705fe294a527ca4f183230fc541831512fd30fe53d896d862a0c444b64c1994fe25ec50b8a71083659849d64a4f946230645278a831542499c17f8a5c949f30645188a4f142a283c93382ff1415293e61f8a6914de0bfc9338a4e987f4ddc61ad4ad107530665188a7f153a499c52c82f7147528c65188a8c94f725d48468a0e946330645188ad9153528c653d8a3095b351e453a4a7ba8f229ec56c8a969833289c5118311143928c65388a69062228c25c6ca83062228fa5bfd0eb20f64dda570d3832ae52b662d483f928624d623fbc5a926b107160c281c5250d1e9e0c3818517051c9e2cf958c88fb5874a8a81a488f711ec23e874686cf108cac9401980320d9c3938f9c8d7f217c15e4459a4e2061c22c436786ce167c00c8d62870f1e9c1c3436795c22dfc56c8019083610d42dc87391aae15a49aa92df22da438440588130dea1bec34290430f7e2e846b18cfd251e0fe4a2a958d0862333c16386d90cca103c19383af0d7e0d9ca8c87f724252dfe56c8b7f0032355c96f880910923474938902f19f92dfe00c8d5725be2024424927119fa00646ab935517424b7c404884916fe10c468e9111081616ccb2d84a313e64fb49fa8211014616141ce82e3192d2dfe2ad928b192d2b6600c8ad91642355c2b485e107862fea56cc0192e022b8400c8ad916fe34745c68b20977b0a4400f4b8da5be202c404884924e2101c6b1969d19f92dfeba792de95c30064b594ad98032355a4efc03f2c6907160a281c4936f11e46724571830e1bec83144a38aba15c4079874b094617c41f280cb1036218c95d45bd874a0cb40d240198b7a006438f85b91e0a25042b489b718ce16e4782842d0e3e5a342ce96ba936f25042b485b91e0a5cdc9f48185136e277cb9b8941136e4fa42dc8f050e3e1c8c4558ce30f061eac1c390a1085234424dbd3e90e4622aca8f8b3c932310440678991136d156e21884110516156a2dec5bd00321c7c2dc95611e0916f600c93e9128206142b4859d084e16f24e4cc19139113e627c84ea955f0c34625499f830e06144cf49dfa4f6160475f902f034d276e2f293f8855b0e3c15649c38522444a4e0c4332b7926dea4a925103ee162c0ac87f12ec926460678411292a07dc2ae815912ce) (ReplayFast.packedGroup 6 0x40bc5474cb989ce4c42499c72b19190b061e5819d046f196ca3e83e51265011611b8045058231dca608c8c858301149c342858bce54c2022c045285a5124a158045046e525c0568285085a1024b6f865b08860ebc66c8695084a512c38c88510ea2213c3d58ccf17be32dc26382c12da6152c275428599722bbc2ce84c725161a541428cbca92f0114a4ad28b109a523e8219487ae4e333a2dbc5b7251524b6496865a850b2134428933b2da61d44142546f8e0a3d2ca25c6fb196d5126a24804513ad51262c2804528591b5636a8330a863074c0ec844e985302e405b8c28a85b1c8c671542b808a2a52a05c40318654fa640291ed05054f5669785671a294f463828a1bac1a3d2a022c045046e530450d85b9084a4f5478293d0a7ab1bd42f9960ca7a316849c6538b8ac24cb250dd4c1143530de2b08b2a943716e47828b1502c24f0c2c5904b2bae103c81284252b8658349c742d3986e339a022c237008a4e2c1698a1b07054ec637d8b0694371e6400c8a1b20ce580c9d8538ba5da00644be913b1519476e37d89e0808b0b4c022479980322a02169c71f0b72476c78242ad898e0ab2022d38b046e0112156d33b050b150c275404580322a045538407085a110c817928b10a61f5c42690430eea168420287110e1e199436c93b127ae0a1415680df298616442c585bb2bca16842af80450a750ab694588510f321a5421288ff05a60ab451953b1a516214c3eb884d208616ecb1c88d1151929a69388a68a7174bb42d085852516214c3eb85290b754bb600c8eeea59f1bec6e04237a59e08dc63b40ad9056494498281530b1e02b2967c2371182333a54ac01914c908de11b938712622a3e652892990ca31f21c1c019143108de21a85b91e0a4bb41c18a8f152a4e2c591823711822c8211bc3f9081a105c96782370cca24a439352cf815e07c4b158775075e202c9d8855f259d4ec606380cd0f9607940f4808302a92a564608d62951f4bb41c18a8f132200644608a10951f0fdc976840d151e4a2c34a884d2db65102547c01911822a3a50dca1b24f6355454a96d2a717415497f80cb018a47ea976c2f11182315a522c01905e22304522438387064bb44e553878032296a976c4352859451617889ba8feb00644be438385fa0bdc4d742c98df649c43fa938a840b060c1c18205059a0b2497643398b5a0fec060914525c620ec42287af0ea60ce2958c4232561451633880c1228a4b8a9b4c40b2b591b9604481d90dc94d760c894f727cd4d660cc95629d9b10c47664de7a5be379a9aac4bf2c2a4322997c007000606b296fd65109394b1e03390cf26f136367488e7d037236326f4cde92be612546f052c5808e11ca888c06f0349046e002800302352d865b0911116f14a960029368a51f022c042801e85d7183c17586809a6715c43fa959699530fdc3b742219a66088465482f7181934ce6448d3305f62fb2679ccf30b2d4a360f281e1051b023c2bf4237857a0afc11b83eb051a1f2c10a82110b2203dc0aa969aa44b176c84193f8a41701b40f451fb8f9616342c5821504260fa407b87f1110604ea3efc6950fbd47aea8581e08f6b0fec14387b4a37f58bc06d85f52891465e07a933882af0cb40ab92baa323533418b4a49949254ea3d0d17d2a250a661fd87a105321d7a8b7c30305e22f3a8b6d14b23da04628afc08f0af607aa89bd49703e544beac4884c85370a6c3d7508985264222888c22d169d06560a18194a21710d40b28cda8f371e6c1d64931879224c23efd5970fbe223286ac257075941ee38295211e95418e26386951a75418626393108f6b1a543da50418bea078a803c431270d3f4e14588e89f3b16a466b49c1851627021b9c5a918324d62056c0cf0fe20dcc0cd80ac9bb3057c0fc4d5b824a007a69dc4f724f2565a498c431126134c619083b12b31343e2f5811899df0fdc3949196938317bc4e04ceb8106007a0b2d44b181d05560aa8165003d079e0bf81e684430c4417f8bce843f087c11087ae99cb131ca15912f27a1335e343896099831bec5394c7998f2048a279c55109e528361ff8405141931fe2d4896092ff16ac4bf4c79ac5e3116050810a808b103409e815d03e602bc091910b008930fe2f591fb024529e63928aa694bb52449714a1d898e51624bfc0c124fd25c6344896092d3168c263932e911b131cb6647fd88f613aa12cc259153e1ff444689690e664aa24b4ca8d143a28fc4b48a29084e25fc50c840514ba513c4b84a5da32225f251fc7332ac125fe4bf8a3f14b928764b484090e661744ab0955f07d610a450e8a28946b41f47a54a1d954e286450e93850ee640fcad84a1d815e0ae4091811f0076017c9ed80df012e543c25c85770f124aac51a4969a56a245c5148107254a25f2446ca8d0ffa2a7c12c888d111e28744b480d91c1d2876546888d24ce28a4446888f143a1dccb9c4a1d911a223c3999277080e109c1f388170ba210ac81f820b01be0b8cb878121000a58ec2bb8a78911b2a344468a1d149528fe17c8a3e943b296c179897c911b1ccc40b8a1d111a46fc224842d145129e653c8aa6911b1ccc2e88427187e560444680df04165cf43c0488d823e5c3c090962f000a223261fca1d102e0f5421382010e6617442d8927324f62944ac09177034e160c25684b9294a296c52580df0416)))) (q (q (ReplayFast.packedGroup 6 0x19ce33992608fdb28140b487750efa1eec423960728aa0ebc74b4673a07e082c10f8126882b20244058849208610549718b8324e22e7220acb8924e22eaa017c673005e00cc50287ed086a261c1e295c92c121054410c30316c91fb697f8673940a00bc4c383c50ce61fb44618c3c8fdb106450290550b3220cc0c89323154a0edc4704673940a00bc4c383c520aa166497d95c31a5e16fc404880b207e410c9e282d2878b0f241e245fd88320fd42df82c70bfa1fb440445fd87ea16fca7c830b1a19143601984e5910a2e820bec88519f904a61db8bfa8163106420085a10b7e570487093231012202ca7c80530eea5a5465c80b08187168404ed4f90b8100be094942d02522b740948c5d066628140d78b2d2a6204a40be9519005e37d42028775208651840f7402f883210142df95c12646202c029877520865a540f781f1024e1c3c388814d013a17f4286802f01864e8441084cb098e19ca0becc71025300cc0be8abd02fa04a4596803309ca2e943e3880b21a51f1e20087c689cb05f40198bb282fb28140be812909ca2cb420087ff8b7e202c3e3c77520864f2c38844e5965a04a414e85bf0802202420c96eb075e53e4aa28d108407080c1bec4e50ab10a7650292fb1a7904a60198129157a04a40198bb3025200cc0f3d081174104a60948a0502fb4bec43b8b148253281409492fb1a7a358c0608a5910f63442094ca0502524d5c693889906fa340c1e4954482534204200855f066628140d785610ada05f43ff9357130e347420c8899204210f4105805306060ebc09487c703cd04a6200904f26ca1b6c14e8128aa6304344c3552d931a0c0c4c14c37986e2ccaa5ad4b518c5261e4c3952d26ae34f44518d1caa5b261ca8cd357189553ee2cf85a115bd53a69948c36a96b158462e542d80662d929abd2fb14094bfe0198a0525f62e4a4c3d747130d458ea2187b89e670c245b24e978db2503a5a5d6052bd22d72552c8cb07f22a9220acb4716962cfc5a2841528592ef60c888ca91c3158460145f38a8220bc31884c28baf0c9ca5a89c302a9144603394fa84ef3ebc2aa8fbe844746c425f4033940a00cc1118225a6a6066c0cb85ef01f610cc0448bbc844700cc10bc0fb024100cea748433066628142eb840f25fe40940b090550b16088c10b817f0e12458c02093570a1635542dc87391b6a3a5c7998f0900663d5c28895c313ca27da019c5b90abe51142bf85bf1e4e12344048277006608943f7805111c1175e5029519064e06742f983c9296a44d4127904b2662164407e815503c204ec2eb803b23460daa673d27119cd547e3438d24aa334e3c285550b8a1616e4ae185611daa27961848c5c8b87170c4f25503860a0c3c62554fd86160c1c4d554e9886641d4502538f90ca2c1c61e932913c12a1e7a58ebd0aaa3cd2523ca9b150e228c52341958b7e202481f842721c24e3ca8795130aa60652552c3f518e1293600c8aa5149a0c2c5414d9b9b362a1aa55ceff04e637caa52d46b0241525e88295029f9b26bc0848b529bcb0c4c1828c6c847719a493f417182e208ecaf04ddd8b421674508497baa5a202a46acddd12f63f3446a8de4a8cf42f48d8428184fa0a0478f4f89886653a41084a259f1228927d2cfa529554d3e13a8bc0a5db583ca0052d58122561ca334a05a5da28147a641bd9d2e06f46da51eb88660a2c11c840d25aa143a502ca050b7240bc39c4a078eea281a502c019140a47aa5decbbd29c5094634c8250a54f018c0484a3390ca2c22516c2751e85281e5038a33268628b231ac53305ce0b8c84290830c6a21a2741c28b081a4d3a6cdd4fd142529ee53d92b0997b00647778cbd205e01144418019145251e45394cc99d06366a65ec7990e560064819804510de28a2441d497080e011465e850b23d60f34a528cc91282110c6bb83e908262ea459992a70f02202c104820b0b7e05fc06f855f03d2047c0f28083018e220a65ed49723d65adc38f8d7718c632f48238b32a9fb291c8408a9a8e471c8c68854f795161e02675c08919d5533600481e8a95b006454354978b723c14a4b51f58b7e47d44045497a92e21bc81953259aa615b46a05097880a4c9499185bf212e049aa52d39d0a15525e0229033292e23045d05497808a2e4a0bec40502f951f6050801ea897048c08f805f012d4f1e351862b0d8d4a6e08f929b02452ad62d0859b15691ebe9e39020825304a43d754498112007a0f3c83b108a40fc3a9820903ce51d24b8c66b080625c28f5c019153147a60779324a06724cc63b47ad80a602c233ed6b5011e04f4b7f81e8878b0c9c207816125fe067c8f5418988320fe42cf85612d525bb4991880910160c0c0c8818920860f14a2a87270f5a1b6c14e867c997b41d41f483cd080e53f2499ccbd126601145b98c8d270e32cca248c21206647a457583f911ea167c0d78c97112a40fcae785c110261df40939020a06747a4575840d0b3e1ffc2ea83af206637d2a24d387196647a45759081192d47a68f49397193d47a68f48561194947a620c859f0b7e5bb440587752086515439386d923d22baca2493cb184147a61d7840f02c24b348f48c7ca893103420c859f0b7e5bacb6d880a824f014c09381eea3d30edc5e9419589ce47a2058c4012c6602c40f7802b032950b61fa9756a85707040dd964e997b) (ReplayFast.packedGroup 6 0x27bc61082f717851d360be85e9050e08dc3f989cf112e1fcc58a89bb20b117a6143817d0bde17a467e867d987a4b8c33880c1120d17a62f78287046e1fcc5834287850e19f402285e9194919f6143817d01f6089408c80af18c6242c6ab428782fa167c11b87f30cfa011419083ff084249c4426885120861d44441875f050e1d34b7d4287992e0a1c62b4339850e0ce244bc84d2086220e59092e315b91fb64dd888282fb225c11b817d0fda16844f28d11266215740ce89bb01e6055c2fa801f0112078c2af85bb2ec620224f2c5ef1a2105f644b89cf02fa27944f789f9918230824f7c30305e22f4a4f2cc5705e2325a0bec5ef02fa30f24e7c2370fe6273c2f78b0693774cc42ae819d079603cc0ab94491cf5225e6bb87ed0cfa168493888510ea2213444b8c570e9a308244bc0452b1232ca3f6c2370fe62cf23a6c695055a5b4a2f4c7ed18c50e161d983848b6f159cb694593a5c6317211bc593046e16dc62e94231aa516de2c98d6e846f08dc2c989bb13de27e4adc93148b2708dc2c9850b008a15842cd874d2da632ca2c9c2370a16164c2db89e50ac2166c2dd874d101221249388d3d0bd210cc37a88971a2127962b0929f127f0c2463845b78ac2166c01785bb291e202a2c9c5610b261d345014593805e26cc4e9931513b114364e593e31405116e3718f60846f08dc1ba845b193e354c62e85b71add116e11b8375008a116c164823708b6166c2b096d288b70dd40228ca50ac21d34659437591264d4c07d858b0b26066c0cb881b1f22376400f42d3805e30ca11bc45b06ea0b4c11b850d0b4200bc99485c118b230ac404880b07fa21243ba927103de30e409e819d079607848f68f7b18bd14369948c4288b70b4c4f2823785a608dc4fb437596560b4e11b859b0a1a0dd44968045086624fc169819d08b61bd42f4850a85a700bc1698a01265230b2500c02f0ac24cb4b708c2485a70b4c4fd493f805e142c4e8938b184d0dd6286859b046e0dd4496d3272a750dd6017837511c30c246194375805e275a14dc41b07ee2024405881310921dd43df8a0103e20c5c1ba829a8a1b1434022859b046e30dc2df880b20864b5c49f8ade8a1b08dc2858237271e143458a8433033a116c37a85e888b70f2c22d450d95ba08dc1818309130508de33e8aa5086208dc1e5892c846f143433e823711c2316464d82f11a4123862d08adb11c2345a56dc04507fa327c178869528820ef45dd4aa58cfa011411b8aa51a0231643f68c9a954b08dc4328d02930f49c4814891a8a1b08dc2868b0110ca2c92286c2370cfa2b9499880df11fe2c6a11bc67d008a08dc1e2d53b2ae21dd440596a91aed08de33e859b0a1a261c11b83c4930f2b9cb7b8b1c8a1b19f42cd850d130d273e56e82f115d526d61d88b06930f2c3c57382f115b524fe4ca82f315d924ce0178af891c300bc65d8c43018223842af85671a26023c4998c8511fe1ed406f933119d124ce1fe93530bde05fc674832124e2449c42683af0eea44da470d6d30b76321440485ef1092582a461c14f09ee15842dd880910161ec43ba87e924d2146426996d3192d220e99880df1a3223fc64347eda25e4a2a11bc19d0796157421682368cfb089410b450d8ac223321e2c56121be4162169d6e1139d0b269f18d76853b158449f41e78ac21d320c4c2f105ee2b02093c16922bd00ce0c882c8805f00cc14e8189066600bc02281271766079c55e41278666049c0c4c2d316460622169c033053b4e5c5024189866600bc0c7893282c3280c84089f280670ccc017804500662d945d988a3174100ce199802f126628140b0867d006652d417895c280670a740b08333005e24cc2118033110628140d785bf2646202c0c8904305a62cac59e8add03122c52169c3c505a60bc461e416180660ccc0178883140a0f3414e850d0abe30dc2b3856102c25ad46a1450d853a0ccc502867d005e24cc2118033110616e4991817f03221fb40b09227160d0a761998a050cfa00bc499850d053919f6a198b2c8a1b52d417995b8853b0ccc4614033866600bc02280332c121684b698932806700cc199802f110624cc50284230a1a0a742af85670ac235bc6a182f12b860f3433e48c3805e47d449947ed879a4a32286d4b5053b0ccc0178933084616848f44033866600bc02280332c121fb45b240338b420ccc01789330066542c8fa4033866600bc49985a100660a7450283c9064e1432019c333005e220c02280332c124e6c40488492ebd00ce199802f1266220c2d080330b72230c76a91f4918716840f694e92b8d143621485b90a1a0bcc76a450da7364914404429da96a571c4df4127805e01145b24033884652d4ae39323032226d2017c127140a00bc0199397157a0a74093850c9067108450e47eda65a268a14ed42d024f1fb4093829d140a00bc9cb88768fdb049c502802f272e2b72093c127053a0fdc2d084190666281401793970a0e06bc46188991066087c3f6855f212d049e14e8a05005e4e5c47083c9024d238661e947918c5230e1818c168ce74d0c6b1429d940a00bc9cb92fb162a281497d8c4b11860a72093d4fb2bda10641998a0502d2141c0d781270b7e157ca0786d918e21c3c3f686731075049ea7d95ed08322024405903f0eea40841058c7111ce049a461d0811a3920ce2cf84191132)) (q (ReplayFast.packedGroup 6 0xfec22a8ad305962b5c3358cd688ab000422a803289cb2bdc1838ac488ab0e2c1838b38869700040be80330716139455e403380663174019859b05a64254638434987ce49d2019c349006617cc4a98d6e806700cc4fb834982fa00bc1a4834b08aa166c3aa8bb28697338c4518cce869300042b3802f0066275c1a586e325ae21043d1850d07f6102c88b9309075e26bc1a489e08acf159c2b6893b08ab4b5c22a88449277159c9948b3c8adb00bc9948af88acf00bc019856713ae4b5c42287532b09159e4ec89d513290d2e0198a02854b0d2c1528e1a869738fc7c14033800200bc019855f06964c242b68567011e5b249b4841512c9159e2b680330ace3fe22b6c00106964c24019855f005e15842b6808f2d9233649b48415120e30222b6c0330ada4c944518d4c86970004019855f005e0d2c49d808f2d92048c43b83cb082a452c4b2ccd5120e300a49dc0332c2e0d2c6b7908126491d86a6681ea86970004019855f005e15b43b0808f2d92048c43b83af079610548a5893b120e0d2a49dcaf919c6242e8408cce86972b545f3834b182d241e1168d9f04ce3bea43bc08f299a5ad23b0c76119891ffe0478c792d91159e2b38d428f5f04f4b274761ab422c622f9c03302fa58222e1c1210012048a284c6710209105603485f2878b25ec2df4033800214242ce83c5082a4c248768d771ade00cc68844158a1215fc55b43c5800214242ce817d005e0f1498484150b75164ebaf8ba88aff1674060893a8a1314240be800117424c246ab8d53006633f2284cb2d0afe0fec28487ff164115fe0178cce8a132cb459e8d6f265654ea1e2cb7b174a2ea455e8bb3029e0a72000c001189600041e288a31a790f160008d1c866b4d5436042c78ce25d2a000c2c70002315c2ce876105a600bc8ac8a27268d0b1e00083c4851b1b8c6b14001861225940be83f500020a340b191a10a12106419a8d771aae19c4163855f02090cd60be800102c6468428495d90832058c19a857f25c60b1c422855f253115fe0b191a1019640941f383e310ca0bc46888cb302ae206cb969550866b058c8d08865032a33f46a0819f011e15ec0f142c7a5c619c441d933f207e0ebc3d7428d805e16e414687390d063d843fd8d76851b00bc0be833507ea16e46aa8739051a15843d68d531ade20ec2c9428d8b720b1c1468f56858f10642dc95c126460b1c06f817f075e5b242bf81e8866b2e6cb0483350b7d02c605892e28a1302bc5d9890b17410cd6405904317664b8ca2a850916ed0a1e20d82c6800305f41438335120e168400080df084e57321c4c42728b10cd658a8287850e000419a80df0b42573a0abc19902ad0a1e43b8adc825721343c0880b0f3e16fa000c17d00020a1c1c485a102561704405877513f2170a1c4c98d15622c2c2ce8754850f05f4000898107120a1a4ccd58327690e264728389031226fa1c4c02f071226ca143c5a1050e2d2c4c2d3271fb90a1e2d0802f133a0a1c4cc498193022614ad28754930b54b44c2498193020c2455549f98b421d524d0d749151506262d0828682572d6c99489a0817b063c64740b18ce220ec3d68104800328044fc81890162141c6258401084e16842e095cd271a438c404880b01da03a4273903f043e1dd499d95132c661b2c2a9812b017a0002483cb5b110a2e2a468c671120e23420cac567032928060c48b1493f305f45c98189831205f45598a0113f25bba500ca010b3a063c5754ab395662ad44fcc9f927692ad65b582f116b92ace55988c1155927e64058775268627e2552c86f192128064378ae2925b2e84b8c93b483135b2419a8189125a28045528c4f0ace318a552c4192dd6289e1de8bc294031684b539752925b00bc6198ccf0182296443d8cb683130cd456e893303122c8219ac17d125a280419a42878b82202c40987bf050d280601785c11016204c3ba87bf14022d94143c7751fba0a1c8114a0196ae4d0c5bb49e5877a2f4a4e9cd3f2102352a4ddc3f7119615348c8492d8b42167455943c582fa2d92058c0b11a4e02c4ad783c5005e24b4661491b831e40ca489c7730f5b40fc424879f8f3e544a1e2cb15016326ec48d80b105a60f1462e40b1923602c41e282f1193e0a6c6a98a591a050a6e1fb80c28163246c2d0802f0162244c19c8cc6816306bc0588561053616842e0429b87ee168420c880910160a6c81f821f0eea40843d6820a816306bc058491b92362b720c4d3b5031220224e8c3b11779246e48d880906064ed4565491b92662cb42e0818987ea204c3df93470606246c1d78188939f4ed45d049bb82fa26ec55a83352ba217024ddc02f16f50cd60be8abc8313062419a8ac6912f3b245cc4839815e4eaa025c04b2486263a3f9ce0f046f4334813417d846e05f43f6c38b284d19f610a85e986420ec482b417d8cfa17a40be802f186626fc8f38c568e9b47542e0467d95ba17a62f493290b4205f4b5389f28bd305f44c98b2128460c1456b4389a65216844e989d101820ce69938a26850f0fec20d88390711067631c91b082fb08dc3f9817d050e067444b85e9008a1fb467c8c3b1606329421283388bd317bc684419d850e05f411b874d112e17a433e93310aba06744dd80f302ae17d400f808903c6157c98a8c4a8bd308dc14385e9112e33f44dd8be919060bbc62048978bd2) (q (ReplayFast.packedGroup 6 0x401989c117662e4c20d809d0b6e273a0cbc11d05c609342f5412781f2023c2bd81572e5a11b499a4033806621bc00083392c9200cc04e85a1206631f464b841f276a573440580df0eea20e408f4033805602742d080010672065c019903302820f3409396092da5065e0cb80010056023cb64812301be033406381ef043e23fc5d0421f81be00ac04780f70b764a2c47f884d1ac65ab46a94197800200ac19c96490812023c04e85a116e631f421681970642329422180f301ee230c1d78c9f043e449a2ecc2f716a516de1fe880b279e204a19cc3390b6e00acb6480df11fe34722dbc09d067200ac2d0808f024602bc7ee84fd92421dca19cc02b011e02742d08c8d0246325c0578338866b023cb64812301be02bc105917d2755087e0bf85ba83df1f2c9bc418f883e1064678418da6ee2e820a0c03316f5030e2d0885a80570274000802b028227040618b9929ca3532061c02b028200044e0809d173234541fb818d018633da0c6c00113822e6485d88951a8105060158141031a2e620a0c001028200ac0cb80df192623fc6a0418d954a4f6464941418056050464988c11a81050604e85a119024f54b69402b800202742d0818d05162704015840908561704404880b20fe55e45d9402b800206344e0809d0b421704404880b005603a4076c00105160274abc90bb07c641fc69e829b1a2103a65d9943516f500ae40987bf1016202404e85a10eea590c0a093ab005654ec1fe8849207e00044e0818f084e543c98095132752087c27380ed01d21ec43a485530d9613f20c7cb93277e2eca0c6c18d206602742d08e64831b027400083350b6e59240c685a11742063c64b418d87fa16842e08809101640fc42487db0eea410c0f78141098e4a2c3138b7318fa32cc47a951327520634b7245b78b6e0ff42d085c11012202c40988490f7e5d8420d843d06862ecc9ec8cb28b6f5bbc5d04335800202742d094272c92065c06f8335192e16dc6ab4197881210b42218f850336065c0e98d0e866b23fc63e8ca524e211e442887512be90276000809d145e033c091409d813a2c8205ed2fb0445027604e96c901be17cc58a88ff15d64bec2f985d9000202f404e808f02460334b6480df0b72088c263867284475b240478123019a0a2c204964924ee0cd434c86bb0d720aeca958222866b10ac145801327f2150432383348ce72ac421392850d0a35649de8ac90e7252aa2f9c5d90b3a0274b6480df2b9e2af22ecc001013a5b2406f89c111fe2baa2ddc57b2081027659085bb0bb202740008b15157a59248e292fb160e0ebc57c83212b322cca04ec5d90b3a000459e8abd013a4ed458390bb101117665908aeb27b22af22ddcb212c5a00044e0859d1199166e57582f715a902761fc809c89b70fe469540bd800216e405e859b167202f400085b909b6166e39a90a107d623a226dc59b09b62c8459e8aeb2ae620ec42488c48b3702f42dc964b15f1136e2cd8001017a10248e28fd325f60a2c5918b3d24962c8433495731076210c42287d50fae4cdc2dd80af0abe136c9ca8b2a8b37000405e8fd325f62be205ec0010b3602b4928939d1fa616642ec85f31a72246c68e89f5017917ce5ba8b91172a27d45c545d98b36000406792510b321764ae780df023d17662cd8001015a2ebc0008fd3015a0bfc5b9459b962a2ce459093b51016410c3fb8b3c8adb0fe42cf88b50e590e1619083848acf1c844b84509883e4d72276c42f2381059621a816489cb16943fc436386c6227a232c5a725e1118eadf941488ab157c96f437586ea25620b8c6e902e10fee0668e8286972a1412c42d380323772165c5ef12610656398872682fb419c12c4167a06631d20b0c333197902d609c86d4803306bc00c405387ee532a025c72b29f100ce4e080448003012c000817d00660e2c05a94fb18ae05842e08809101640fc424877520860b4c56e88e728ea109c871950f2a264ea40a080532e2105860258c70816b24b4555404b816a4ca405a8161069602d42d08033009615ec000838b011e5b2409180df014202bcb1796330bea1dcca8281e2816b000401980b506960e2c4c98b230ea902d6019804b0af60d2c000838b005e023cb64812301be028443b83cb113e036c0b38043164614f40f180b50db205fcb1b9663107502d6b64808f082a2bec4838ad6809702d4025819521024ca44f94195816a4ca40258a02816b0b2c025834b000200cc1c589531325012e05a804b032a42046a041959a9a012e05a85a1032a00bc02583fb0f8e37d21fdc02f19c60d2c200800100660fec1e58c171a2208b41778f09196610fca7687730ce50fee04d8c17045a0bbc77e8cb304fa0ecc13f91171b3e344478183e70112055c35d972d24e902d6000803307162c6422a83fb00020d2c019838b0596167c272889b1642220c338883b1086258442487db0faa1a149d4862325164b2446884c70d1a2bac232848f08c602bc05a87b10856465c27686cb01be03b42ec81190e92020c0448d5a89cb000422a82cb00660e2c1fd8509164111560008033071624ca025d14b248e44fc11e823f23da012c001962085970004019838b167906561a582cb032a5d4460a908117f106561a582cb032a5d444e9419586960b2c2d085b90ca21cd47ac8641032a35ca165c001069600cc1c5802f09ca) (ReplayFast.packedGroup 6 0x19cc2b08a0514ca2a8c169857b09f10b4e2dc87350ac22a8c16985b318ce28a2339c315147516ce0228a8127262a322b0c1e70ac216cc022816100023f3c14395db0ce6106c0b0938d0df60c3c5a246738ce616cc022816100023f3c145841122260c3c5a146738b660a1c022816100023f3caed8987170e106c022828b082204340b0842f0cde438c3429087053a545c126824f000a431cb3391f68cdf0c541878b508b6701140b080011f9e0a1c2d985f390ca2e1a2d9c161000201147e79309172515860f395d90ac116161878be68ac305843aa432f851610bc86b85f7053b10bc197908683cf136c4be81e7050e01140b080011f9e268c4eb947905ba27820f3c04502c200047e7828713461044a3c89e1085e079c2d9829d02ae0324ab78339849a40e20f3c16113ee079c5014045803201142c2828782c200ac28540458672296c02281610002102419c865b151d011614381610066158419c8673008a058457591e7192d158619c89ca850f0ce4143868d14b50a1e0b08033067219cc022833302c2265c33785f3050e328488c880b061e410c5e3428782c219cc02283f30672079c2b08287077a2f522f9cc8f0be632122c2ca5b067300640b085850d321a3c0b08001081200ac285865b06711a3e34786930d32058401588c113e51a4e0b08693006625d234cc16100661fd2349c161005627a2339c161006619cc5b993fd0d1f05842c2468d82c21fb2339c1610d1a19cc4a98cb28d1b19cc4e5412b82c204aa339c16110dd19be0b09033138e079c4e645fd82c2142c4f0819111960edc4d745f382c2079a0c9c6fd03261d1a156c0e305590b4e00c82d314ed16ee5918161162a27a43a68d1c8aff04cc0bc457b82c20004b328a4a8adb41fc583454396123c4467f44f982c2000455344db82c200ca1e2c0e52a390d2e9d88b32867321944f042ad81de273214ec5b32b4d0a6e7398e710a9239a210fc0610349080e1fe8333045654acb2e82028427452c92381f882c305844a0421184ba3022101d5292c850656202818509ee051ca5c964f0ee640fc3f7931104064d120c7c3e52c61062627b888d08c24d443ee41618032597c38f816110ca1c8a0b0d59b1ddd052e87b8bf4825325dc07396d881db1214868806b042103ae3e5821281d3176c8d840e7828a052458640c38a861d9a058d1a92d91027626393110fa25caa029d043032900ce04e80330056006402980b114aa030c4358a4681872a6c6cd94e5142502c601580330186014e0158a0500322994073802b00320274019805310d62a345538a4b07fe02c2029c09d01ce00cc015842b0032014cb898a8c81cf00ac502801914ca039c015801914b628f407482ef1495039e019802b140a00640be8a5b151a2a9c4408a19141a225481f88490f5a543c98093a9020a0f1407580e70d261a3c37b866f029503a6015816100320274adb80cf0c4204f45328aa7053a2a4a029c019151a286452580532e71030eb7a94ac813b030c0158019151a00ac502801901da0274531856d14cd0276076802b003205f404e803307e603a40c78189149a15b4b7881291075063ea3c8ad90ada29c20c4d725006503b6015801902fa02740768a9b148e00cc01580190312284ca1d903514da199426d4189806600ac00c829b112a42ec5364129a8f21eb414385fd148103b6019859d084e17049c68809207e1eb4810855311650276019886f0251014e489857e806700ac00c8a2900a600cc04e818e81d3006454b82ad295900ce029802b003200cc10f84a31415014e01580e901da014c015801906ea282a029c02b00322a04029802b0032296c0158a4480a703b4adb805281db062407642d393ea2a0a156c9f5153506260158a05003200cc53282d300560064156802b067200640c48a4a867300645088a09276a202c1818a0685a700ac00c850f0d0a0b4c53b88751a5e283c54193b5098e2254405933b0fb61dd482184fb09f10b4e16988e2855b29dc5218885141d00ce0158032843f219c015809d270e579400c834b2da5065e8e9844280a700ac0b0801900a600642dc95e50b021ce434196752031063e01585b90e6a4bd49a980fb08561cd4a1f927712860f52094c02b270d03b601580e9803228a204ec02b16ce5c5400c802b01d22a34015801901da027450c40ed80322a9a074c0191495030e0158798817b03dc92c8f8480670b4c00c80331431027606088d0806700649c38a9900322a3434a96d300664a2a029c161008a2882025c6950d0e2dc2019c84d10a21d44156402b80a602740008033051600ac2d0804b0812471497d924b0b82202c3ba907f19c64eaca9d80af1ade15ec9ca4053806600ac00080bd009700ac074809d000200cc04780c3031e03b4029821f0096103419c820b01be0474057819710f604a219cc781207e41fc40493b51ac5012e0258223a76a333a076c0e90066347444a93b501da202a10fc053076233f44cc8d10818703a404e800100660a2c21780c28097330c65b83f70095065e2d0898519e1049e217828b011e055c09381968283117c29c40e9800200cc4e0828b005602742d080e9081259248e292fb075e088c5d78b8702822e842638bb32496063433487a510862e942bd9253272903a604e8001006627045c983f70836087c0a080e905ba1eecae4843c843f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a542da83330822178c857930503f600340cd80eb00d201ac1bb838305fa27da1c1c2fd0e4a14321bbc7050d06551cb068fab1dee3fdc2a590170afa07744db83771f9105f6000817d19550b4e428959682fb05f417e805282fb0004019833302fa1c7c7829561088e102c1c58963079650c43418f55050e2494ad68dfb1f5652347c6417d8002014c169817c868732cc50182fd005e00cc94a8705122e286a0bec0012276346a070c2ff13fd00ce1a1817d16e600cc5d290af05e62d92019c34300660384392841b25ae20ec42497590e350d0e070803302fa0d0c8578bb486870bf464f872525ae510c41d417d81c2272c0be90af2b7505f601980e10e4a14344fb40e181c20e2c0be8ba5006603841c5817d070a268a0bec34301c2102c0be87330e8a0e2c1c18c9f1b7e340a1c1c03301c20e2c1a1817d08161ccc3a28383070b0ccc34181070dc6039473043838e0a0ccc34191db0706271c6df89dc8707041c37196c51cf103865c98bb7215e27a419986832a8e32340708c048687011400082d3a61241ea156c00119550a1e00095208473169437184d309aa21b496d41918b4a1b8c3f490432742147426892da82fb06440be8239006632bc90a80af17b6325a0c8c191175e00cc1ff93b7174106460c8823900660e2ca328d6b0b4a3e8c6b0423982fa00cc4e48d39215e079c69342238cd619a462041e78b4a13dc3bd80af1a3a19a4a084191939600cc1ff89ff276e27ca0bec053025700044aa4033996600cc17e8a02806732cc019812b081600bc39981070e8a05f45c48695070a2d520bec2ad08161ccc3a2927307161c1440b81cf02c233fca1e8d0482c3064437d8e50825732cc5d98a0300660e2c20580e102561d140b0869525e650f467f41619ada55d4682412b94061c7c89d8d62820b00046b44053800227f2019cb9513d6323c01990af05e63132022c0011a6900ce68f943d1a5100be0008d7c80570ecca7f401987c60852000c161008a05f4000802f081a0a2c00c843327d604ac11c85f7210e0ba403480fd164604140158033015e2612019c28b081a586ca2f402b820a05f40008019008a0584017812b051628140158433081a4fac11c85f705d2506c591866500660a1c6e085c10df6202c0298b08825704ac20d8001140a0a1c0b082230b42079c09582d3062a00040b0802f008a0a2c00c80331a190b4e09582230b42106c0008161140a0a1c0f3812b0002281411185a102c200bc022828b00560064019880c844704ac0b08001140a0a1c11182d324e2214c3eb93b5061e05f456542d3825600040b0802f008a0a2c00c803302fa343457f859d1161088e095800102c200bc5028045051600ac00c8033050e05f4b2392cf131504ae09585a1000205840178a05008a0a2c00c8033050e4bec2e08809101621243ed927119ce461468641e78df64e32095c00102c200bc502804505160064019828725f605f457e84210df65b44585410582c200040178a05008a4bec145801927a200ce20693c880330004502828702c200bc022840d003200cc082812b20fe2134baf412b83ce04160b08001005e2814022817d006600642cf8287081a51e42b6812a8033000450282870032041401985f2820b0004502828702c200ac017804525f651e416e8cf107ee23942fe4033808a058400082dd005d00660be8abf02c20004502828728f200bc022817d05ba2c1a000c16100660e0c00c816100020a1c0828409068504160b08019020a1dd44058222820b041400c82d28707006454a43438cb651ba169cccf198651344eb4105803205f457c401982c200cc08282d300320e0a169c2d3008a0584000840906860a1c26d907f109a49c427c91e70cb633f227cc1610002102432d89e089b705846b191e714050d0e0be828702c2000459e91190812202442492710cb62c1a00cc16100320d0a169c2d302c216840be85bb0836136c8f38d630b6e170226dc16113e613e49da438382fa0e0c2b48a188707006450943438af614a2082c4db0209079e0be8abc820b058408281e7070616842df880b0eea4cf41a185430ce61a3c4be454382c216842df8809109229d4938850a868705842d085bf10161dd499e88091092150c1a185e114d2142a2a1ca8314ea0ec42f043838a1604141c1859f02c216fc404884902fa22fc583438382fa2cf20f3c17d02c2000414381e72736202440588490eea49c41c186730a86278a1c1c161050e079c9cd8809109249c4405838306861784678438382c20a1c0f3939b101221249388d1083cf0a1c0b0817d03ce0a1c0be8a3283cf167c2df8809109249c458341058ac2079c08283828ce701140b08409159a4e6a082c3fd0b4201140b08673020a16fc332880b0eea4cf49d580af12fa423c347d32d149519ce2d081610b7e202c3ba933d154d0e0e1c181e783ce1586169867302c24e6c2b0841b0b6e1a361878c168ce705849cd84f982c227a420d85b714050b4e27c817d05a616e61878ad48b671a1c59c457ba3ce2a321c1c17d070515860be85ba89f305f44c942d382fa2c520f3c161008a4194000417d80320b4c2cf81e7021a05842e0850b101221240be856102c249c4539417d85a605f42b081611496228c54642d38ac22a9a0bec045085e0b4c2b081610516156c0be85c112d62022169c56103ce) (ReplayFast.packedGroup 6 0x1c7c1d88abd16422cf42d484c70b362bac2dd8157024e2b5458c896f077a11e47f28faf0a8e20ec42487b10a8a4ea22a3c5470e1d166e4378abc8763106c2cd85ad0b3e0ec4ab6833515164ea44b7878104121e7c38143b18b36167c2d6841b1742131c1d88157024e2d4c5cc896f077a11e47f28faf0b8220ec42487b10a8a1c622e0c5ad209e151eac686d90cca14ec83981d92e5a04821d8c5ad0e0a164c5c3884d07620c8437d8767224e151c801459f8b5a167c54587bb0baa293c4f2459f8bb22dca2cdc41b1766358c2d5886f066a305c6598d4d077a25bc23c89bb1fc90d0e0c883430e3e1c94a0f85d1146e2cf46b18d6f28b6053c74581dd2d310d0e1a1859b16562c8459e85a50bc1166e20d859b0b5a08e4ab883351a8625bc52f459b9ade167c1de8c168687166c2e08342847316b45d28ba1029e13dc96b883b108a1ec43a9823924d117062d685c1174a2e842f0c4f726264b5a2e0d57110de327a1a1cbb3196629246b742c9976621c46884191938216d49b681891aca35dc6528725059106262da936d252a064494a83f303122cac58383431679064638f8725283e17020c4d295031244842cc85e10bc631f467e8d032516053c27b81911099178e1f9841b07620c8437d92712a7221344278c9f0ebe1eac94e45e19ac6344465990631add06262af857d0b8216b42f08c7d19fa33dc6818695029e06222f0c3b1064254e464f8d430fbe354a2e0cd631a2232cc3ef8d4c8b7f106c39b8d7f03ce2ce46b985ad0b7e2ebcab8956d1ad615e493285af1eae1644a7b879e8b7f4a544e087051a1a32bc34f9289294116ee58389b529fd16de2f581228b43294c3b9459f8b4e56aa2cec687256e11e44288ff50ea21bec4468cfc8b0b00046178c6b25ae316a27cc4f9155e34e224ec0010e723d543418f051ec111566f384552bba12722bdc00116c115b60008d468ad34acc9d445438cc608a2294c0330a15116e376867729090ce60008d0a82cb1c94938403380664c340be40338066059419c888f122e00ac22d89d716f624146718c3308061d5c66f445b8066059419c840b085649cc0a9815f242a223c14593091bd6421419883ee867300ac19c845b11c2275a19cc03302ca00ac2ba8cc316f6208c19c946e8a3b01acabf450d83ce3d7222dc02b19850a762da891e805700cc015871f2d0600ac14e872502ca00ac38f8033283e27a45f8845b215e136e1828c4a88b725bc68a84790d06551c79d429d94061a3469e41e783ce1c943908d3883cf35fc3948d3c82830a2c535402b82ca050448b838b24e604f414e802b09b6079c8738b8709ca2e920f3c141071600cc0b2829d122e00ac26d8683111e16c4213845b0426079c2868d6b061a27da286c22d0e0a1b8c7c6830523b5136e1ff8be70686300a22dc033238a0ebca7f8d0d13c20c4c5f3402b9766305c0158d10853b4c240a041e798da317496b92e5107505060b280330282079c14e850d08b614747e785b5086608542f484da8a3b164c426904306124b5c5b290af1749116e4f0845b134514365d98d1108b716d4219867c853b0fcc28689d10b09079e0a0803319e2079c5c98fcf1896347452e8d3c83cf33c493888530f0e116c4f44141806605940f392950a3a14a40a089a3053a4b5c5d290af16ca4b8c5d0429d883620ec424871b0d0a0a74799414182ca00cc0a083392e8d05060b285290b62150c0b18579215e4c5c4df80af13e64b8c2d48671098e20ec42187b10faa13d40a084e08a87059429489f729b213dc2d2883b0f62131c4f94529a52a00cc5d98a03127e0ce621783390bc51476019816503ce34f44f48529215e1472294d2951726109c69e8d2725ae20ec424871b0d0a0a7428ecc4b2846347214ec4110ef6032414e41e782ca079c29487370a8653ac28e83ff0a1a27442b0c1091a19150e294873703ce059467889e924e2213442990430f0e4b5c69393b308b62e4a294cd3d14060c546bf451d8cde268a286cd3113c113e618a830918d9136e61e942319f9116e07193e683cf0594019929509f2136c39b868303ce116c5d78ba518324b5a22dc50d08b635aa286c45b021227da0f3c03302ca13e426d83ff252a34e44f48b931a4e079c625866b0ead13e621792950b62058c2bc9025262e1cdc1f385cd0b2214e48ad86150dda4214a8b44db9afe136c18a8a0289b7059469c89e9252a134e0848b9286ef109c1bb41658002336c000816520f50d0e37185a5068513460008c0e82cb4c24000802f00a63c140b28f551aba42bca118c68888f0c241c1c00118d105960008045005e0ffc20d816528ba41ac387437781c628720cdc001175900ce019819b261a31dc0cd930d00660ddc48b840b13ae2dec1808cdf0e661d146df8cb686ef066c01984d107061c94223837689a3066c019930d19c5111e986913b199d0ece3978cde8707066c986803319850dde0cd930d0066275a1a1d4910e1d066e01980eb02fb000434b89fc81d7000466d403381d605f40199295125103ae1a1837701d600cc0be819b02c60bf48a2434386ee0e0c1a14377806605f494a891701d60ddc0cd816319d21ed46214377806605f448b834301d616c42da819b06ee1c7cb4981d1070b412410a83e327d90dde96b97631075066e2d885b5100e4ccc0fd40eb80660d0c0be85b1122e)) (q (ReplayFast.packedGroup 6 0x167493385a115ce4ad41858c1a8b43499c16985a114a9146623085188b3b239c26385a309ee108493c889c8843499c64642d391ce499c169929518f90b4e21092670d0e167447493bb01be287495187210ea20b4c653459d898e1a1c2ce85a3113a213482187f71a76499c65348e98d0e16749338c87098e168c69d459da4ce23a44778c9f199a4a5493386a527661c7c382869f090a329463e84210b3923be4749267192523a693385b50dde327a2d0c5a12975239e9338c9691cb31440a38258910719fc39d88831eb9238e1e096be91c31c842b945d78bae4b323b0c1170ec12346213949f0411233e3908c70919b4fec905882e918b0e0c11680ea9133066c433c19709e5218e7448da32a4a54d241cc8391992070c0e08d8a9073365c76f81bf1cfd206e5d78bb30cd22e823c7cbb1173d113e0c2818717090dd6399927686330ed419086e32115059e43388391ee2059a143c039006e18820d1c4630e91065e46782870a1600cc21689170816065c7c2844f042a162c849803f03460c642ad90e90f1e5434462815922960b544468683129e23343a24319850e10b448b80530632557c38f885b22760ab218cc917050e014c161c38305e60ab20d1c1971f0a10b410a858b2126113c01f828708164fb40d1878f051623120d1c9171131065e143850b006610b420581a30586530c2c59093232a00fc43180a3032e0fba161c2870a1600cc0d18259122e0c6481788cc850f0b0c1ba881b1f0a113c07b8f6f050d206e1ba80c501961f2c14394c30b165c22143c0f70632096448b858108c60a1a1bac42d081607dc0fe858b29860854079800b02be2422161c42d08160dd40fb81fd0b16412ca61821516b20b0a1bac55d06ea10b4065881b019e031443188c5065a0a542f685e50e024352143c917050e1c1480148cf922e151a466c58108c622348dd48c5885a102c4628215026a0fba462c42d0816162c3c8919491331a7c44c8f469137226c16e84d111870c0c1c148c1808a05f444d48b58c161844363439f881a0fbc7ff839f019a22d245fd5d322c11a3e3478247101122d61f2947e8dcb074c3724475896e00f423a48b39e9e152c79c48b1835e07b4ab348a3830a48b2000c001164d226e000910a91330004ab442218002088244ac00122dd09660008258911b00047aa4885800259c2441c00118a9220600093dc90f70004a2948778002507243ac001183921c60008b6e90db000452b4867800232b242dc0011ab920e60008c7a90270004582480d800232d2405c00119f520260008cec8ff300046a847f580022a423f7c0011a451fb60008c9c8fd3000459747df800235c23eec00115711f5e0008b788fa300045c747c7800229f23dfc0011a6d1ed60008d1a8f5b000461747a58002332a3cfc00114c11e660008cd28f13000465f475f800233723abc00114dd1d560008a9c8e9b000450a474980022a7a3a3c001188d1d160008a388e6300045ee472f80022f3a396c001177d1cae0008b4e8e4f00045f1472380022fb2381c00118211bf60008b108def000458f46d580022bd2365c00117fd1a660008ad08d2f00045fb469380023032347c001191119f60008d78833f4c5c0b181570af203140cf8ceb03c519ce1ec88cf0cdf0a7c744466380de018425f43b399860ecc67145fd95aa305c6098bfb211a26ba2fbc4c32cf612fa0dec1bd1e4d17ce39b92730e6917a659e872f1671178e20d872511dd178633b832e8bb311e47f445198d4a19b433f8fd48a2f146495085168b830bec17b89e68177170456080bb1595170605b80b9177116feb678e0c8b770f8c8f9459f80021a5a2cdc4f70ac611e42ac4547800241ea279c001166d1386263923d25450ec62d893c28593049c022423981be4f320c8c5a9098e4a2c426885110a61d9c3a887870321049e000812703122cdc78280011afa42046ae4189824e06245998d770e4a411a0c4c12704720b24933818885934a544118ce3196e29746674239824e0ec44f784f307ea0b245d98725047215e42d7936d0b222e8421dc5ad01824b8c33884c7108621143ea875309c249f40f942c985921c7ca0f85d112de15e43928d6f1a9a053c23c8e8d0876077478c42c98a8e0b2452c8d628a8f4204ba945458e4a55c2279cb7b1046338c20c85ad113240fc424820b2a264ea4980855309ce1ec21d8c127157a2be459e87250b760bc4575842f07ea0a5c59088830ce2131c2d4883b12c240fc42487b10d0a4ea48cb85532e1a5c3a1a1c06b23a10cd675d87031e95049e09386a50e6e1ca47a641278002049c39c8f0501d62cdc6be8c69066a2eb44e08cab05ee303a19ac41b000216b46b883351a8e21bc23c8cab12de3cfa093c12710462be466c8ce30b5a333c1a18b7b252a16d49338cb726da31dc8318cd4868716b466c841b0686335427b84c710de377c3b38c770f122134105930129ae037c342853305c10d0e2d685790b5e4db42c88a8b109a0d0a0c8d2b10d2a03bc27941278836049c6318add18e216b4392819116ca55c4ab68c5d0af216bc9b6859115160d0e3c0879f1e81064639292950b6a499c61e936d0bc5049e20d85bf0322049c5d48b331aae35dc2d587252ae255b419a8d65260215e42d7936d0b222a2c4378781194a082c4b79622824f06441f983430af216bc9b685d10b22) (q (ReplayFast.packedGroup 6 0x1f4e51187a5aae64b5c6a94697a4ce2be455e8b3915c22c82116d683205e2be481792a90b0a5a0c56e8eff045a2b522c2c23d229600ec0914463850a4582175c2eb2d0613ca175c2eb09e621ac1c1830709a10bae33e902f05d605fc2bd84f310d64da4891888d0d060e0c07584d1045a3c1a175c457079640bc43382eb01be13cc12c85850af6448c446868308c61604779458587960964435902f26d20e5c17386bb024201841f09123111a1a0c231858110fa3ab439881490d950bae22b8441205e16142bd84f310d64da4891888d05d515ee22b83cb205e4bdc07c879885d715ec1c182eb0f4a08b434b457b9c8e3b4c07c874b0d050bae33892e7107640fcb1f857b1da2391c76980f90e960baa2c2c4f310d61c7c81788992c7e1e043c3904310a64c043428511224622342c2963725c616943fc445781361f4c22b866d805e1ccc6bf44578fa619b488b83e724ea037c21783e5074e05fc22b809b0e3e47143f6873318da2ebcb1f87812086202e9718d608fdb026c336911707ce115c21783e5074e05fc93a871f238a037c0cd83832c7e1e043f4d04325c6216a3e9c66d222e0f9c93a80df085e0f941d3817f08ae026c38f91c50f361ed65b2830716a51e6e37892d28f1f40bc075466d8cda026a3afc90f0ebd1a4e66f822d18d919b6817842f222e0f941d282df081245b41f8871f0d0a1e6c34987330f6a19b48ec87e88cdb1a1438f911707ca102421786930e66499c1d3817f0cda37dc3c7466dacee31c43368d628f6b1ed43e2c7d30f8a594c5fe47c58cd61f123e9cd61178219c460a47b5a4ce1ed46b08c1518fe2d423dad267085e48e43da8add178a244c59f47b5a4ce10bc91c87b516aa2aa44e68b488f6b4c0442687d320861ed49b292f915951ed65fe897f15ad1a4e217911708121c7c91c87b50fda1c0c39686990d2e273434947e98fd209c413f8f868fdb445c20487b507060c1c33e47b5a22e1024817842f07ca0e9416f916d0e3e48e435d87b48fd33f1413a8f748f6b23dc3da47bf885e4ae23dac7030e5a1a6484086968f371ae433f4799885e1e6a351cc5d045a335232bc657269a1a8a3abc62f263d04a64ff872913d1039e09480e715dd1d560a2814916551d1e66f814511d11cee3928d4c8e5f070478c46fd8d0605dc4b994af1d3d1bde7d68faf0926374231bd41313d111363c487bf0fde3dc4404416790da059c3f643f5828e1e62110c3f50e4a23ec21e401d8dee1a94110872f0706007437b86a5086603ec017850f138216841458685210642147b28d810c6e113416e86fd0eaa48ec18887308dfb0c4434c444d87f21a9422686fd0e9a253440946fd851616b437e875724762274406884d27ae5b7237ec41b2e7e02bc87d8258803b1cbc37b86a5089a00bc3a385a10dfa0074404952f109a410c9bb87b4803b1bdc39787470e46143c219828b1eca18dc01785a10dfa16b44e087c70d4a113439d9083216a0b743c483c1028a1ed433489311f8e3abc057801c8e5f0a5c37b86a5089a220a37bc02f0dee271c18382f50e5d1bde37b842d0d4a272237bc9c7032e1c8440587e91026297437b480b8e42271c82f883b10922734a97880a939b16b40608930939303ec3459352938f1a94b858382936f05140f949b5808a4ad458a48ad811e048a344c689260637dc81d88ad109925b6326896d0ca126ce5c9886f191926861e18d3889433b746e881b91f69125e6f495f30942125c7f347558eaa1f1c1888744933b0fe456b49998d2a2f424cbc4af22a526567a88db103723b124c5cec51ea206ec79149858b1a47fa4bdc3d912f526065a3886f179125064a08bf092f7452446c48c7a952231a4bac40d145525c61b6832707ad25ae6c28fb292cb15242a58ef48ce705dc33949559d8625546d749598a5a58a24aac1b11d250eee1e183bb19e1254eb3d90c492871e9c0c18b9c92830f0c1dc8be6927f5a2c04b493b9b1a24ec0d881bf1d7d24ee6d581b51b2924ce8c4806f266924c6334928126ed24b621180ef041a1a54a314929a356590426149219812247e4328be692371fc4824491781de4a5c95849138b5a2582483c1272a8d163e2c79170873b0e7497748ff919234721d5c3ab024123d62d687b913421eea477d30d04b1221e33e89ff16724ad44438c6c91d3337c0a48b288fcb106c3f248e78e3e55c46bf4893a6a603ec216868b8e6a50fc4a184488bb3010c88342d385a615b42108d1485a715b417f82d28b43224c2c592508b3b30d482f4587999a16d42d88f6f02be1fc43b544f1ad1a5c12210d3bb01be0b4c21087f7085a13c4ab0871f0d1210942c392d1143a21346b18d5320864b5c6679075205e09646998cfc8b0f28746ab4421a776037c16984212ac213c627882f518ad13c62128a1d05ea233a210c42d01da065c16984211aee2ccc20293b71aad108638f92670d4a1a7c9dd80df05a61a2c2ec8425143a3502169d26708421e4c16987f7194a239c64942d3a4ce0b4c12c8ca509c310849dd80df032e499c2d084f709e21c845768c990d0e169c27044f18b4213dc2b284590842499c6598c7d0ae64ee2210d2670b3a327c21082d304b21fdc933889d10a21d44427874f0d0e3294649856b08f213c427580df0b0e534c82448e78d4a1a1c34f90d10bb11fde2da86ee8b43499c64f459d8842) (ReplayFast.packedGroup 6 0x4f42159239075e21ac447902f045a0aa46bf422d90d60cec0e29267020a1bd411687b5123a0d1a0e2c33b24ce041437a902f038a10ec57c8b7b10d62474a43443b838a10ac817871f21422be20e2c33b24ce40bc21d8b7a80370f2c0828399067640bc21595370e6607142c2801b0ba218cc90487010972177c8cc443b820a1bd4345902f067610ac21d83990c364ea442690432526037c17183e706ea337c82f8ce28d17041421d839908561bd438f844907ce0b94171868501be109c81b871c8c3740bc30d871f255230ca30dd02f0c360a2c619461b820a10ec1cc842b05c6037c37a929288770cec93381050dea40bc8e2809b102e1c7c66f843b1866337c37a93a91022338a2f7c57d115a023c3b0812088772df45ab905f071b20ec4249078867714dc21d838d005e40bc2f7959b0f1e4aa427985ad070613440cd88c50e92109c19d45ef90b610ec017871f0a6e186c2f784f329ca066a29bc43b0a6e041421586a32aaa1a2a30dc83b10921c7c08286f50856186c1f3868b2752066a345d35307423d9230dc83b109210ec29b802f020a1bd4817842b0886196c351879727521f7221dc02f020a1bd421590a110d607b421d88988bdf4b8c1c1457b8e2216a442d453788564bacabb84f3112600bc2d6840508ae40bc39a959b0e9219f434b87d70f5a1d7c66b44578e4219f21c6c38d0bde066c1d7809b238a00bc08286f508770e0c38f93a90fd221321c6d02f040f03ac3a483c109a10416082838d005d04160828207087635fc4478b3c887740bc22b83af0796499c0828207176635fc6718aa70e66051421385d10abe47841d5c1851aed081e082926708ae10ac5d982072552102438f9039051646da103c207182d08b660b886b040f0c1c63841c588561dc2082d02f08ae0f2c116810504b216b4202926708761a140e280af040e2dec0a281f30efa211c1d580f90d161a1c3888baf0cca1ccc36143aba4ce40bc21582e905ce44a41f3824d16ca0dd4345905f175d081e0e280af085610ec3429197205e115c1e5822d020a09642d6840503da07c43b9877d207e211c10382e905ce44a48b683e705265ccc12683750d1650dc38786650db21e8c8f1865104524df430d420781be543a0e2c43b0d0a40bc22b83cb045a041412c83af040e157c2bb853701f20eac34581c529ca242c6194537a4ce0464173912922da454c03183de8757115c9338105040e0f2c2bb843b085603e43438baf024654dc92d83aa840f10ac21d8685232e40bc22b83cb045a041412c85af0b5a10140f692670af617444c28123023e204c34587330882037c3cc928f20e20cb41f782d5075a05fc29b86d90e1e20ec81f82070f6a2eba21dd02f045a041421d87a50ea62034409c5af08ae0f2c2bd8985127e048a406c753205e115c1168105079610ec3d2857b0246496c88083aa8ea710ec332902f08ae0f2c116810504b216b42029267015e15ec345871112c221145bd8753136d1e9633285770ba21c7ca7787998aee174439986ef0b2216bc091968b29be19fa21dd02f08ae0f2c116810504b216bc20281ed24ce1e6437785770b2217442bd871f0e6611043d190710f4a31b421d8d608f4715dc2e884410dde16442d7902f0f464cd4090952b008602849e080da8f475a2c08b81510f46036a3d2c5ad080a1ed421389610fda593476d4799885615ec3cc908f08120a2c3d24799a05e115c1e5822d020a09642bd868b12de16bc93385850f320eac39989850ca224fc090849701be40ec5cc457b81f249642bd43ab92de40bc22b83cb045a0964933855f07be000c07c83ab0af51e664b79267205e10ac22485d107ce157c3df83de8ee30dd439986c307ce1744362860705ca15dcb99864e8d171c7c95492670ba216142af857712de0f7e1d783df17be2dec66c8cc5030a01f446843df875e05140e2971d16a62ea45cc807d08f23a648d38db6838b05142d68717038a1ddc6048d450ee2238a1c6c22d03da115c1e5842f0e920e3407d8f850d461a2a1c6d02f01d608b438b8773207e066c21395132a1e05fc06f879908ae0ebc11685ad205e03ac268838d0706231419dd53307be0cec42d479784b216b44228753250e03aa351c0fb0d462d9c148970e80373e949218011803609740084697aa4e0e0a082c22d08ae1e5c34b8105205e223434181ed079605dc0a38e948d4710bc07d8f85072e3d9234bc797205e115c341822d03da0f2c0bb86970d46051474a46a38d063a540a38cd48d2f1a5c9548797045a07b422b83cb205e05dc20283af0ff217442c2855f0d4633540a3876f04e63a12351c6e3028a1a8c74247f998061b8c5ef479788ae0f2c12c4697845a1a5c38f902f0f2d1e961f7832d0bd51e8e14888588f2f03acab881048d2f115c11682eb8e661c7c0f683cb205e05dc175869719aa2a4c0a28e8e8d2f499c0f681770be628a4532938325ad17ce0a38e8e85d7337c4738d6a845b0bac11687330e3e499c22b83af205e1a5c43592150be602bc09e87d305521e943da4347aae62fec1838c5685531f4c66f8d61182631b433892e30d26210442187a30f2e0d1c1ef82a88fa70ffca0547a5a05e0bac116871f0e661a5c43585f30fda1f4c06f972f29021e923e9d02f05d608b438f87330d2e21ac09087d3224601842bd47d38fa61fb64828f9d199d)))) (q (q (ReplayFast.packedGroup 6 0x167c0754171888e0112055c0ab07dd05468b1845c826302a4291411987da53c2082c4c709b903d608c80f5024604c404b811900c60aa409180f5026248540bb8259016a1ccc33f801b007a19441ea810527d253840b84131803610aca5b83e72d1d0466031842b055203d405a87330cfe048c38f801b115a047c2c283d501be110c1f392252d86054207ac123242a02d403182a90e6610ac97d9507080e046408f80f90cfe03d4116925b012e469c01e82d913e204c216cc9f115b908b633f84b9096a05c207ac11f01f203d416c822d01163ffa116d08306f65b0c8d3867f07be2b74098ce8f1192239208cd2fb080e541c05a842b05521ccc091871f24ce006c08f80df01ea03e408c928f01160ca406f89850cfe3ffc16a82d90656069c09d835b073204c488d822d054a21f45e0422d8e0a27c4116432b8cfe12ac84c8171a01a04c20a8c399026323246b04119a4b60e4205ac28b003610ac08c92fb016a04c4a3540b58552046497d842b00360a2c3999225238a10240319267024203e41f780b502a205c40f18135035905c63c8921915e60ae20a8c0f5051617142e385970cba276c26741198856006c14582a90e6648948e283d5284a0fecb438deb235a4f5a031c01b0856018c14591c5023215e41ea942507f65cb4a5241198552018c14587330856052c0a882a90232123403191c505161024399801b08560f5432894252d0e17aca5b93af11a90546154873302321234031865125f6125c0a881318112045ca6f4013a2ea004a08cc42b05521ccc031828b0232102497d801b244a15e42d783ef12be13fc36880f501f2369208cc063238a4ad414584090856006c08c85af0aee26141f781710a7204c4705417188d611b43e08f130a75052ea3386348233499c30d4063a4ce006c2b481a700c615dc08c814b06c504662b4842b02320f9c221801b1f6d052e03185770296454c1548733085604641f3844300c6171400d8569052205c4b874293a70233020b8c5770ca20b6416a870505220a4c31f84672e5a0f5419581710451119e2d7850124a9052e03185770036499c2b481a702320a4c1f682a90242048c16c896f0296263c297804325765cb20a5c1a70e6619ec50587051e963af42338f470d4e3d12031c56902320f9c14882a90e66499c00d80630242048c07c874b029625bc30d8651092d186e0d3836394162e0475e414ba66a11b406d4063930a16bc00d92670ad20aa4215811907ce110c14887332d16069c1ea83630dae5cb400f928f0c6a018c3288f3d029515a6215811907ce110c14883ed0b5e15e44c285690c2b020c372456987ce409414891bf024508b675d8c62823304642d782a90e6610ac00d822d25f615e44c2853b0a720a1430a86ed210a4fe2116c1190856499c00d81a7045a1b5c95d83e52d1d119e22790fe88774a24686422d85521ccc00d842b244a08b4b65823e845b006c15487330e3e08b408f80df07230e441efc67f13e10cee46489f118ad08b600d9267034e096421582a90e6619fc08c810d086a0ceca719467022e5cb449d80430aee1944116438d9eb61a9c808422d931e08b450543478d26304a08cc42b068e0e3407c94b702310e361a3842b05521ccc33f871f00360e3406f922527fe27c41c8c39118d90e664f8839198ae20cc61e422d970208b4761438d803610aca7143478856006c01f833b2246036c07a94e2867710ac07c962f05c649ec2059239204a4bda154c09b031a0aa40ee85d0858b1fe460b42a9813610ac0c685d10afa15e40ef81232456048406f896f2d1a4aa42c290a124ce006c4b182a927e23b3c318898f17ea3d2c51287151e8d0aa64b7842b2d1a11241f382e50d0a0aa46c8805d18060b145a1814f15510b165f392f318110aa63418bf512f2253a116ceb91d6a0c74760418d8856006c278418b92861e9c67c41058cfe0a7c3e28ea6805b1c845d9401b885640bc082833b038a006c38f959b21424aa404d844907320e6c1c883e705ca0b8c3df8633031a16448da834705d6519c40c823f0ba200b40bb852f0aee469c327898f029500b6352823f01ea037c38f82c502765cb4010822d04b2160c947848d021a1d548a68e7d1d2a3a1c7428e8d08ce099c0168603031508b62bb864f1b8a1b1a0c6c71f05ca0b8c32e818d04b2173c2d787551d1d06360bb852324c5006e19d9267020a1bd400d8bb31aee4ea4429878711562a9cacd865b0e6608b46bf401b820a0e3437a801b05520632175c5df239d0aa600d86a508560414116844307321bd415480df252508b6352810508560f9c2048691049e1c042ef91cd0c9a2064806401b838a0e34817810506760d1c11692670dea006c21d83cb05d605dc954856880370cec93381050dea0f7c41d88490c36205c00d93a916a5186e9d48bae87bf0cec1c685ad038a499c9b2866507be35cc5d784272c9a2a8c832880b18d90f7e19d838d24ce0414817842b2a6e205c1ba873300361b1c2c283cb07ce174451e87bf0abe22148c783de871b08b40e2833b24ce041437a8b3d157a4ea4426904325ae2cac1c68b39102e006c56a438d867608b40e28b3d020a1bd49338abd07fe4ea4426904325f22c820c6c38d0676499c0c68bb28ad316148a7443b902e35fc5d785691ad50d1e14291a285530b8c84482e6845b0cec90a80af24e6) (ReplayFast.packedGroup 6 0x3312169c7b912923312159c0b706fa345205bc56d05660b4c6a480b71632065c4478b9919265a8c3c28751224a350205bc56d05a6352405b8c4f147e2e642138d4d080a0acca278d40816f35342d682b3016e3504338927f0fb21df49c242d39a9a1c8415982d31732065c58c908d1a810b4e81e82b38ada27b415982d31732117438f8d4d08ce324c21580b500c6006c6278d4319ee100c33585a529da5352233c56d08ba353438f89ed05660b4c5cc892b260602744268b1920864ad462792e31a8111764f682b305a62e642b682a9192623e46a042b388ba10a4159445d8ada352439982a919261094850955f2d1a2c646278d4d198a2e346a044178e4a17521fec725075e4b8c1788945107633dcaa28c9287eb1634b2b43df93125c0c57843dd98524dca1dec93b04b10ece0c2818317c10eae1d583c307821e221d5c723077e1cc2000c0010e9a1e7c0a787f4800300041fa86d486fb0c3c5fa43238a963cea17fc7950a690a3620d8220830314cc8bc828d098606041cb82b38e0a0f747a5428da2f20e5c03681d32d0a4fec15981a72a4a53842879267003a4c7c33e4181a2f20e5c2468613092d04fe26392cb25cd04b60c08323027e13ec096424782a20e0a0e2c86f0559004e204954f2302181c0094195824604840639366831316b44984151ac92151a077d2af0b7502762d685670e421a22015c0e5280a00cc4468197013a06bc0bb802b032e04340a4818881cb00cc4468151013a00ac37180e5167a0ff475294b881cb06bc3998201021a49cc90a9683020e039401f912d0756391204ec09d01de2a4a04ec0330dc602745534151821a00ccaa3841902a200ac3718aa70a522cf4a58953a82a3551c20c8033032a35bc3928150832b00cc371868d2a8d00ae6b7802b0ff5062651f80d9046e37f2015cd531ade00cc446802b04b2062437981952a8e1c9446d898706125014681891918b906566b785a9111a1ccc0cb9683280a3e8c64f418984b216a40868033111a07b491d80b9028a4a1c0bb95470ee640fc4559405147e03646fe402b821a35bc01980ef0056551c595872508364eb41de82c481df00cc6b7888d031250143fd810d005603bc59541898e66507c6a18a3f2776359462e80df19ca354a077c0ef0f021dd47888d5281df4f1443c8d02813b223439980330dc60274a5785d10552026cacd8cb3058a0ebc0eb81df1a2235dc123879302420c84a0280df0a11027601986e3021a03bc04e8b3c81df00ac6bb409d911a1ccca0f80330dc63534a9d87790faa0a3405c89688067027441195470066299466a80ef15f2051c671809d0e1a1c7c0e285a5111a0624a028a3f199e30cc26380c103e61dcc98887fa831317442af8cd50b4a06543fd40ef813a1c7c66a8ce3032e5a0ca028c770ff613dc0c28a7b199d02760e28ce3111a0624399809d280a00cc53282ff24e64854b4192e11abe00fc63b810b225a1fec0778e5285ff2be444681c503121ccc66a837d14c902760c481c519c633542d2888d013a28fc0cb8a65199e30cc3e9948715f221140a380c125d1062620b888d2a8e062420d809d24ce31dc1ef8af9256a52520c4d40503122be420b888d256a521c41d8ccf19c633542d290610ff507166718cdf0e420bfc4eb81c50212501217fc1c5280a337c671888d05fe4ad43e987210fd90bfe17f8cd515f200cc53281770be50bfe446954705fe299422e94af024e16c49288c33199e337c66a91410afa33143a1851885ff551c66f888d035e0bfc1858c33256a0c544eb42ff94ca0ecc57c41c599c61fec04e81c519c6337c390809d14ca2234233954708ba52bc17f84e088cf299466a819715f20df60bb9594838b338c66f872114ca33542b284f708b232dc446873708520714a0281970f26108457c817f13ae1014990966918660ebc83b41c599c6337c5328cd50aca061427b872125a61e6c426884f27421d3c1be4033813a338c01981c515f100ce019888d19c633542d292150b6249440578ccf18661fec263867109ee487a019cce308ce00cc3fd4467813a2be467181c58ff62234a028cd519c6119c2358c77038a02d41548cb718661c7c399859d19bd11ae6718cd50b4a22346df8cb72c9230cc2b388790731119e4eb96a301c621943c08e5b196e1dd408393a520ca30ca04ec88d19aa338c04e926713ae1fec29484f715f2333c20285a50172131c6ef921f243a1df426b409d98ee333c04e888d0f2605fc67187fb2776037c66a84f719c6169444684c70f661f8c3a8874f127a166c1cc8cc507f71ccca0f409d911a338c66a85a507f62be42d8852924a2548c61987fb199e3314338809c87f707b4aa382fd024e52ba1efccd52a8e2994a5f954907f60f7a0c4c189082f111c4eb4189aa8e106466a888d03122994a5d94bf0ee60ebcaa483fb2a8a0f7a0c4c1ed03110fee6718cd50b4a551c1fc888d07f6499ca02872521761dcc3dc87cf0ff251d40f894b9269209fc13e85130a2a02bc53284a5115a33121fdd54718ee105c66a888d07f611ac233940488d74a545329149297d119e4378c7688bb0c5466f4447aa8e0c3c16243fb9046551a1efcc772a8e0bc461943b399aa551ca5d877d108e338c66f83b326ee333a1ccccdf1afe1b8c6b54391a56a2af21b1c1b511950cae145941b1f110b66071819a845b)) (q (ReplayFast.packedGroup 6 0x105c5d2432383be1a5c4c2808f011a1b4410081d303b212ac285833505d61c142e983c9122a2a841914703811e08044cd86d18d2e074c0ef81d90b6a4a5436882150866142c3828a8f1e96476c17ec2fd2c19105e798924e864750147a983231d8d080610084170d471a5c0ef81d9130a1bc2100c6a30402105c32846a3882e077c8a985538aa63ce47a7848f1e5d139e795849b1e810806273841704021a5c0ef86a30e0641bc08b85d122361af447f47038d46105c8a9869703be174435d82e08d47105c8a981d303be1c0c35183350aa600f417584728e0734bc273c4170402185434b81d303be0764273906f0112261436a81272e5a0f2449082f7151d154e2a9849509363ca22a9cf3709223cb2273c1df082e454c34b85d109ce18541d7871f0aa61bd438283c90b8246444c945538d2e18540e981df066a142c0418127130a0f24aef89212dae0c0c63144e7821a142c20b820122a641bc07184571cb1105e30a869703a6077c1d7808f0a16507c38f870309ce154c8b184168aa70ebc59e89bb1e81139e50183f9082e232c3f294410f721eec4c98553207e16b43b384e727991c0ea0f871f0a1627a40718201252640ec37a960d0d0a0cd45f889b30a660c14217908718951be67a7854d1d811bde7168e350a963812379c54d1c051bc601e86e908e11bb67f58fd9091e4002374c5af25811b967c08f7d091e3dda36ad5df1ec60f4230ac6970a5217860ec85b103f60f9440381df018a261430a44758daa17844d58475138917862f0830117911b565f785e113fd1b462da821507d2412404487f1130a04ea077c3eb07c603ba354c30f00891a8e4598ec08d2f1904029854707961a4e022830f09a1190e17591988c8313442a383c9079601142e08a2f1185123623190f680ff123403f4635891a190a234c48d08d111fe246847e816f190405b449f893e02da24dc49b016d01ee03d80b68ad715ac05b45638ac602da24cc499016d125624a80b68927124c05b4491892202da247c48f016d13ee31a84fa898b1314acf4479a17a11e2073c0e712ed15c62598570847716a411d4691835e45222ebc3c90bad161e0a985868b8310d4093447585f21702210c10d0a5110763058474803b108400e4205883a0812346c5ad15151a2e42a845c877f1c946b143b9877e0ee45eb46898b62201c01c90508cf7454cb22845486c716b4a15836320d1198630592c4889b11343e3465d912a21d417b872c8c7f4a9429781748c7b1bc4980463592ca3bc42aa9014866b0cd443f457184b215e486e44fb9dca3fbc2a68ff0883f19842cb42998532219428542998b6249cc92884fb0e3e0aa420f8183027a18d431e8dbf192e3084263829902de327c2b884f710390a6620f8c7706421be41da82990f5118f6652966b256118d637d8c63194a0bbc60444fb86e21c140cb81af034e060c27d82a91df21bec4968ca489f716c492887330c6a1ccc2d8925109f518d66bf8c6d1ac229746b944fb86e21c1427d86fb18c60c1c60444fb8cfe3d6c27d83070f8901e603c80b68a4b4314b0994510a4a1ba4239968b20990f7e0f6889887bb0f741ef461b8526365a2f0c30f0bc1184e05b914907b2026437b45f397a626bc1808c128bc30c4c17c8c8a8bab1c1421d8f4a836b0184a39880f034906ae0f581ab04b106ce0da81b31b3116ee03389668b43078c1de459d9e7a02da2cdd721077516363548f428b0b17acb5c40a98152047a2b6cae910de2aea2b4c1471a4d159e34396bc836b20e447981b50372363a29fc96d08a9070e0e18ee68a7312f4137c26f016d14de31e863108b914d637b80b68a5f0054007810a898b033486392a488ab115426280b68987130c69745198e522e4a28ac74701ce0c4414f450f9ad6051c59c45099722061469645019342304a0d9c1b3037606dc6c944ff8972194227dd67718e111e629991b105c5115e23c80b6863f115c017422b89a20c141c14173885205ccaaf871f033600bc26894e505f20ab20b9c173055a0be4268420780ee13420b9c409085208b40a2859f03da06bc086828b2d5e081c27082bb02e60fbc1158077063e54cc2d6870289c30a2c33b85e101fa500a0b9c28b0812423c15d8dcb28d255ec020885902e6363a073c1af01cd11ae235848481f3023cb64857d115a03e426b933527c2010c5a086c089bb22d423b418d8e66063226bc6bb23a20892261c5651a4d12968ed89fa892f51141eb446ba3a252f4245446786721d241da80ea88c3280c39289e8877711841dd8a7f150111864a08a3c80fb01f405b42258986125c05b421780de474207dd267003a19f407d935308c2065c5b38537042e08949ef970e88c3499c017804509a211844e088c288c30114268801d0cfa11848f588c288c31d24268804501d648ec18184f30b420e0a22ec4bf131e02da1fec8d5016d0df623080b685e314fc901936e85a702e4aac42b39386357a110d4dd285d02de6a682b3189e0bc45cc80b71a2a350420d83fd04410ace05b8d1505e22e6439d886f1926353405b8d150e760acc4f682f1173215b495a8b1906fa0a2c83f83e3081a55e4169437d909a1e043dd93012752543ca8983170d0a037c1bc90a7085e33da178c2b313da02dc68a873b083615b49338c931a9a0fe41788c4f256a2c6434a928b28822134ab683af2dba) (q (ReplayFast.packedGroup 6 0x12342eb830f00262a0437385d7020a043403b850b0e760e9c16e896f021a004c2e641058e760e9c33786e70aee175c2d7828b0b6a0c4c1878431002611e427085530b5a172438f8d610172529c26387730ef21df43d887d5108e13d4082904f0b2e117c36c965889c315dc2ba828b0b6a10c408691af09c20b74348874d0ea611b4b1384bd28d21afa3a9c10d2a8604342df911f02251d3635e86b9044a589c953908689c30a2c21883d927ae10349f584e08dcf540c2eb466f8bae0c3c69e45d7982e004c2eb8a3c8be705dc33745d797e2004c08685d702fa5c7a2ebc309074e1cec5e1857515aa48ec16e8bde8b9b02641ec869108ae373a2a9c4f90aea2b241898b1286eb0dd4738451b8a36154c2a685551cd5154e7268e48867f0cfc754451b9cde39d42a58e50897f0eec6d14357916a0d5a246cd27061e300a1d3d37f061e0be464643759cd2152c72543619552178c5aa430d81c62e4a142c2750f89073e0e78e3d1c62123c71341cf839e38942488e2e839f125424d8e228297041c34f83c5125e397c3438cae81cb1c14072810d0296142a08ac10d2d4a17ca072c70301ca205c1b040e58e0610ac072953706c103960e98703085641d404a81cf03c6039444f8115050a436c3819075050a556c7a5810d0a160d8439683fb091904562d78aa106c2164439985cc81cb073c0e9842b20ea1a0c0728095002604346d99689022a511c88e8e16839f073c3818095021a0c341b0c10d0a161c141d38f4a861b10ac1ba83e70a161c1423c833481cb41d400982c5280a0c4c072839881fb1ce47828f26812b02542be8702812b1c0c04a80fd102e0c3441484bf1e960d841d3c72d062610ea1b0c10d0a52196c21483e508120e941d3916703aa0d8225fc09501fa205c382865b08121d7a1b0c10d2bc64f94a63845c81fb02542bc81df079a0f2c186801312c63d2c396831300f61a0c6d980fd07310c36086850a85fb557c20483eb2a990bce7ed8fed092637c211ecf43093e3caa04ac2f305fa0bcc0868421047a025400995e327ca539c89e840d0e76175c08342fd87921cea179c703084215e411e80950abe111c179807b1b650bce5ef8447021a142c601851b15a908f611e870284ab472c22e423d821a142c2bc8095002608f4373873b0d060f24ae9916105fa05fc0e8825506c2454422b877f17f50956193810d24462444acf810e847b15e43418579012a08f4ae9916104aa0f24206832705fe4584241845c84ab574c12a888926fd08f616e873a812b04340ed81d503be1c0c2bc8421047a0bccae982fd11be0254a1793d321e50bf608689b10e76468c42542f3821a0dac44895e70f3a0bcc1f1840d245d0bce966873a847b1c0c2bc8683088e3d22110c9670575034e148828b01a50546369870081fb0394a024013847a054407e8013021a1d4c9dd83fb04410b0e1618495091e3f82161d01509223f7a11ec23d05fa03f494a85b50026511421682f2847b054407e9295002608f439982f2847b03f40a892950842004c08693b3283e142c17994c1147e4eec492868301b25374161823d0ac600ac4a78c0285fb03f40a888170e990bce3828a8f05fa3d2a0a8c01302a20a72161cdab022a384214ec10d2aae11d20a8c01302a2091e12382f3060231b2123ccaf061a30820a8c0fd0f2605fc086850b085a530494a80130812110c22483af0e3e05442f98313195d054617c830119be54f45f2414b951e3d2c17c872c81fb004c07e8151110103f616180138eaa004c33e830d062a091a076c68717dd004e94a873b086641d414e800726c203f494a84210eaa0434076857d1862004c06c95e280270a2c20480130296489425f930b296503b621985b50eaa03b4328875f051647142049445275e154a3afcde517860c3460947558866043438192950ea60fec40b873320ea258c0e993b30d06142c7a5872d00f600ac6d947538e061d3694a873b821a142c3828f4b2c1a0c3c396c6fb17cd1c0e08686d08df3010c22e46d189a2014c1878305048f091c02246a3907e11fa292c5ef0a491a5e8a983250241194e1498f4a8c2b359c30a8fb10aaa3f0a30ac54b12d517f63418e9489f7069c45391331221137e50189f3132627dc93589be86830d040194195a7b606521a8d1ab24be4f6c22e432384be497c8a8420190ee01120ecc0c10ce2137a0e9c1d30d2e08041e58793079a0bec1fd81d919be35cc5d78c131a1a10ec96141d98d2e46f417d808f04020f340ec869703a61e4c1e581df075e1c7c285896306a251bc3c983230626268a191d27329fe2c1c6889571066a0c8c6814351875e2f7c5a994ff17cd0c8e255920085f708041918651079a1a5c0e983cb03be0d444b185fd22a613ec17d8f4a8bfb1e4c1d788970bfa185466f8d0d0ba21c7ca7f4615875e02dc5ef8be70d6653fa2fecd73016e302217dd0ff18120bec1838ca5016a318a1a8c2010646076434b927303a60f2c0ef83510e3e258c28586511e9617f421d80b70df10d460ef85d10d2d0c8e100869703be2182100c20106461a8a100c3230da2080434b81df03b248048a98553117e1cb2191c6d10402185434b81d303be07641d7808f283e1c7c4c286d518620c8c381829119ea1cec1e48ba5082e1b64329835106b23d2c1f7960d094a0d2c20993ad241a2e8a39dc6830e5b) (ReplayFast.packedGroup 6 0x4a2c426885120865a543a8904f26ca1b74370885b0fbe131c05f80b30cce1a5409687fc84a703ec156871f2ac20bbc1c141a38b5a13f408140018346006412980008347094c8178f050e72068c478425384a6006416442538596530412942c98592196c1e583e50da203ec80342c98592094a166c2cb05910a0621388a284fb15f412c425382fa1272000c88d0b02068c000423b86861d5c8d840cb8246032c09081e30a3a3dba0e5c06b08b905b609093e107e105ae88d95ff2d85059e37c8122827b15944fb4131937219fc7ad40cf86d659bc0d540c5894a3d2a055c0ab083d02b60e58053261a09640628183015a27cc26380cf122e272a067c053242a02bc44789ff0476280a062c197134502b6a888053111e45a200cc0ad019e16d42d885290b0e201c0fd80cb018a1f2c00c40cf815a04f4210816700a502b6067813102fa02b40b34159a6d60c6c1294131819e0ec40ac816b02621fc448d81b5024104c606783b102b2257420790f904b2065c18c813102da15d43b6827d2092470c39d86371b463c2c75b8267135251c41c08a351e4509f62ba8319032e0024036873b0c6e395c78582cd134e099c6d1416d819e0ec40b5840f21f2065c1404131819e25743a940cf832e039c098816d019e014c13e89ae850326c4384936084fb02bc0cb827304fa0a04068872c850309f4139890d079e0a049de8efc819f05b403a8131032e033c065914b02ce24341e783370196243407d8323018a16c42da83e310ba133c38383b98cde3d2a19bc0fb0262033c0b680750196059c486914b032e0f3c19180c50b6209640fd8337209203dc3a591210a621a441d5c2c51e490cde2d881fb12ae083c090416781f6059a0b6c13104b205b406780fb02ce033c8a580cb01f6065c2d8890d07560f3c6d1832307723ff20b6c053063236a2098c59909ca201c3bd844d066e04bc2d88259032e4484098853102da0f6434894af1e4916660cb80e689cb065c22680e700a5113607d844d015a059e32e8166889b16d42d890f9100e1dac1f180f316b2255a1d5d673227241246c381fa870b09cc3e243378b6216d41c24131a1f20f8c2da85b10ed6201c4ab813120a10c6618c8061115e522440343198b6a412410a805f07c6524a0b3c197008904f60568053032e3f3c44040ad832e56dc4159251019e02b409e858b0b3209644c883ab1abe0c6401781670e621c9c365915709c90c665ac8ecc82cf264407d80ad019e20acadb8197005e4b8412983cf075604f40b3844d0e4a1fbc3c4868f0dc60ffc18c8f930cca0cda226c7251011059e22682f702cd11d623a831113fd1d4e0cb83d68adf15bc279404f84ce013c3ae88ba8e9b009c139807e8e5f315c3978c70854f3f641538e3a8443102411042a789b20a9a3a2c2991e551a9e3538dec8927124c6e1472f8cd231b2391c09b03cd1aae9dd87368c4b1aac31244939f2a124c7cb46a78e463f5a2f0c29d01c327a407089ca8807100c6f08dc323fa37b2201c4930e4622ec7cb430b8d4e3d1a14ccda909263cd20a9c5b124a2054c14c9093003a02bc1858c5316be319411dc23b0f6e43aa185c15306160bd4652430b8b6249440a98299003a018c154871f1aee100c76d8d4f19ae2ea214ccd2f02a616c4928830b18c5054e6b981530b62178469787332722102c2248ba908520a6468445e182a61ef42d8925118c635dc1468d5687e31b141a1845c82a72a646b981531aed057e2be89bd0979054e47785b124a20fc40a9815f02c61fec341872f018a3dbc67581210e8a01ac2be957e87e349cc40380cb07e215e44c2819f2d921ba21f8c5b103f60fc41f28807018a23bc3fd86831a9e1d3408b85e119d6023c2e6875303aa04ec2c885030b9e1c7c387883b10925d6c1f383e328d60ba48da93588ea719ec376474d900e03142d8925102421d14a91857d283e511c07c810a8e8b04842e686b700d60d0c3ab90be8e5f058c09188ad03b6454c2e686ec833f49ec2bc819f262e0f443b0472d87b25642395c97107b11c8e2498fe88e2716c452846e79d1a1cbc79b46bfa1ca14cc1d246b79fd637bc2498fd88ce319c469e40ab8156165a354d50106d6574c3274699927217d437846018c0218147ea467d9dfe58f401a8dda8ce334743388c4a84c31c147a582610cdf1cb4604466ba7be242406d4621893236a2163d4391c3d088e69e8223189219ac1638d60847b08f46d443bf877e34722b4c5691629175e3178a1e8b9b48ac49c812286c7106c1fb836289cf139c7a145c9a81a4d222b7c1450459156e297896683b316ac9a1925d03b10006341800102ee3ab22a9cf351e5612447a14543851610bc16e856e8a0f0f8c8ce44f58456014a270c6212cb605e226dc6b70a850be643882f90e55123607192972d451196071903a888f17b47bf93ea860b29e45404171885e0a2ca5b4105ae8e136c5f840e78bae0c3c1828c4b0bae0c3c0b881050a0e0e9c39d80130aea111c58b82dd02ee2bbc07386e30a0e17f2223c5d7061e34f41d3873b05ba0414283848d274e1df442384050b4e175c18784e108ca111c38944e1aae2330a232d3a70eee1fac086870b08ca142a246c01304b105c600981710e8a0c3c3e34171821a05f40b881050a0e0e9c009873b07561aa439183150cfa156c34c83d9116104162eb830f008a))))) (q (q (q (ReplayFast.packedGroup 6 0x210cc219000116069b680008aff548c00043b1876200022bed41f000115ee2fb80008af31d0c0004577947e00022bac575000115beb4880008ab354dc0004557911e00022a7d4eb0001151e8d780008a47382c000451d999a000227ec947000113e69b0800089eb5a0400044f3a4e60002275c793000113969dd800089c34e4400044dfa61a0002268d0f90001130690a80008947450400044a1a52a000224fd2b5000112768248000893720a40004495902e000223dc8070001119e8e4800088cb174c000444da2420002212c6ef0001107e2e28000882315e400044078aee00021fec5af00010f7e2be800087b716d400043b58e6600021c8c5d100010e2e2e78000870f172c00043838b8e00021c0c5b100010dbe7a0836f011e00049b685cd06ef3cd42478f2a86df4264000808f26da1734273412b9e3a04ac24a848f1e2e441c78f41e383ca074c0f1436d80020e445b243398d5e3d0a19bc99706470d0c0904321a36214cc173431f8c5e459c1b782e68637485c3e1874c8633200c45042f99fb637c424f900a859b12646f842538df63442060c10513e626fc129830301822632156c001001204bc0da41fd96a60b346094131894a04c20fdc5970a4615fa0e2c6910d35002e00085b1082207ec00081c508220a2c005842f0f222a22005c001256a14a40e284112926002c145882f0002176c20885b103fa2004a598536838b000495a8529055a4b840e2800b049a55241e78071001e15d412c8287129615dc30942d9a57a0002005c001256a14a400581c5059f0f4caa48f1a858301948e842ad8002104495e42878a16069c38286148473476c4cf8ee08017000420885b1001607ea116c4c107f90816172834305c5080601a909081a31dec000400b8002002c068877a81930a2c95790708017000495a8529038a0f6400084110b6207f4064828b085e435c17282e3001646d41d441c5800210441459273111e47140e282012afa420c8d6921905750806208828b038a46dc8e241c58002471495a852907a9068e299845c825b101c1b64001800204b20cdc4292062196a000c0010e6904b6000831f1e9903f68ef91d681d7590409040c38e4a0fe44654053a6ea4fcc36340459b76099c7b4402fa78e1b0a000c547008a40bc02284290186014c00d82ad01fa1c7c07590a12b3613cc01787490e2e1dcc81f8001034503f600080c3008a066c029801b038901160228001033610d478280fd025a226c0e2412d886a00bc1fc8f050e72106c21e94410f761a1482186c30cca15ea07ecf05040208b40618053005e01141fc8205025a03f4320843d0f72048481f8238845b00040cd422ba182000c883412d800204b2102c87b07ae03f20b9c03d058104ae8a98f188187030c000c0010a8d030e381812b018613cc3498749045605cc061822d09e600bc0cd96e90671030e2cf8693032e0c6c16c810d020e0ab40618319040a1a0c1c58286840b0c6c38187490d260ab4061802f032e0b6408681071cc221bc075870d040a0ce2143c46707aa395a061c693032e0c6c16c810d020e102c214865b08921c7c0618287254e0c6472a82cf08c9030e34981970636043408380c31b060be218dc693032e04342cf831b220a567c38184e1223a017c34980c31b510c6e38186932d061c7c086831927ca0a1c95382e70d0a119218cc3df0d250bbe1ec8f1a83f307e40fd841122a9064e23d85590326155a103c02d175d030e061810d0a52081c3a440c3821a030c29482588187030c086850b00ee247a061c07900ee4854939803f021a102c0cb8429018615dc2858443035e0f1c34182c5225a2d4c0c28ec681873a0490a92730816065c086850b00ee2d4c0c280c305de3afa061c0770372305c5a98bfb2aba16a43bf84c701861e02177c429035e04341cb838f22660fbca8a828b2a6e052a0e1c07503861282166c37717f50b2e30896c283e726fc4f9934307b5053e8048fd909364002078c4f9137e53f44ff40b3a2ee078202bc05300ae27fc39980b301e2205c1e685d10af207742528705295e1a0c75989d7029e27da078c0b300ae27fc20289f304b203c4029873313e616ac0f689a313c210b451f968d046e275c0a281f30ee60e1c4fd40f193c25ba4878818313ae1e043c187750f5612949a19385137e02bcb4389cb2e0e26ba059c05713fe02cc4d1842700a621e412c8733088a27cc2d589d72c9a27ea059c05300ae27fc3998445080a27cc2d581ed0b6a1e4c51f9295013605fc4df89fb04b20ebc06089d7135e137c0a291af03e615ac03e81c70eed015e4f984050e424be442188270faa20ec3ed88490cd216ac26390eb0d0e062483c862725164a8c96487b10d6a13ac05984910a9e015c078876508fd0b2639088328583010c09140c58e0a0312129c9a50182260a102c321076a08120d1d0ef033505f60c1949f21e104b6213841b0fa102fe22b90b88003000402987030002014c0958001017e065c2798053025a05cc3a4412d800213d205fc0bf035e00044608053003215bc0be83d9040e218a05fcf05008a000402980bf00022304029841b09e64eb442d40bf88421d22000c0bf1e0a000425182cd10f613cc07d82ad008a0fdc47540bf81f610c42ae80bf0582096205fc0fb205e0ab400084a309e61344129802f01d605140d18405084a) (ReplayFast.packedGroup 6 0x551a109c1ed0972101c1ef827d04261b1c360871f076a1a1434183d9038a088c0198fbc8447071411882231ade349c91d88db165600645d2423182a635dc599923b1a5d088e2b98d3d07e65102109c27d19be084c1e08c128427101c2af83df04fa084c1cc86831f7a0f542148683044642840bb84868447157c38f845884270f640e282131ad600644588b38842735ac69c8cdf02922ebc750815311622cc20f6c3df05fa3d142038da903da05dc1c0849f04260e1477f41ed87be0bf47a28407046207b4111825884630bf47a2830b23b20ce2111c683090d03a60908177093e4c3c12280e90af507b608681ed09e6127c4438222804f009c118878d0e990bf613e840707be048409185f7076a125434186c30d8e0f5440182fd2a9610a402e844921420b1414f917b1d5117de1ec85f5838a3c6a2ebc05d0589174e34181c50032365c6ea81852809173e0e28da288b335cc6b58d7f09ee15cc22c8cdf205e34322e5c4111ba50b361668fec89cf107c0be444589ce454c222859c87ef0fe41fb8b3487a7069c36b83d28b5f0fdc465444589ce446c2224591876a0e422c5cca3190e0c445e644918b1212422c2cd2f0e4a35da273c44502e61a5c248d1070449111622284e686c72ccc6978363175111162eb831888832af40618b3c88072224609417d891e026c1d783910822096415484070806157c220815317522db46bb8b330f021dd49c28717015e3364091844500ea05f4684448f8722101c2478d2f08830e4420386970881123e7a687250d2e35dc220c4571e69100e1ed839107160ff42c14299800e30fa0ccc4930d4e100c45d8dda828b06640a282990922477c24784890aa50a660a290d1088205140cc82990132126679a8da9093219447a1429988220754865823d1e56463414c41b5836a1fc410f41d787c2361c01c81a18862068443941998d7a16142a9844103ae160c20f8383033220da2c2d0d10289075e35e8145088210440ea81d7219611748b38283064a04849f289ae8ac74f4c242452d911219ba0a2c5630d7a051429685798d2e154a296c1450ac61ae435e85530a5a459c49782e722a64f944e5452d8ac61af40a283250aa50516220841f070648842d790cb0c2241747b6849108f61044296851f2bc609642cb86590d023a3c0628975132605144eb45638ac6110475e85791eda04aa2bccf35053236a4795849924423d0c74781b10ae1066628f8005033115ae0ed88a8815342a40549318898b13142c245638b12454c292d6450479126e328823c890f0e643a38ea88883110424386bd09cd121e22091df091e126c24385528937123c1b74441a18a184482e8f6d093614942b18441228e19fa2b1cf6d0946149635e836e893749347b681aa86df0dbc112449182e620da247c6bd0ca10d8e38f83631aed11be86e846f127211c42ed91b30449118e12c837786ee142a1dbc09904dd0dde2b584571fc90dbe2c4867a868b4134ae9433f9db2152c7cc42f585ea272a13cc345067d07f60fe89ae806300c413c4045808a09cc12e8dc686770af419d4349abc603b2161c4192905066698c859682c70af4076c9f1137d02fe45680a102410226041808f06de1644242808906ee154c2bc81630b9502261c88083011e12140e980bf03321a141bb83b70112159c1da86c117e241749ba84910bee0b0a044c3b7011e074c05f8761010612141bb81990d0a02241a480ed0d8241742a940ed91ee03b21a4c349222d02260cc868503a602fc3b082e708c6022412191ed0bb6429c21788cc88c7023c041836f090a0ddc2c5855303a614921dbc1d306de17041bb8083011e12142c585250aa50dde88d808f0106121418cc3771e810b0e7d6848f1f5d06661c88199011e20947a340bf811e0dbc04480bf0332164488385cf0a4605a42314199811e020c242859c817f02fc04785cd01061214095c6510aa502fe04785cd010612142a98391076a023c04485cd023e02fc0538083090a1af445f86ed120e414c87a833a817f047c1c88083011e0dbc24283db0b22074c044810b017e0ed40cc86bd0ba604ac45f86ed120e055490286a92a020dea0ccc36f0106023c24285910ba6154a05fc36f0b22023c0448083017e04ae2fa85ce817f020c047836f0b22174c05f83db023e042c0e9812b2a0e128a095c4a30106023c24281d3093602d4341867f23da1bb477f900d06320b1205fc36f01060f6c08f810b011e12140e980bf0936018c97d801b0e0a10ec1cc86830b9a0b0c7fb40bf99d6047c06f836f07b616440e9808f0112020c2e98563024e0554aef85cf02fe06646b080bf1a0e301c1db812a817f184c5d284c7017d184e1be86268ac735841c8871f090a2e446968427098e115c3098fe5250a17d42b1951e8c27173c69286130c4f158c79646139a4a0df46b044919fa23f942488ffa8bef09c413f86e4800321e4000419f833e00022f7c6ab0001174e34c800082a7054c00045d18e2600020afc15f000109f613e800087f70fec00045cf8dd200022e5c6f10001171e67a80008a4b149400040f981f200022b8c571000106360c680008b8b1a2400041b5836a00022dacaa100010fd61fa8000816b02d400040f581ea0002031c063000116c62f7800085530aa400045af92a600022cfc91b000116664c280008b1f163c00045878fee)) (q (ReplayFast.packedGroup 6 0x414c1bf409588f61254306953f0c12181ca808eff120e0a9c8074001812a031404a8529132610444fb85a713f613dc11e855f000212844f489a3067e1c7c501854513ae0f2419382ff0aa61d140ed88bf06150bfe193845f0f2a0bfc28b83e3248a1f9a19fc095000227a420889f7047a28dc3a281df1e9a0d5cb4c423dac8a08f2138c3b50d89020e1be841106f2104c1f581df03b6020c45f833f10be3bfc13c803317be09c47de44138a524f4c9b883eb86fa0de40d785710e8a59141bcc3eb06fa08f62e5823c80630de401843eb8aa60df4208922a86fb0df42ce83eb06fa446c18c43eb86fa0e321d1c92f13950e3613785d904490df62228529088a158a152c2a5137d0d763928bb2817702ec4d6425584aa1b121abc37d13e50d1638286330e021b4c1d1433f86d60c2c1bf83290bd50afe23d84110d06241c7a442bb87be172c22b42b987be172c292423d932e08f215ad4bf17490ab679a86211e85060e2278d0703062e9a0a9c1530a1509e613c8e9a84471ac411142938862068410a4229885a069a103d54121b20f341a2412da1e6015a053c027081202d4090811f006e031c053860d26ea552c155812d072212e427f864f0bca00ba096d02f21320ed48cf91d90ca2023c25c808504b23ffc0d3843f01fb0d5c4c540a7804e048408f911b006e02d424f8409057e029c0e982070e3e0ed432880fd09fe021415d934b07da04b415682292a82148c0bb422982424264817947706ae3d1a096c4ff0b32446c2e382292a1204b2114c4ff223616642e390992a823bfc11485671cee3fcc7f18fa7222a406a114d4050732105c4978c9515ca2dfc650420783a60e440be8449097259e445f951b085257c41ea40fd8c0e0ed427340a78812125422180fd2731009e05380a10572042c035804d020e045c24f936726f24a940578409004e40bc11482070cca181c15a91d70c9e16441da844907f6066431f87052be21b647a5834b293a094c6bb420784520ae408380a7254a02849bc9367022e042c026806b004e40bc24f852f015e037c20482070b2212541da8449051e06641e68413273241f431f825906ba255419f8f4b05262ea219fcf4b06960a4c6bb926d04150a4e14982531d8e1c2c7654207a3b2194432682070bbe177430584cf067e12f2114c2b9020e029c95280a126f24d9c08b810b009a01ac013849f0a5e179c2ed85e50c5a18ac2678229051e1944103833f0b4214fc23b816904b226541abc33511d90cfe0cc841f070651ea103c28f072205f42be827d2a363aac7a3820729ea23b2147c3b50d8508a624f8409056a477c2c88495076a11243238199079a0fa445f951b0259009e20493bd0452179c013954d23be16441da845b0c8e06641ab85d70d6d009e114862d08120afc08683ed07d60abc1d685590ca2071c147851f071a009c47689990a5636e412e833e804f3e2c6fc8fa904ba009a28fc05d0cdd0a3e7ad80450cdd08a611483eb055e1564328864d038e464a114c28f0812553430386790452164424a96af07aa0f7c327428f88120a3caa6867523ad0afe31594088573029c20480b508560a2ca8b82b92302553a15cc28b0856541c8c093d6814f102405380b50516567c15c96872779029e2048107254a4a6ca9f8123001a029c15f84e70b22125425c967889cf477c32644938332160a166c2cd201511ce23990b1033248ac0914487876a304a239d0d10aa50be6337870505f1115eb22929105f10bce4d782f1878627a202bc99300ae280a0ccc1990822101c17882f287830f642e742f38822101c0cc8099078208f4208840703320264285964505e50bc6178897d00f628f21e0c411080e066404c850b04b20bc42c482f388ae369a178c07d00f226ba11ac3db071506662038697080e066432884730aa50666239840702fa051420881990246512c01d833a833311cc203855305e205f41da8473080e0514208825909ce209432183c106660664010803700823d1435382f31dfe0a8c31186550436180411a878b0e7e1b2429086b68333101c208825902fa051423983b507820bc441281990c1a4fcc32782970c62121c08b82e0890f101c0868f450d4e124c3b48da8833349ec199840702fa209423981451dfe180424381211e8a19f405082a3046a036c3c5902d0d42590402e8198890f49ec203817d028a139c20880972c5e14842b5928285e305f41da8473080e05142088259090e0bc41e0c3c12a960f643488117006e1d8c77f8fad1f723e3c73391151f5d0bc620383fd090e05f4052859508e60514273851f00060a64178895b22c1147e93d817d014a16540a283fd01b6147c679902a8a3f0294306895b0c9d121e0be8407028a3d9c3604473880e10440b9944b07fa139c28f84730bba41142cb4459858e315a1f9d34105ee0c0c61143c187b21a4429a4385902a33421b4cbeb030a2d1a185c36906d610341bf42fd8ca210441ef85cd07be15e2122c41107be1734090865108ba01ac85f91df0c72084c21d82f88463114c5d742238d664012109cf45038e0ce43528650838f157c1ef84071e8a07b404584b904261a0c0e386af2011071e806868504b201d416280330782088c00e940504621c7c0e386690dc6354a0e3cd771ade4c040c28149038e213a118d00d0d4a0aa48869131048643da111c2c50622) (q (ReplayFast.packedGroup 6 0x14a40008087011a00ec01c8651028a0af40f2823700c2074c07281cf0852196c1f290b2810f160404380cf00c2074c00080ef06f619fc072902f0d0604047108e4306823872080cde50f8903be03081d30002471408a40cf80c2074c0448529046e10248e28443025a03ba043c0e500c2074c17580890a520004214865b205e4d64204868302f647b433f90831dfe09e466f83dd1c71020e030808903a6142c2948001007a446c1c3858121921194238922908a20bac0438101057a43cc11b8083039a033c072819b100640341a38efe820355ec11080d880c306b40af810100c2081c105d52b04c1081e03081e38a6608920d6c3cd0359057e03083cb03d2089487285330335040622a80618002078c03083cb020214a432d819b0812215406c867f069101860f18391000219440af806120ea45d429f952b00ba0ee2030c42b087e01840f4415f8002057c8c9865083c718b400082eb0c99057e10584a903c614a40af812083c718bc0f1901f03d1078e1058933041612a400082070a4618bc1e681e32b6a122a105c0010ca107ae3908b3c835b541c096c3cd020206b409681ea84071bec67e41eb80021a7c27283c51cbd06b6000856682970b7407841318002128a096d4c1020d04062d8844481ab2ea45998d2f084e52fa030c5b100c24dec2168443081203941da813080c303542d8850b07be139403081eb025e06b403783df09ca16c41e2829a81ab16c429480d500de040427281ad2af604b2080c5b10a520ed49bd842d08861024123805681ab16c41ef83b5044a12ec6c3959d01aa4dec1ed94c1084a54ac34f82cb100a403460940d5876a13940a54061834e16c403093a3002a04046c3959d265e13cc1da869d01aa24bc87989ca83ef19840fb41f3a14e0ba499c83e701ae07da0f7c5830889067e15e8f2108b1064e38f839082cb05940b6d3e1080e41720b4c0db2c5e433a0b2c0430242028403380090ba2036c4ac928282c7066409181af0b0615ec0d781a7064e229c03791110ba244cc00a80db05560e7c1ca95fd2ba6122a0abc3b50d8e05b409141558d0624041628fca829f06144d1414d800209620a1d34d1b8a1c0208dc4e91ccd040e9c0873c81f30b2c86493e10235032e162829f1d5102fe25c839080cb024c914813d00c902c621394d11155024e08784ab0dee04441ba40838106024c7038e2e8127152437940839c1239042a58e32800302fc058800107f6024c041842117262c542138d3d0196529c68e40cb80020fec0588b930126020c3b9903f061a082a05fc09301060c3c0588b530126020c18780cb017e305a065c093010610842dc40bf87f21064187944f17f502c604980130105024e00083fb0a1616c404984a10afe053c1e8409380020fec28585b102a6024c1e485c11a5d024e00083fb0a1622b405785b1075e054c5d480931aca2ccc2c285a708a634ba049c00107f6142c1ef859901125b2420a85b107a222b405f839102a60ff48df8169019a078c29d91a9126a40b435e8260810700041ef83fb01060e44b6485b1115a1c7c06f83af015e024c06584df079202c42bf80f90ee61ee441d8155109a213c3a78157174a13dc55e88bd170e2ecc2d6904f02064e8436f86db0a2605340a184cb099a064a0abc00107f60f7c1c8871f0b620ebc04980cb09be0f24b6480df01f21ee481b81558b260554b0693a882ab055c9a48165160d03e681f88492a1e164a058c00107be020c04496c90b62024c06584df0722166445680bf07f603e40a787ff019a55fc035801f02aa02c436a41578e0a094c7a540b18106024c065800107be16c41e4839101f202c40a7c8ad07be022405f851d23f6049e0b99334819700041fd85b107a212841ef96c9072203e41ef8089017e4a9408581ef0a5e511c065817a812700041ef83910e3e163c2cc88ad011202fc2d896c907f60ff42c3819f237e033404986490c8e1aec26d814f07a2049c0ab8d3d2e5a34745c981911919053e1fe81692bf5024e1fe800107be022405f96c9115a16642c383fb033e46fcb0a853300d60d0c085846b2afa4dd41304083940626bc04183f90e4a27cc2d48093029e410c38886650e1e1b64294877503e651e400083df1326278417b81f1139602bc217828b240a0af4abc94af23ba275c19e8202829f1c94a3c841b07f221343c087bb0e321c6ca879513087a26bc4f086f505a205fc8ee884b1395025626a88f48127020c00089af012612844d140938e4a0fe44f985a90a52129496c884d20861c3c38892e30cca26fc17b89a307b61094a57832b1395020e00083fb13d1019615e82a4808f0af490293bc8067472c362400180660004041839100ca0bec13782250d7a578c862804680cb454c8b38001088a020c19284850906472c128810f0745011e2228162806700042228599008e024c03281e50b8e50a401d8eff012a122484c95d3029e0dac13c8032812b000418c4065888a4c1c0328318812709bc22a81e900de4302023c001088a142c04a8047220e024c0f490d10449024e2228e9d01260cd47b9859c812b11140f5803d2851000604184110002048c17d81db092a11ec04a879522ca3bfc1b582790b82330a04ac23d0aa6020c000841102460bec0ed80952332075424a823d117e0a9c35e8f4d150e1612153c4950246076c15f836b1122) (ReplayFast.packedGroup 6 0x9a476b419b8e0a43dc1dc418d9e9a01ec01382ef0722063403d84b901360aa41ea819b08521b142ac8656833701ec1ec83d508521124204867e831b062c1c884b5080e12e4042855f1e9a088c36381c70ba201ec01382c704b201d40c6819b034206b43568fd908960af41428efe835b01ec0d6835b022a3a8a0d6cf79057a09d41508bc0834313640d089f1057a4d3c77f41a180f60d6c08a8ea6833704340cd8e37063a1ab477f844b1c75066e71486ad1c56112c15e82851c31064e6548508831b10e42f4876f1ad5062e1c884b91e85060e01c825880bf017c0e5417d807e0acc2a193ee82f7001c01b85c4827f56a49a240278e3e05f40bd81ef075e1c7c04d83050b0a24041dd81c507860c9c6938d3d004e060c323813f172603ec096855d04ae001c045825f0b6e014c091413f8b4a13dc04d8281136a2c54625840f25da1b6409f41838136349c69e83270d8a1b1c0c18b93050226d458a916b25f9060e0968391066e022c0b3417b875e1c7c391408f811e34320afc519175d055e21a800114522ea40ab871f091e2e94a5d84f70efa4e245d0415788360004514814b16a606641e182b48297064c0ab8bb306da16445c9814b051a2e820abcbb30b222e4c0008a290836052ca5f8ba507fa0c5c3dd85990d19052e2c88b9300025c8c51440c382962084061830318e1052eafc87a1172504c60e283c100ee1bf2044c14b011104b61ed8292825735ac59c89231a7104562878aa28203079c00840ef836a167a06ac58501a903962b28d6a819f09640e3900d205e10ec0c181a71dd902fe0188445013102de25b841d0132066422240b385ce10bc17283ed052241b44a840b18e8e2a8a04bc39504520f5a046c61b1bad00c6018849281130a7423a403d895600f403d8096810708ec112407981b2036c15480430a6e095a019c083004f0efc38f8033004e2fec04689f3011201e2046c17d02ad022613888030d8e00e412c910926ea578a03cc033024201e2013cbfb0e3e009c1df842d2d1a00cc04d84eb22f215dc921805c804f00cc1df803904b21c7c01389f3031a0484b2081230112428424f815308524fcc963870503162fec1018dcd1b3902261df871f02fa0222013c033077e043401393e5006700cc38f80bf077e1c7c13886c70166183c895808d10621bac4818d7a811b02c41df871f0d8e09c405b80b30c1e44ac04689f3010e139401983fd080e142c1fa82c12d162e8410180e30852146c8f7909e816f1bd4058c3bf04e21a1404683bf010e139401c8259174202c428540b3811a0efc04384e5006600e412c871f1ac62e8421380b7164202cc203850b07ea06143d785b4816f13942ab815309e60f140c283e11c8902ce1df80898072022412c408d877e021c27280330072096438f8591031a05f425c82710d8e195c24f8088810f00cc1df871f010e16440be8117011612e426082710d0a00e412c8d531aae022469983db09d6068467e40899ac62c846a98ba10502355a043c0330e3e021c2038390810f0efc38f80870112026a043c3bf0072532438f959f085a5a340434089a38e0e42043c3bf0072096438f86c70cca142c6b18d532636333a013d5e30142567c01380d680f34f944f940338e3e01e4043822b0065021e03c83bf00721c7c04380992c8a0952043c039010d01e61df80390e3e01e4043c59102fa160a03cc3bf007209644f9807901321c7c2318de1033228dc22e80870d8637b430384e90c9e36249a68577004d021e38f83bf0072026412c89f300f2118c0cc8a3708ba22fc6f791811e8a1c2c6b140839ac21c846b1407b811200c600083df0ca20f7c04381d50061018603080390002023404183df016e19446d6807b062227a2041c06103d20ebc01c800103ce020a047c72919e1023601c8bf31f99020e2948083062a33bc4c94089807204c2041c039000234e426989e880c3018401c80010106022469c831313d10226188830f13fd020e01c800117e2304c18a89ae806300041ef915302560f7c03081df03b6104487e91651d7a454c20e850b0f2a06bc77f803105d63d2a018c5551d1a3c6479c80311e7501860008089011e0bf201cc03907be1044000808d1ba601840ea849880c300e420883df011a374c041850b00c243f41758a8680c300e420883df00c202346e980b30559023601c83df0002126c4cb803900020f7c095408785720ab2030c03900020f7c32882fb07960f340308963010e02343379237257e159c13d408d807200041ef865105f60f2c0418087094a19bc03d966c810f00e41ef80010ca20bec15d82cc810700e41ef800101060f341e582fb0489020e041803907be00043288473010e466c3828f4b087619bc05b8264810f0784030959d28da192a041c06100720f7c208800103b60744091812109d6028432893670506466c33782f90e0a374c16640618072018427981dd1171018601c83df08220004030801b05524bec0a286830e0a084c21d839920250186030906501ca0312030c0d90fe500ee38f8bb3021235fa01cc0610112000401c89ff0076020c32d840905ea26fa041c061011200e4062403b80c2022401c81d3238a26fc000808913fe0c1c4d7403980c202240e98529007600e41ed90f3020e47143f9403b80c2022429480d90812196c07240398106018404481d30136)))) (q (q (ReplayFast.packedGroup 6 0x1ec25c826b00da48449a580fb114d00960108025023612e46d4402582363cd4012827d1dfe101c03d80970052009c042808b096a06d40978049034e0dc41cb90f7009e0f647958f0d1e860ccc01a83850495013e1e384f3053e0b142fe40498706107c08d827d080e03ec0968159092e43dc270801d180226646038d3317c900a60108da8804b046c03d8097004a048c0138085011606d420f838323a6089c09b81c706aa02aa012c07b0236025c203888b05620b6408d9375038e0104937882d0146036a011c0cb1d1d008679a811b00ea03a409580210046048409180250052117409c816d041e07b40b2926f23e100a603a812300f645e4014804121ea552c937843f241d00a603a812302423c3410e8067015e037c028811b00f60434b1e805d00fe033c3ad875906e21a840d49241024a1d042668289013e1f84b7984ee804b009475e4023804a3af4074818100ea089429c80211e6a04ac011802900ba58f4305811b00f604341eb83b52d2e467c3378f47009e3e7a014c60b00f60124232844d034d008e0c0807506e20e541cd8053005258f4011921b1bfe058ca954053872a0604305805d2a56012490d801723e2014c09b8163105a16ec08e40538b6a11da010c021072100a608680cf1f361f247cf402181d2009479a80750052048c02980750246048475e820f1e1a02041b8812d0042010402e80ce810301ec27883d68053046c0a484b301d2009479a807b0102014c07583d706e205ac7718ed702ba00a4067416b80f60f5c1b883d900ea0e540b5818b04ce033e028811b021a033a0c5c1632c7905ae03d83d91f42058c02e890082c749bc9f940eb80ea3af409082a900f64b1a029c14900ea014c15480ea80a70094074814922f23b2c03a811b096601ec1ec83d70726014c77f82731201014e345926f00a505761338ed6829304ac074802500ea11740a4807b07b6153c090812302e603cc14980db2ac20f5a0a4c07502463af409cc11b080e4f840f681650c32058a074c07b04b2009475e80750242048c0048248804b009409581b71e35033e3ae824a804b01d401282731dfe48fc08d80cf080e00941398eff00ea04cc0d880e8819f00941398eff02fe01d403d8148804b05fc03a807b019e0084b1e802502720526112921b077904e603a811b080e03a608d807b1d1e0d6c074413384fa046a067c0cf025701ec12c40cf83723d0403a812303623cd474780af0236101c028810d00fe1d6c861909b00f600fc06781c702ee05e433293e106a6054c0928f2b1dfe1544302831b043611a42d187410992487a067c11b06660d7c1ad8eff19a208cc3028603201212cc7ec40cb980605240a38bdf0ba22b5201bc0cb0d82047c9ba80a5019e00dc40280c7925e2f4a01bc11b0242021405280cb0d82047c157812b0956033c03d8591056e031c01b83d907ae3ffc1ca80588257047c36082b7018e046c09080852dae4dd42c8807b04b200dc25d816b02560f4c1ec88d7072a3ffa095c0bf0d2240740ae8364819f047c36082b70236048404296d7055e16442cc807b04b214cc0ca839d097646dc7b1816b017e057434840cb814a01ec12c811f015e046c0908027019604ac8ef91b90596161c25180b50b1a1c7c0678d608257032c03d825902360484013900d1ac21cdc806811b0242009c38f811f015e02d427280cf819e2cc459d8ae903222aea067c71f175e033c3b993850cd9033e81f884911564c72065c07b04b2046c09080270e3e047c05780372e1e005405180ef0cfe40346b080cb24ea15b409580cf175d04ae6378c1f18c206445b140cf880216ac0f890810ee635d41b38cb081972ce428085ab046234e2052c11f024200dc08d802700f612e40658015018e03bc05283b50cfe0632052c11b080e04840658015023e031c0528027083e0e0c25c85970a0a1cdc6e286c08197046c0908027083e0e0c25784070972047c01b928f01b6032c36082710cee4dd405482b70b2e01ec09c850302661bac8d2872b0315032e08f8121006e036c08d8407097201ec12c80cf23be4dd48bf81a1016a5954095817721ee032a095c11b024212e4817819a819f047c090803701b6046c94784070972157c03d8259010a01d40e3900d081a40740678503026e04cc24e8617075e04ac0c6c11b038e01ec0c640cf8242046c25c8027083e0e0c03d8597099e17b42f287010bde033c0d0c1210327046c39b802682770d341ad813a82af2da40ab8aac8317071405f411b8062111205fcfaf02363eea043c07b017e009e7a6818b010e009c3598c12804f021c01381170722062c25c8f4d00f6079c15484e50d3e5b549ba81c7031b033c8178704810f0e4401384b90d8e4dd477f818b04ea062c1c8802709721b1c9ba8eff0bf61b143528f4d00f6240404d82a90cae2f2c14b955f0c3a10a431a83d5103e0ccc1174027831a009c7a68087023d0636013818b1e9a1acc6b0402783160e44203808b010a157c03d8f4d004e01d412c86b3031a17440d081ad025a047c09580df010a17441c8855f00f63d3401380750326072c09f85848397055c55e41938722157c03d8f4d004e01d40c9813f1725064e2c28f4c825735ac59c8193025506b60d0807b07ae3d340138f1a834306340c5807b04b20aa4817968d023e470c21687051e9601ec0d3866f0206) (q (ReplayFast.packedGroup 6 0x1434f811b0b220ed4aaf86572d1a071a002c007085a01ec12c80190236161c01180050052048c27e801d076a0a3caaf968d22d60b1414f8eb0803b001c011801d182500a600e811b090e009a002c023000e007407d811b000a009c1da8998800b008c003801d01f6048c00285911331001600384fd09d6001403d82590032046c2c3838301365584027866a8047001c27280f3017a001400c8029005e048c0118041019a01141c1807900b9011600380fb0b22159a020c007005e048c27280f3085a006407d80db0ab2159a017c00701f6046c01383b50acd00a6003801d023600a4013808b076a04b42ea4029817a13ac07d8023005e4dac9a591508047048c27280f3017a10b400c811b0b0e0104914937501b64cd40e3926f20ed001e00280070706021c0908123008a04b40668029004619fa017c02f04ce09cc7b5402f9b7a09746e44029800a001c1c180870246011409680cd00820484014811b038e00bca7383970092008e01180208093143408087c4805f001c08d81c7008a00142c380fb0706021c091812101e600a41078009025a01040668049279205cc03d82592ba60d648d8845d2a021bac2f6802f03ce06f2024c3e7052a57842238936808b00140038383010e048409180290012083c07b80f3023601ec00c80fb0b0e19ac0d481350092071c206839f00960aac34f81e72bde574c022404b8d86197c0174049855e462a014c07b043210c41eb8028808b096c5478f151ebd00a600280070706021c10c84310e0a048406f80fb00f60eec25f94211e96099c3374023810e046c25384ad07e1001e003807b07760f5c78d400782361574096808b024d0016226811b0b0e0f6c00281c70152001c011804b005213ac924910f0b2d001e002807b046a001c0968045076a0b3a022c44d0236001c0968005038e00642c3823522fe1c1403d811b0b0e05dc39b801d01620e6421d8eb2800b0124002801907b6165c09b80448093001400a80490242133c2f291b100410126226811b095e0082022c007025a0ca408d858707b601ec10c84eb07c60f5c2cb96190a06185a002c11b00f6001404580ee800b0014028811b0092012c07d858707b6048409180f70fe217ac020846b02ce4d2c2cb85050d9e0114a73400582360124025858700f6001410c849d0b3e0fa41f1843101ee559414c85ed0bba0f5cb08400580f6001448494730fe20482002c11b0092012c03d801901f6161c2ae812d000a022c14c84cf024617b42ee85e513be0104a0b86eb06d601161d780530ce201145f84053824602bc00c80fb07e601742f18ad480a3012439b8234809708d401180290e6d012603d84eb205e02f40d44029889a08d408d80190d72029407980f7251e16da011c44d046a046c00c867f0d7a1ae49a680a501e646c43f8928f02cd00860148ebd004604ac01080491e3500a6010812b004600a4028804b1e35014608d808b00f601442c3846701b9014608d808500f644ca025cf4103823a3a024c1bb1e8100d61bf91f10a71008679a8023006a00840248eff1e963d0451685491811012608d8023006a0894b1384bb1e02112c30c84650b3214ecb614021804600d411280210326008c01a82252146046c013871f2c4e12ec0108f3505d62064232844d0e0a40bc00d824321ee3d1c27484e300960e244cc4035806a008c7a04035823600a401384b70116008401180351dfe18349de82412436112c8cf883d0a7a1cdc010812b016a40bc053801d087603944769010806b00d401480210422046c25b812b00463cd42b2854b00920cd4771919f04ba181c10082a31dd101262b2811b00f601240d383d70b0e007407240498236022c042807b025a44cc10f825d026e171c60140359e1a008408d8029004e021447e934b00361cda012c6290d4500860108da90236009c0458085004616440958f3500f600942e88f41006a3c6c1eb812d0296012475e818506c5012678d8f4107363d2c2a48362806b046c045807b077607040dd812d1d1e0f8475e40258b2201ec2fb4023804236a40128023006a0124099807b0e0a19bc7df8eed07ae0ecc2758b52809300940118035023604cc25a84b901161c1478d8ebd150e4aac02880490dfd00d608d84b5097201ec1d783bb0e0a00d4a8383511e9609b43374035823601ec1dd84eb075e04cc25c8407038e1a0caa9810311ee0b1477540238236009c20f81330972022c0428025080e0a4c01183af006a40bc21483b50036466c83b81c717b2595201ac6910ba23af47a1827f06d210dc6018b531812305c4518ad48047046c20380250266014c0428f35006a008a029c02502363c6c1b884b900a33cd408d8ebd145a3d0c955805b1dfe187c851844b150e3d2c7a4847f0f9a45ca01ac035023612e403d805100a6071c1ec955311ed014e78d811b09720d6cb604051806a046c25a84b901160214203807b00a20ccc2e894cf2c323c6c7958f430276191477f40518236101c03d83d90a620eaa01ac11b004e101c03d902f076a006c0e3955300a200d40bb849f0cfd014608d84b921ee477cb2a403589e6046c8178133080e01ec02785f2804b046c0128051004e107c0eb8133010a00d4203802280a304cc2e18262806b0094010811b006a3bfc47b84b90bfd00d601280351e8609fc78d404981f604b41a840358236) (ReplayFast.packedGroup 6 0x13c00c8381004a00040cc805100b2014c453914300aa002c23e4055800a0e040a0805480b300140128381028200041ec840f142d014e002802500a20e040a0800100a6071402ac40f2225014e0008259003200142858eb71b46061400e807716a50146002850b0002096400c83d70776069c9c08eb6809f0014285800104b200641c080252a4a087c0278199028217140bd81f922aa07d42cd85432702285c75b404f800a006400094db004a009c217804f0d760ba49cf83e72925013e0028019004e0004a6d8381004a589c9538091001a141c0b893f4804f00140008026809b2e5c1ec404b800a04144d7404980020f5c1dd80be80430014285800100422482022c0050002096401e84611f810106002869100020f640cc81550ba601dc230402f800a4572013c3d707760a1a012c005005e009c0128460805f0e9c012c005004e1c7c012801909c210b41fe968d005d009e0128019004e13841da842d07fa5a34002802f8d06015c015c02b1e91009e1d38005004a0064013803d00820664017850b02fe061c0228993000a106ca5f89f6808b00141ed81c88083009c01e8025003200144f489931406106ca5f83172cfe178c4fb83fd012a27ca01ec00505e500be00281990abe00940138019005e26ba014c0050332157c00c89af005205fc017c02f006f00144f48993124627da017c00505e100a600283db042a10c40624027800a00044be4025800a041c72d80050789008e00281310ce5008600283d707761c140d3808d00ee08e200ec0051345006e002819900022e5c1ec889f0d223c842df89be802f0a7400280e08013010ca3e4007885e122c852847907da2542002c0210012001c0028da8800f0b041914005800e14cc173819d1e96037c190802f000a046c03d8027095e045c38f80f523be052c11d849f2afa0d2c1dd85c92c19001e017811b003a009c00d86bd0c0e467c7a5807b04b212e42cc8085269612c425b8017000e001401183e1258e069c0d286e70b8e047c497832d26ea0e941f1842928ae0b642c585150a923a42011c07b005e046c00e802700361af412c84b10c0e467c25c8017000e03f200dc11b003a0124017801d002e0024002807b00420114299801b258e016200dc01d000e00bc08f937511ee005c29980c6802f046c00d8026800f00bc08d8007086a005c1da843f003a022c01191df26be595487b960129364ab2011c00516a6001c21a8017076a01ec12c810d004606140a98bcd1816234c567809d180d008e0038435002e0ed42b3871f1bed00760048da8802f0024017810d010e0e446da81210246005c011806902da01346d0805f0c4a46046d84007803a0e44017800700371ae434f4007805e1994003801d07221c7c03d83d907ae0dc400d85d10052047c0578037075e00948c1892e806f2f54a1b8ac2804b047c057800507221c7c0128f4b13020d8401083910e3e14cc7a0892f0a9a16bc5614029800a0ebc003801d07221c7c03d83d907ae0dc400d85d1004a00bc06f8021236209648ef8981029617244ce8926804b2f345f58b4d07ee108c9b14023800a0484622812280370024017811b009a02140908dab003624a40358d951b42369c2a58024803b00240224007875e00240178005023601ec003855f080e09f41eb83d9002e009c042871f0ba2008c9ba811f01be1cdc00e813f02ae0bdc4d940238236005c04285d10972101c017800500f643dc88696550bb61794ae9868112ea18fc0524017801200bc0028121024602849ba93672931001e0038009005e046c090812312524dd4a4c4007800a128c0a5811b010a001c2cc8391075e00bc002807b0d7a1ae41ec85d10046005c2f291e5081a00dc29784c508960d6c2da40178b32046cb2a91b921ee3c0400b85b4804700bc1c886b90d7a046c01182cb2371008e1c8871f005e001403d85db0bca1a0412c803701be26cc2e48022800f0e4438f83af005e001408d807b07020ff407c82590946007435e84bb0a66052c78780070985007eb0f940705c900260048075024226f401040098052002403a8123024202840178005023601ec020822508aa4fdc03593e1003e042c12c806311ae429401e83cf03850106014800900ea048c09080a1005e00140b6805f08ba042c8528041085e0eb41f69466808301d40908123005e05b402f845d214a3d2c014852c807b10bc92b402980ea048c017802903c605b40d14029805200bc3039174805300bc08d86bd00520e42004c00500f6069c00483970a6603a2004c075005e048c00d816d024202840029379001200f419b918108b900f6002807b034e10bc45382e5210e0f9c16c816880370e440908123014200149bc8067001201ec0d3801b085e06ac0c0873709ae421c35e8082805f00f40918121005e3d046d4812b037206fc75e80091d1d00f6017811b010a01040108e5b007a12c47958f431e8214cc02a4041822e046c02088c9009312ac01040418092010401780df07221c7c0028d610d82052c342903a8093046c25884b7022e022c042802f000a0cec42f8035240a156c829402f805e011608d8021095e36a2020c3391e8900be08d8075005e129c010402f824200bc22e805f066e11ac299900d080500be08d8029895a0082011d731003a0614220401d81aa3592003d5f7124d001607d8007085a))) (q (ReplayFast.packedGroup 6 0x5834343871c802f4a4c81d868708750056002800d0e0a0f6ca4b8107002e10bc08c801505c9005e002800d0e0a0f6c083800305d61bd4acf80df001e093c12692a722ea47dc8a88ce12525005600283db020e1c1421782df0689004620f8e62801f0f6c5c9800f07b60d747a6400f883e000c251400d87b60ebc006800f00222e9412c8abd1726169c0a390690006057a008c005002a107c008800f001a142c7a684270abe0ebc13e95b30ad21ca40018114802b000c1ec83d7000a0e4438f8089000a0f6c0fe400987b60022008c00d0b06004418c90dd0b3900466e9867a801f000c002800d07b20f5c1d8840f09a205f400b400d800606642514003801a00940018557001d00360128003076a003497a86830055003600183b50019003e0028056801b06641c84009800a549410f40038032004400a8009004a003400d800f08ba000c126824f05ba48cc8a8804a8007006400480150022006c0078225033200341938025085e000c0009135074a229c06e82eb213a57f200dc019000200540108a0a801b00640088015001200341128455001e1504105400d803200440018001001a0664011827c803300140088001002a549410f801b003217d200dc005002a0004a92821f0a1600441dd87050ca63ada00cc005004a0004217920725ba528c31d86cd25a9004600d800104b2000c00a8011003200144d180d9018238040c2850a803700041ec83d705ba009200cc0050002000c00a80d90032536caf14019800a000c06c90f2802300041ec83d7064e009421783af02fe416c008800301860056002800d000600941ed96a1029a10940bf80e7007a142c09e80368023001400180d90176383a004c009137a00140068009096212a42568003004a0e4435d86bd05ce4f944f98071215a232485380d8801300140008011005e002417086bb27ca11847a64009800a00340048001002200bc001827d004212cc0cc8649004a567c882949702ea25ec16e8241227a005475584612916240200ac6bd067500460028003001200941c886bb00220b84acf910501a637ac2178026802300241c886bb05c200141c886bd004a0004a6d959f0a72578c02388dd0039002600180250002004400a86bd00120f5c1ec82dd003200d400d80e7003b0014076401b800a0004b3994c70a71006600c800c80130034004801984fa039c0144009800a005435e8025002203fc001800104b2002400d9587057a0064073803c8037000c008802501fe002400082590036005435e853923f20af400c95e30079002600280012ce655ec00485388037005435d8025086600343248647210e0b9401a88690036006600286bd000603647908019137d006e0128001038a0eec452801e80331af400085bf016e067a00ac391001a157c1ed8547004a000c13e96a102fe039c01e8036802313e4012400d800a00c4000809906de001401883910002026401286bb063e14e48c3862d0c6200341ed84f508dd003600280250166009a001c005004a000400680990006004414593af00620052001c005001a000404c8259000600641b790c106ed0066002840f001a000404c825903320f640e286831ba23ef403e82c4800700140068001013200c40014011800a0e046f180108007000c24880158cf614e2008c0050002003404c801106de43041db838d03ed00460068030801f0014012842f000214cc0079497042e0bb435f400f8a6600942178001118e44d431c8150801b0144012800d0022003c29990a523a213b2008c00f001a0094000806f090201c41908051085e0d14463400f800a00341c0802500020f5c217800f00e20504102400f80020f5c1ec840f004a003400c842f002a001a006c001001e0f642078025002200741c0800d138620d200ac0050702525c45381a522660e5c171801503fe0a2c06b400f800a009400d96e7003a0044006801900020134024804f038a003c0c79497114e02440898044801f001401280010022007400c8049009e002c28583812926010c00081c5004a002c12c86150082003a027c019081e484c91884fa809b009400d96e7003a0bac8d18151009a103c16e9400809b001400d80252dce054438082eb003a0044006850b0002096400581c5047e050c36186c7009a44d416f82d721ae013c8aa81f511b1013e002819f1e4212cc04989be809b001400c8381004a0004a4b81a522660e8428394f2809316f44634043834a44cca79401d800a142c000801907ae0eec0d3870504ee3b72008c025085e0142007c00104b20064765804b030a007403b8df2801b006c1c88005004a0144126804300365b9c1c0800103320034463834507b2050420790aa801b001400d800309ba0094028824d001e003400c8001292e087c33185070c920cbca8a90f5021e118400889ae80870014012801b2dce000c285800104b200649cf805500860f5c1dd870504724fe402485bf05161c22021c005070209340a082e480370014285800104b20064012804f00a6009c29c8225085e1af435d8055008655fc026824d00e655f4ac5801a80870014acf804308da0192026c005004a00640298027085e013c11286bb00aa1af429c800104b255fc02c81f303664414004804c80b3000412c80250be205bc0ad8291001637ac00d4055800a0004a4b88a70a2244cc0f94053800a) (q (ReplayFast.packedGroup 5 0x35fa007c017001e006400b94230602308406880af17b5006600b8003227632ba004c003002e131c0048019003a17e4657401d802e0c048468aea8033005c007c4c70bf232ca004c003002e00240078d7f146231c400c801b862a34f200cc003002e00046bf92a900765a8427c8c7301be20cc688400f8006005c00280090172062442b90810cca31b4145800f1a7210248e2908f1b964f4c894910310b25382007c017061e003a004c003002e2ce459e86690032002418a8b148013000c00b80011672131c2d9848d00122af416496a118e62c1a00cc003000a19fc06c82371c25005e001800513fe27cc00b80190e3e015c5018197015a19a42d489a313ae0ffc8b489608033000400280190a8e006a00cc003000a005c4f989ff003a015c5018669003205147a2401d800a006e4fd8003000a005c01c825913fe015c50189f7015a23844eb4019800206642b74017800a27a4001800513e627fc1b98a02802b5314116401180061752007c003182500362ba9423189500260888bda800300142858003000a00244ff80010e42280a000c00507b600040bf800913fe5d544d14001800a0024000818307b6053c75e40098002060c1ed8009030a003420f8baf005a3d32006c001001a3d2c40c8183001206141ed88b7175d0036004854d1e810026002800100720f6c75e949727ca000401c80088003003c002801113d2003400089ff0e52109c00a878710a64ada00ac0050022003400089ff084e0f6c104817f00c100460088109001a000469c8005001a0004008852901c640ec2d982c31ac10046006800103cd00360018005002a003c28583db001a069c382801102c2023c00b4011800a0034007850b003a51e42b089e0801b0014007850b001a004400e93a910a61e1c00288ab154604244be4011801e0034008878710a6079c9d44011aa1e003a006c005001a0f6c37a80110a660ea4888832d074a10bc2f04011800a003c213801902fe006c10680110f0a1a143a8863d0252007c9518d60803f003c39490b71a39006e00c817f001e006c6fb801d800a003c07181288037001400780e322d1004600a801b0e2a004472c8005002a142c2a48e5c80230054008401b802a397a00cc0050a161bd400a800d07b6006400e869f0ace0f1400d85551cd9007690381c4803700141ed869f0ace0f147274019800a00342858eb70dea09da00ac005001a0f6c08391052b3e525c00a801b05b60b7c16a8deb000600640c79207019203c200dc005002a00341ed94970752000c00cc005002a0f6ca4b80df001e0034285950f0f0e214c00b80191546113c21d95eb1dc1006600784270e52) (ReplayFast.packedGroup 4 0x12001c00281eb000a007c001842d000e00cc38f80151462233c95480210016000470a4005800e007c00184e501be13ac01984c70012004c0068405003a0764008802118e6003a001c0070066000c0048bb3157a008c20280168007001c00c8005003e060c45587850ea2000c951803280070024001801b080a1a1c009401b8012001c00f8003000a060c45587810eea006c01940098702002200fc01f000d0026003871f0011005e00d925d002d000e00185b2802f0b4c00b40238006206a010c0030acd007e00181e6800b0014285401da6b6005a000c0050002506200dd235002d00660718016802b02e400b4013800635fa007c00318d900360018b388017000c34f400980020e2a003c0070006005c6b0831317f5001e00b800704b200e42108013002e002459e8d3d05862eca004c01700060024ad18b15031234e2004c017062a005c0018b3905862eba003c01700060064004800f000e065c2ba800d0e6e19fc184872f1eb9001e0018009001e06bc00387371e99001e0018001000a0e040a084f30982102c21584432a2e00fc3c883ef069e42148418f6702f2002c19881fb0a4e5454a498015071e001a00cc003002e00240078019032e102c215803b0891006600180170036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35237 : (runProg 6 (evenMask 217) (s35237,get4 s35237 0) p35237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h80 h84 h88 h102 h103 h104 h107 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s35237 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R (R Z7800 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z724,(R Z4899 u126 126),Z724,Z724⟩,⟨(R u29 Z1508 29),(R Z5399 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z165,(R (R Z4109 u60 60) u124 124),Z165,Z165⟩,⟨(R u24 Z1008 24),(R (R Z5009 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1801,Z5532,Z1801,Z1801⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7180 u40 40) u104 104),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z347,(R (R Z4458 u60 60) u124 124),Z347,Z347⟩,⟨(R u24 Z1211 24),Z5131,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2116 109),(R Z5687 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z7404 u16 16) u80 80),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z516,Z4751,Z516,Z516⟩,⟨Z1380,Z5248,Z1380,Z1380⟩,⟨(R (R Z2291 u107 107) u124 124),(R (R Z6723 u40 40) u104 104),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3462,Z7546,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4924,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5428 u60 60) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2579 49),Z6987,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4180 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1107 24),(R Z5049 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1838,(R Z5570 u126 126),Z1838,Z1838⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7249 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4556 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1255 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R Z5732 u107 107),Z2165,Z2165⟩,⟨(R u63 Z3266 63),(R (R Z7439 u16 16) u80 80),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z550,Z4773,Z550,Z550⟩,⟨Z1406,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2333 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3564,(R (R Z7611 u40 40) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),Z4954,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1645,(R Z5455 u102 102),Z1645,Z1645⟩,⟨Z2647,Z7020,Z2647,Z2647⟩⟩,⟨⟨Z267,(R (R Z4243 u60 60) u124 124),Z267,Z267⟩,⟨Z1146,(R Z5073 u84 84),Z1146,Z1146⟩,⟨Z1868,Z5604,Z1868,Z1868⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7301 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z465,(R (R Z4615 u102 102) u126 126),Z465,Z465⟩,⟨Z1322,(R Z5194 u84 84),Z1322,Z1322⟩,⟨Z2188,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2188,Z2188⟩,⟨Z3319,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z581,(R Z4811 u126 126),Z581,Z581⟩,⟨Z1427,(R Z5323 u84 84),Z1427,Z1427⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),Z6805,(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩,⟨Z3620,(R (R Z7711 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z4986,Z992,Z992⟩,⟨Z1723,(R Z5495 u107 107),Z1723,Z1723⟩,⟨(R u113 Z2726 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,(R Z4336 u102 102),Z308,Z308⟩,⟨Z1194,Z5103,Z1194,Z1194⟩,⟨Z1949,(R Z5648 u126 126),Z1949,Z1949⟩,⟨Z2964,Z7351,Z2964,Z2964⟩⟩,⟨⟨Z497,(R Z4716 u126 126),Z497,Z497⟩,⟨Z1351,Z5217,Z1351,Z1351⟩,⟨Z2243,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2243,Z2243⟩,⟨Z3370,(R (R Z7487 u16 16) u80 80),Z3370,Z3370⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4846 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5357 u84 84) u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2509 113),(R (R Z6848 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,Z7757,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R (R Z7805 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4906,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),(R (R (R (R Z5405 u60 60) u84 84) u107 107) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),Z6930,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,(R Z4116 u126 126),Z178,Z178⟩,⟨(R u29 Z1056 29),(R Z5024 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1815 u107 107),Z5537,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2796 63),(R (R Z7191 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4498,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1215 24),(R Z5136 u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2138,(R (R (R Z5695 u60 60) u107 107) u124 124),Z2138,Z2138⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z7410 u16 16) u80 80),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z525,Z4755,Z525,Z525⟩,⟨Z1384,(R Z5256 u126 126),Z1384,Z1384⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6740 u40 40) u104 104),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3467,Z7556,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4934 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5434 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),Z6996,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,(R Z5057 u84 84),Z1120,Z1120⟩,⟨Z1847,Z5577,Z1847,Z1847⟩,⟨(R u24 Z2847 24),(R (R Z7269 u40 40) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z420 1),Z4576,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1286 93),Z5174,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R Z5736 u126 126),Z2174,Z2174⟩,⟨(R u63 Z3273 63),(R (R Z7444 u16 16) u80 80),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u107 107),(R Z4787 u84 84),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1410,(R (R (R Z5300 u60 60) u107 107) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2337 45),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3574,Z7628,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4962,Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),Z5460,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2666,Z7059,Z2666,Z2666⟩⟩,⟨⟨Z281,(R Z4248 u126 126),Z281,Z281⟩,⟨(R u24 Z1151 24),(R Z5077 u84 84),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z1880 45),(R (R Z5619 u102 102) u107 107),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2895 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,(R (R Z4663 u60 60) u124 124),Z475,Z475⟩,⟨Z1329,(R (R Z5199 u84 84) u102 102),Z1329,Z1329⟩,⟨Z2197,(R (R Z5783 u60 60) u124 124),Z2197,Z2197⟩,⟨Z3327,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z590 u16 16),Z4822,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,(R Z5329 u84 84),Z1442,Z1442⟩,⟨(R Z2482 u104 104),Z6814,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3642,Z7730,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z996 24),Z4991,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1736,(R (R Z5500 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2748,(R (R Z7137 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4358 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1198 u88 88),Z5111,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1996 39),Z5656,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2992,(R (R Z7372 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z501,Z4733,Z501,Z501⟩,⟨Z1356,Z5224,Z1356,Z1356⟩,⟨Z2249,(R (R Z5844 u60 60) u124 124),Z2249,Z2249⟩,⟨Z3417,Z7496,Z3417,Z3417⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4856 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5364 u84 84) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3708,(R (R Z7772 u40 40) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7813 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z4912 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5410 u84 84) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4136,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1082 93),Z5037,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,(R Z5542 u102 102),Z1821,Z1821⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7195 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4516,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1219 24),Z5143,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2151,(R (R (R Z5705 u60 60) u124 124) u126 126),Z2151,Z2151⟩,⟨(R Z3182 u61 61),(R (R Z7417 u16 16) u80 80),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z531,Z4764,Z531,Z531⟩,⟨Z1390,Z5264,Z1390,Z1390⟩,⟨(R u109 Z2318 109),(R (R Z6756 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3496,Z7582,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z4940 u84 84),Z906,Z906⟩,⟨(R u93 Z1591 93),Z5439,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),Z7003,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z4207,Z255,Z255⟩,⟨Z1138,Z5062,Z1138,Z1138⟩,⟨Z1854,(R Z5582 u126 126),Z1854,Z1854⟩,⟨(R u24 Z2855 24),Z7287,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4583 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R Z5179 u107 107),Z1304,Z1304⟩,⟨Z2178,(R (R Z5741 u107 107) u126 126),Z2178,Z2178⟩,⟨Z3280,(R (R Z7450 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨Z567,Z4799,Z567,Z567⟩,⟨Z1414,(R Z5308 u126 126),Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3591,Z7698,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z981,Z4968,Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5474 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7066,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z290,(R (R Z4280 u84 84) u102 102),Z290,Z290⟩,⟨(R u24 Z1158 24),(R Z5083 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1930,(R (R Z5623 u102 102) u126 126),Z1930,Z1930⟩,⟨(R u113 Z2928 113),Z7315,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,(R (R (R Z4682 u60 60) u107 107) u124 124),Z483,Z483⟩,⟨Z1337,(R Z5204 u84 84),Z1337,Z1337⟩,⟨Z2204,(R Z5797 u102 102),Z2204,Z2204⟩,⟨Z3335,(R (R Z7470 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z595,Z4827,Z595,Z595⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5336 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6831 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3671,(R (R Z7741 u40 40) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1000 24),Z4998,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1760 u102 102),(R (R (R Z5506 u60 60) u124 124) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2754,(R (R Z7145 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z321,Z4395,Z321,Z321⟩,⟨(R u24 Z1203 24),(R Z5118 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z5660 u60 60) u124 124),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R Z2997 u126 126),Z7377,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z505,Z4737,Z505,Z505⟩,⟨Z1360,Z5231,Z1360,Z1360⟩,⟨Z2257,(R (R (R Z5854 u60 60) u107 107) u124 124),Z2257,Z2257⟩,⟨Z3434,Z7500,Z3434,Z3434⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4872 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1500,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R (R Z6861 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3718,Z7785,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,Z7831,(R u65 Z30 65)⟩,⟨Z830,(R (R Z4918 u60 60) u124 124),Z830,Z830⟩,⟨(R u29 Z1556 29),Z5420,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6949,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4163,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1096 24),(R (R (R Z5044 u60 60) u107 107) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1828,(R (R Z5557 u102 102) u126 126),Z1828,Z1828⟩,⟨Z2820,Z7206,Z2820,Z2820⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4543 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1224 24),(R (R Z5154 u60 60) u124 124),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2158,(R (R Z5719 u102 102) u107 107),Z2158,Z2158⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩,⟨⟨Z541,Z4769,Z541,Z541⟩,⟨Z1395,(R (R Z5274 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2329,(R (R Z6771 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3540,Z7603,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R Z4947 u84 84),Z927,Z927⟩,⟨(R u24 Z1621 24),Z5447,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2615 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,(R Z4220 u102 102),Z262,Z262⟩,⟨(R Z1142 u88 88),Z5068,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1864,(R Z5599 u102 102),Z1864,Z1864⟩,⟨Z2868,(R (R Z7297 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z452 65),(R Z4608 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1315,(R (R Z5187 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2184,(R (R Z5747 u60 60) u124 124),Z2184,Z2184⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7455 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z574,(R Z4804 u102 102),Z574,Z574⟩,⟨Z1419,(R (R Z5318 u84 84) u102 102),Z1419,Z1419⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,⟨Z3614,(R (R Z7707 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z986 u84 84),Z4975,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5488 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨Z1943,(R (R (R Z5640 u60 60) u107 107) u124 124),Z1943,Z1943⟩,⟨Z2946,Z7330,Z2946,Z2946⟩⟩,⟨⟨Z491,(R (R Z4699 u60 60) u124 124),Z491,Z491⟩,⟨Z1346,Z5210,Z1346,Z1346⟩,⟨(R Z2211 u47 47),(R (R (R Z5805 u102 102) u107 107) u126 126),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3351,(R (R Z7478 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4836 u126 126),Z605,Z605⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5345 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2505 49),Z6839,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3679,(R (R Z7745 u40 40) u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,⟨Z1004,Z5005,Z1004,Z1004⟩,⟨(R u39 Z1770 39),(R Z5526 u107 107),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7170,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z332,(R (R Z4411 u60 60) u124 124),Z332,Z332⟩,⟨(R u24 Z1207 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 Z2095 45),(R (R Z5674 u102 102) u107 107),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 Z3016 63),Z7397,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z509,Z4744,Z509,Z509⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨Z2281,(R (R Z5863 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3455,Z7526,Z3455,Z3455⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4887 u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5386 u84 84) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z6879,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3730,Z7796,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R (R Z7801 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z741,(R (R (R Z4901 u60 60) u124 124) u126 126),Z741,Z741⟩,⟨(R u29 Z1509 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),Z6923,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,(R (R Z4110 u60 60) u124 124),Z172,Z172⟩,⟨Z1009,(R Z5010 u126 126),Z1009,Z1009⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5533 u102 102),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7181,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4459 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1212 24),(R Z5132 u107 107),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7405 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z518,(R Z4752 u84 84),Z518,Z518⟩,⟨Z1381,(R Z5249 u102 102),Z1381,Z1381⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z6733 u16 16) u80 80),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3463,Z7547,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4926,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5429 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),Z6992,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4183 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1108 24),(R (R Z5051 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1840 u40 40),(R Z5573 u107 107),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7252,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4564,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1260 29),(R (R Z5163 u102 102) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2166,Z5733,Z2166,Z2166⟩,⟨(R u63 Z3267 63),(R (R Z7440 u16 16) u80 80),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z555,(R (R Z4781 u60 60) u124 124),Z555,Z555⟩,⟨Z1407,(R (R Z5283 u102 102) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2334 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3566,Z7612,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),Z4955,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5457,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2651,Z7028,Z2651,Z2651⟩⟩,⟨⟨Z270,(R (R Z4244 u60 60) u124 124),Z270,Z270⟩,⟨(R Z1147 u88 88),(R Z5074 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5605 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7302 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z466,(R (R Z4616 u102 102) u126 126),Z466,Z466⟩,⟨Z1323,(R Z5195 u84 84),Z1323,Z1323⟩,⟨Z2191,(R (R Z5771 u60 60) u124 124),Z2191,Z2191⟩,⟨Z3320,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z585,Z4814,Z585,Z585⟩,⟨Z1430,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1430,Z1430⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R Z6810 u40 40) u104 104),(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩,⟨Z3633,Z7716,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4038 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z4987,Z993,Z993⟩,⟨Z1724,(R (R (R Z5496 u60 60) u107 107) u124 124),Z1724,Z1724⟩,⟨(R Z2731 u125 125),(R (R Z7081 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u39 Z309 39),Z4344,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1195 u88 88),(R Z5106 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1989 39),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2965,(R (R Z7354 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z498,(R (R (R Z4722 u60 60) u124 124) u126 126),Z498,Z498⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨Z2244,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z2244,Z2244⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨(R Z613 u80 80),(R Z4847 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5358 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3703,Z7763,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R (R Z7806 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4907,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1529 93),(R (R (R Z5406 u84 84) u107 107) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z4122,Z180,Z180⟩,⟨(R u93 Z1070 93),(R Z5025 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5538,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u39 Z2797 39),(R (R Z7192 u16 16) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4502 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1216 24),(R Z5139 u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2144,(R (R Z5699 u60 60) u124 124),Z2144,Z2144⟩,⟨Z3169,(R (R Z7412 u16 16) u80 80),Z3169,Z3169⟩⟩,⟨⟨Z528,Z4756,Z528,Z528⟩,⟨Z1385,(R Z5259 u102 102),Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z6748,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,Z7562,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z4935 u126 126),Z883,Z883⟩,⟨(R u93 Z1581 93),Z5436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z6998,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4200,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5058,Z1127,Z1127⟩,⟨Z1848,(R (R Z5578 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u24 Z2849 24),(R (R Z7271 u40 40) u104 104),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4577 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1287 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R Z5738 u107 107),Z2175,Z2175⟩,⟨(R u63 Z3274 63),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z563 u107 107),(R Z4788 u84 84),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨Z1411,(R (R Z5301 u107 107) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2338 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3575,Z7630,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨Z960,(R (R Z4963 u60 60) u124 124),Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5461 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2675 u124 124),(R (R Z7060 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z284,(R Z4256 u84 84),Z284,Z284⟩,⟨(R u24 Z1152 24),(R (R Z5079 u84 84) u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5620 u102 102),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2907 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z476,(R (R Z4664 u60 60) u124 124),Z476,Z476⟩,⟨Z1330,(R Z5201 u84 84),Z1330,Z1330⟩,⟨Z2198,(R Z5784 u126 126),Z2198,Z2198⟩,⟨Z3328,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4823 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R Z5333 u84 84),Z1445,Z1445⟩,⟨(R (R Z2483 u80 80) u104 104),Z6815,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3645,Z7731,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R Z4993 u102 102),Z997,Z997⟩,⟨Z1752,(R Z5501 u126 126),Z1752,Z1752⟩,⟨Z2749,Z7138,Z2749,Z2749⟩⟩,⟨⟨Z317,(R (R Z4359 u60 60) u124 124),Z317,Z317⟩,⟨(R Z1199 u88 88),(R (R Z5112 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z5657 u107 107),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7374 u40 40) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z502,Z4734,Z502,Z502⟩,⟨Z1357,(R Z5226 u102 102),Z1357,Z1357⟩,⟨Z2251,(R (R Z5847 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3424,Z7497,Z3424,Z3424⟩⟩,⟨⟨(R Z617 u80 80),(R Z4857 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5367 u84 84) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3710,(R (R Z7773 u40 40) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R (R Z7815 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4915 u107 107),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1553,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z4152,Z189,Z189⟩,⟨(R u93 Z1083 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R (R Z5548 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u63 Z2805 63),(R (R Z7197 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4520 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1220 24),Z5144,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2152,Z5710,Z2152,Z2152⟩,⟨(R Z3183 u61 61),(R (R Z7419 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z532,(R (R Z4765 u60 60) u124 124),Z532,Z532⟩,⟨Z1391,(R (R Z5265 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2319 109),Z6757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,Z7585,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R Z4943 u84 84) u102 102),Z907,Z907⟩,⟨(R u93 Z1593 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z7007,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z4208,Z256,Z256⟩,⟨Z1139,(R Z5064 u102 102),Z1139,Z1139⟩,⟨Z1858,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1858,Z1858⟩,⟨(R u24 Z2858 24),Z7290,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4584 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5180 u60 60) u107 107) u124 124),Z1307,Z1307⟩,⟨Z2180,Z5743,Z2180,Z2180⟩,⟨Z3310,(R (R Z7452 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨Z1415,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1415,Z1415⟩,⟨(R u109 Z2362 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3594,Z7703,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z983 u84 84),(R Z4970 u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5475 u102 102) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7067,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z294,(R (R Z4289 u84 84) u107 107),Z294,Z294⟩,⟨Z1174,(R Z5084 u84 84),Z1174,Z1174⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u113 Z2934 113),Z7317,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,(R (R (R Z4683 u60 60) u107 107) u124 124),Z486,Z486⟩,⟨Z1343,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1343,Z1343⟩,⟨Z2205,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2205,Z2205⟩,⟨Z3337,(R (R Z7471 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4829 u102 102),Z599,Z599⟩,⟨(R Z1462 u124 124),(R (R (R Z5337 u60 60) u84 84) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6832,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3672,(R (R Z7742 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,⟨(R u24 Z1001 24),(R (R Z4999 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1761 u102 102),(R Z5515 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2757,(R (R Z7150 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z328,Z4406,Z328,Z328⟩,⟨(R u24 Z1204 24),Z5120,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5661 u126 126),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7380,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z506,Z4738,Z506,Z506⟩,⟨Z1363,(R (R Z5232 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2260,(R (R (R Z5857 u60 60) u107 107) u124 124),Z2260,Z2260⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩,⟨⟨(R Z696 u13 13),(R (R (R Z4873 u60 60) u102 102) u124 124),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1501 29),(R (R Z5371 u84 84) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R (R Z6862 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3719,Z7791,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,Z7843,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4919 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5425 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2574,Z6952,Z2574,Z2574⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4177 u60 60) u124 124),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1098 24),(R (R Z5045 u107 107) u126 126),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1832,(R Z5566 u107 107),Z1832,Z1832⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7240 u40 40) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4544 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1226 24),(R Z5158 u102 102),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2159,(R Z5720 u102 102),Z2159,Z2159⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩,⟨⟨Z543,Z4770,Z543,Z543⟩,⟨Z1396,(R Z5278 u102 102),Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z6772,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3545,(R (R Z7605 u40 40) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,(R Z4948 u84 84),Z929,Z929⟩,⟨(R u24 Z1624 24),(R Z5448 u107 107),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2616 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z4234,Z263,Z263⟩,⟨(R Z1143 u88 88),Z5069,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u104 104),Z5601,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2871,(R (R Z7298 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1316,(R Z5188 u126 126),Z1316,Z1316⟩,⟨Z2185,(R Z5748 u126 126),Z2185,Z2185⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7458 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z575,Z4806,Z575,Z575⟩,⟨Z1421,(R Z5320 u84 84),Z1421,Z1421⟩,⟨(R (R Z2456 u40 40) u47 47),Z6801,(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩,⟨Z3615,(R (R Z7708 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z988,(R (R Z4976 u60 60) u124 124),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5489,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4306 u84 84) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1191,(R Z5096 u107 107),Z1191,Z1191⟩,⟨(R Z1945 u40 40),(R (R Z5644 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2952,Z7344,Z2952,Z2952⟩⟩,⟨⟨Z492,(R (R Z4700 u60 60) u124 124),Z492,Z492⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨(R Z2212 u47 47),(R Z5807 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3352,(R (R Z7481 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z606,Z4838,Z606,Z606⟩,⟨(R u29 Z1468 29),(R (R Z5346 u84 84) u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),(R (R Z6840 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,(R (R Z7746 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,Z4095,Z160,Z160⟩,⟨Z1005,(R Z5006 u107 107),Z1005,Z1005⟩,⟨(R u39 Z1782 39),Z5527,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2782 u126 126),Z7172,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z334,(R (R Z4412 u60 60) u124 124),Z334,Z334⟩,⟨(R u24 Z1208 24),(R Z5125 u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u45 Z2096 45),(R Z5675 u102 102),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u63 Z3018 63),(R (R Z7398 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z510,Z4747,Z510,Z510⟩,⟨Z1374,(R (R Z5244 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2283,(R Z5864 u126 126),Z2283,Z2283⟩,⟨Z3456,Z7532,Z3456,Z3456⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R Z4891 u60 60) u107 107) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6881,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,(R (R Z7797 u40 40) u104 104),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R (R Z7803 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4904,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5403 u84 84) u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),(R (R Z6924 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,(R (R Z4111 u60 60) u124 124),Z174,Z174⟩,⟨Z1042,(R Z5022 u102 102),Z1042,Z1042⟩,⟨(R (R Z1813 u103 103) u107 107),Z5535,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2787,(R (R Z7188 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4460 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1213 24),Z5133,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2133 u107 107),(R Z5691 u126 126),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z7406 u16 16) u80 80),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4753,Z519,Z519⟩,⟨Z1382,Z5254,Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z6734,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3464,Z7550,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5431,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),Z6994,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4184 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1111 24),(R Z5052 u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1844 u40 40),(R (R (R Z5574 u60 60) u107 107) u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2840,(R (R Z7257 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z406,(R Z4567 u107 107),Z406,Z406⟩,⟨Z1278,(R Z5172 u107 107),Z1278,Z1278⟩,⟨Z2170,Z5734,Z2170,Z2170⟩,⟨(R u63 Z3268 63),(R (R Z7441 u16 16) u80 80),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z560 u107 107),(R Z4784 u84 84),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1408,(R (R Z5295 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2335 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3569,Z7622,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R Z4957 u102 102),Z934,Z934⟩,⟨(R Z1654 u88 88),(R Z5458 u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2652 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z275,(R Z4246 u126 126),Z275,Z275⟩,⟨Z1148,(R Z5075 u84 84),Z1148,Z1148⟩,⟨(R Z1870 u104 104),(R (R Z5614 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7303 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z471,(R Z4652 u107 107),Z471,Z471⟩,⟨Z1327,(R Z5196 u84 84),Z1327,Z1327⟩,⟨Z2192,(R (R (R Z5776 u60 60) u107 107) u124 124),Z2192,Z2192⟩,⟨Z3323,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z588 u16 16),Z4815,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1437 u60 60),(R (R Z5325 u84 84) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2467,Z6811,Z2467,Z2467⟩,⟨Z3639,Z7718,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4039 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z994 24),(R (R Z4988 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1725,(R (R Z5497 u107 107) u126 126),Z1725,Z1725⟩,⟨Z2734,Z7082,Z2734,Z2734⟩⟩,⟨⟨(R u39 Z310 39),Z4356,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1196 u88 88),Z5108,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1990 39),Z5653,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2970 u60 60),Z7364,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,(R (R (R Z4723 u60 60) u124 124) u126 126),Z499,Z499⟩,⟨Z1354,(R (R Z5219 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2246,(R (R (R Z5840 u60 60) u107 107) u124 124),Z2246,Z2246⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R Z614 u80 80),(R Z4850 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5359 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3706,(R (R Z7769 u40 40) u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R (R Z7808 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z750 u13 13) u47 47),Z4908,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1531 93),(R Z5408 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z4124,Z182,Z182⟩,⟨(R u93 Z1076 93),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,(R (R Z5539 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7193 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z353,(R (R Z4503 u60 60) u124 124),Z353,Z353⟩,⟨(R u24 Z1217 24),Z5141,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2146,(R (R Z5702 u60 60) u124 124),Z2146,Z2146⟩,⟨Z3171,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z3171,Z3171⟩⟩,⟨⟨Z529,Z4757,Z529,Z529⟩,⟨Z1388,(R Z5262 u107 107),Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,Z7564,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z894,(R Z4937 u84 84),Z894,Z894⟩,⟨(R u93 Z1582 93),(R Z5437 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4203,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1128,Z5059,Z1128,Z1128⟩,⟨Z1852,(R Z5579 u126 126),Z1852,Z1852⟩,⟨Z2851,Z7275,Z2851,Z2851⟩⟩,⟨⟨(R Z429 u13 13),(R (R Z4579 u60 60) u124 124),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1292 93),(R Z5176 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R Z5739 u107 107),Z2176,Z2176⟩,⟨Z3278,(R (R Z7446 u16 16) u80 80),Z3278,Z3278⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4790 u84 84) u102 102),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1412,(R (R Z5304 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2339 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3582,(R (R Z7689 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z979,(R Z4964 u126 126),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5462 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7061,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z285,(R Z4258 u84 84),Z285,Z285⟩,⟨(R u24 Z1154 24),(R Z5081 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5621 u102 102),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2921 113),Z7311,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,(R Z4667 u126 126),Z477,Z477⟩,⟨Z1335,(R (R Z5202 u84 84) u107 107),Z1335,Z1335⟩,⟨Z2199,(R (R (R Z5786 u60 60) u124 124) u126 126),Z2199,Z2199⟩,⟨Z3331,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z593,(R Z4824 u126 126),Z593,Z593⟩,⟨Z1451,(R (R Z5334 u84 84) u107 107),Z1451,Z1451⟩,⟨(R Z2484 u80 80),Z6817,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3649,Z7734,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,(R Z4996 u107 107),Z998,Z998⟩,⟨Z1753,(R (R Z5503 u60 60) u124 124),Z1753,Z1753⟩,⟨Z2750,Z7141,Z2750,Z2750⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4360 u60 60) u124 124),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1200,(R Z5113 u126 126),Z1200,Z1200⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z5658,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7375 u40 40) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z503,(R Z4735 u84 84),Z503,Z503⟩,⟨Z1358,(R Z5229 u107 107),Z1358,Z1358⟩,⟨Z2253,(R Z5848 u126 126),Z2253,Z2253⟩,⟨Z3427,Z7498,Z3427,Z3427⟩⟩,⟨⟨Z671,(R (R Z4865 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1493 93),(R Z5368 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3715,(R (R Z7774 u40 40) u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,Z7821,(R u65 Z28 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4916,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5413 u84 84) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4155 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1091,(R Z5040 u126 126),Z1091,Z1091⟩,⟨Z1826,(R Z5552 u102 102),Z1826,Z1826⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7199 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4532 u107 107),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1221 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2156,(R (R Z5714 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u63 Z3216 63),(R (R Z7422 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z536,(R Z4766 u126 126),Z536,Z536⟩,⟨Z1392,(R Z5266 u126 126),Z1392,Z1392⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3505,(R (R Z7589 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z4945 u84 84),Z908,Z908⟩,⟨Z1606,(R Z5441 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z4215,Z257,Z257⟩,⟨Z1140,Z5066,Z1140,Z1140⟩,⟨Z1859,Z5593,Z1859,Z1859⟩,⟨(R Z2861 u40 40),(R (R Z7293 u16 16) u80 80),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4602 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,(R (R Z5181 u107 107) u126 126),Z1310,Z1310⟩,⟨Z2182,(R (R Z5744 u60 60) u124 124),Z2182,Z2182⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z569,Z4801,Z569,Z569⟩,⟨Z1416,(R Z5313 u84 84),Z1416,Z1416⟩,⟨(R u109 Z2412 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R (R Z7705 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u84 84),(R Z4973 u107 107),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5476 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4298 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1186,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1186,Z1186⟩,⟨Z1934,(R (R Z5635 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2939 113),Z7318,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,(R (R (R Z4684 u60 60) u107 107) u124 124),Z488,Z488⟩,⟨Z1344,(R (R Z5206 u84 84) u126 126),Z1344,Z1344⟩,⟨Z2209,(R (R Z5800 u102 102) u126 126),Z2209,Z2209⟩,⟨Z3339,(R (R Z7472 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z600,Z4831,Z600,Z600⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5338 u84 84) u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2497 49),Z6836,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3675,(R (R Z7743 u40 40) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,⟨(R u24 Z1002 24),(R Z5000 u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1762,Z5516,Z1762,Z1762⟩,⟨Z2764,Z7156,Z2764,Z2764⟩⟩,⟨⟨Z329,(R (R Z4409 u60 60) u124 124),Z329,Z329⟩,⟨(R u24 Z1205 24),Z5122,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2083,(R Z5666 u107 107),Z2083,Z2083⟩,⟨Z2999,Z7386,Z2999,Z2999⟩⟩,⟨⟨Z507,Z4740,Z507,Z507⟩,⟨Z1364,Z5236,Z1364,Z1364⟩,⟨(R Z2267 u60 60),(R (R Z5858 u107 107) u126 126),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3452,Z7517,Z3452,Z3452⟩⟩,⟨⟨Z714,(R (R Z4874 u102 102) u126 126),Z714,Z714⟩,⟨(R u29 Z1502 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),Z6863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3722,Z7792,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3793,Z7849,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4921 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6954,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4178 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1099 24),Z5047,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1833,Z5567,Z1833,Z1833⟩,⟨(R Z2835 u127 127),Z7241,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4548 u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1227 24),(R (R Z5159 u102 102) u107 107),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2161,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2161,Z2161⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7437 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z544,Z4771,Z544,Z544⟩,⟨Z1400,(R (R Z5279 u102 102) u107 107),Z1400,Z1400⟩,⟨(R u45 Z2331 45),Z6777,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3546,(R (R Z7606 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z930 u84 84),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1629 u16 16),(R (R Z5451 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2617 113),Z7016,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z264,(R (R Z4241 u60 60) u124 124),Z264,Z264⟩,⟨(R Z1144 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1866 u104 104),(R Z5602 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2877,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z459,(R (R (R Z4611 u60 60) u102 102) u124 124),Z459,Z459⟩,⟨Z1317,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1317,Z1317⟩,⟨Z2186,(R (R (R Z5750 u60 60) u124 124) u126 126),Z2186,Z2186⟩,⟨Z3317,(R (R Z7459 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z579,Z4809,Z579,Z579⟩,⟨Z1424,(R (R Z5321 u84 84) u107 107),Z1424,Z1424⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6802,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3618,(R (R Z7709 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3986 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z990 24),(R Z4977 u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4308 u84 84) u126 126),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1192,(R (R Z5099 u60 60) u124 124),Z1192,Z1192⟩,⟨(R Z1946 u40 40),(R Z5645 u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2953,(R (R Z7345 u40 40) u104 104),Z2953,Z2953⟩⟩,⟨⟨Z495,(R (R Z4711 u60 60) u124 124),Z495,Z495⟩,⟨Z1348,(R Z5213 u102 102),Z1348,Z1348⟩,⟨(R Z2215 u47 47),(R (R (R Z5808 u60 60) u102 102) u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3357,(R (R Z7482 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z607,Z4842,Z607,Z607⟩,⟨(R u29 Z1473 29),(R Z5347 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z6841,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,Z7748,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z161,(R Z4100 u107 107),Z161,Z161⟩,⟨(R u24 Z1006 24),Z5007,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u39 Z1783 39),(R (R Z5529 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2783 u102 102),(R (R Z7173 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z340,(R Z4416 u126 126),Z340,Z340⟩,⟨(R u24 Z1209 24),Z5127,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2107,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2107,Z2107⟩,⟨Z3019,(R (R Z7400 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z511,(R (R Z4748 u60 60) u124 124),Z511,Z511⟩,⟨Z1376,(R Z5245 u126 126),Z1376,Z1376⟩,⟨Z2286,(R (R (R Z5866 u60 60) u124 124) u126 126),Z2286,Z2286⟩,⟨Z3458,Z7533,Z3458,Z3458⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4895 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5388 u84 84) u102 102) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3735,(R (R Z7798 u40 40) u104 104),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z7804 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4905 u84 84),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1527 93),(R (R Z5404 u84 84) u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z6925,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,(R (R Z4112 u60 60) u124 124),Z176,Z176⟩,⟨(R u29 Z1044 29),(R (R Z5023 u102 102) u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),(R Z5536 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u63 (R u39 Z2795 39) 63),(R (R Z7189 u16 16) u80 80),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R Z350 u103 103),Z4475,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1214 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2136,(R Z5694 u107 107),Z2136,Z2136⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z7408 u16 16) u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z522,Z4754,Z522,Z522⟩,⟨Z1383,(R (R Z5255 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,Z7552,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4933,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5432,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2589 49),Z6995,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1114,Z1114⟩,⟨Z1846,(R (R Z5575 u107 107) u126 126),Z1846,Z1846⟩,⟨(R u24 Z2844 24),(R (R Z7267 u40 40) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4568 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5173,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R (R Z5735 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u63 Z3272 63),(R (R Z7443 u16 16) u80 80),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z561 u107 107),(R Z4785 u84 84),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨Z1409,(R Z5299 u107 107),Z1409,Z1409⟩,⟨(R u45 Z2336 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R Z4960 u107 107),Z941,Z941⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,Z7054,Z2660,Z2660⟩⟩,⟨⟨Z276,(R Z4247 u126 126),Z276,Z276⟩,⟨(R u24 Z1149 24),(R Z5076 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5618 u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7304 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z472,(R (R Z4662 u60 60) u124 124),Z472,Z472⟩,⟨Z1328,(R Z5197 u84 84),Z1328,Z1328⟩,⟨Z2193,(R (R Z5780 u60 60) u124 124),Z2193,Z2193⟩,⟨Z3325,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z589,Z4819,Z589,Z589⟩,⟨Z1440,(R Z5327 u84 84),Z1440,Z1440⟩,⟨Z2473,Z6813,Z2473,Z2473⟩,⟨Z3641,Z7726,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4040 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z995 24),(R Z4989 u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨Z2742,(R (R Z7120 u40 40) u104 104),Z2742,Z2742⟩⟩,⟨⟨Z314,(R (R Z4357 u60 60) u124 124),Z314,Z314⟩,⟨(R Z1197 u88 88),(R Z5109 u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1993 39),(R Z5654 u102 102),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2982,(R (R Z7370 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z500,(R (R (R Z4724 u60 60) u124 124) u126 126),Z500,Z500⟩,⟨Z1355,(R Z5220 u126 126),Z1355,Z1355⟩,⟨Z2247,(R (R Z5841 u107 107) u126 126),Z2247,Z2247⟩,⟨Z3403,Z7495,Z3403,Z3403⟩⟩,⟨⟨Z615,Z4855,Z615,Z615⟩,⟨(R u93 Z1486 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3707,(R (R Z7770 u40 40) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R (R Z7809 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z767,Z4910,Z767,Z767⟩,⟨(R u93 Z1532 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z4131,Z185,Z185⟩,⟨(R u93 Z1077 93),(R (R Z5027 u102 102) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,(R Z5540 u126 126),Z1820,Z1820⟩,⟨(R u63 Z2802 63),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z354,(R (R Z4504 u60 60) u124 124),Z354,Z354⟩,⟨(R u24 Z1218 24),(R Z5142 u107 107),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2150,(R Z5703 u126 126),Z2150,Z2150⟩,⟨(R Z3181 u61 61),(R (R Z7416 u16 16) u80 80),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z530,Z4761,Z530,Z530⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨(R u109 Z2315 109),Z6753,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,(R (R Z7580 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3850,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R Z4939 u84 84),Z905,Z905⟩,⟨(R u93 Z1590 93),Z5438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),Z7002,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1131,Z5061,Z1131,Z1131⟩,⟨Z1853,(R (R Z5581 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u24 Z2853 24),Z7286,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4580 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R Z5178 u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,(R (R (R Z5740 u60 60) u107 107) u124 124),Z2177,Z2177⟩,⟨Z3279,(R (R Z7447 u16 16) u80 80),Z3279,Z3279⟩⟩,⟨⟨Z565,(R (R (R Z4796 u60 60) u84 84) u124 124),Z565,Z565⟩,⟨Z1413,(R (R Z5307 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3589,(R (R Z7697 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z4967,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7064,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z287,(R Z4276 u84 84),Z287,Z287⟩,⟨(R u24 Z1155 24),(R (R Z5082 u84 84) u107 107),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2927 113),Z7313,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R Z4676 u107 107),Z478,Z478⟩,⟨Z1336,(R Z5203 u84 84),Z1336,Z1336⟩,⟨Z2203,(R (R Z5796 u102 102) u107 107),Z2203,Z2203⟩,⟨Z3333,(R (R Z7468 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z594,Z4826,Z594,Z594⟩,⟨(R Z1460 u84 84),(R Z5335 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6830,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3652,Z7735,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z4997,Z999,Z999⟩,⟨(R Z1759 u102 102),(R Z5504 u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2751,Z7143,Z2751,Z2751⟩⟩,⟨⟨(R u39 Z320 39),(R Z4364 u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u24 Z1202 24),Z5116,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z5659,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7376 u40 40) u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z504,Z4736,Z504,Z504⟩,⟨Z1359,Z5230,Z1359,Z1359⟩,⟨Z2255,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2255,Z2255⟩,⟨Z3433,Z7499,Z3433,Z3433⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4869 u102 102),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5369 u84 84),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2516 113),(R (R Z6860 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3716,Z7776,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,Z7830,(R u65 Z29 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4917,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5415 u60 60) u84 84) u124 124) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4156 u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R Z5043 u107 107),Z1095,Z1095⟩,⟨Z1827,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1827,Z1827⟩,⟨Z2817,(R (R Z7201 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z380,(R (R Z4542 u60 60) u124 124),Z380,Z380⟩,⟨(R u24 Z1223 24),(R Z5146 u126 126),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2157,(R Z5718 u102 102),Z2157,Z2157⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R Z7434 u16 16) u80 80),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z539,(R Z4768 u84 84),Z539,Z539⟩,⟨Z1394,(R Z5271 u107 107),Z1394,Z1394⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6768,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3531,(R (R Z7597 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z4946 u84 84) u107 107),Z926,Z926⟩,⟨(R u24 Z1611 24),Z5443,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2614 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z4216,Z261,Z261⟩,⟨Z1141,(R Z5067 u107 107),Z1141,Z1141⟩,⟨Z1860,(R (R Z5595 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2867,(R (R Z7296 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),(R Z4604 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,(R (R Z5184 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2183,(R Z5745 u126 126),Z2183,Z2183⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7454 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z573,Z4802,Z573,Z573⟩,⟨Z1418,(R Z5316 u84 84),Z1418,Z1418⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6797,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3613,(R (R Z7706 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3963 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z985 u84 84),Z4974,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,(R (R Z5086 u84 84) u126 126),Z1187,Z1187⟩,⟨Z1941,(R Z5639 u107 107),Z1941,Z1941⟩,⟨(R Z2942 u125 125),(R (R Z7324 u40 40) u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z489,(R (R Z4698 u60 60) u124 124),Z489,Z489⟩,⟨Z1345,Z5209,Z1345,Z1345⟩,⟨(R Z2210 u47 47),(R (R (R (R Z5804 u60 60) u102 102) u107 107) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3341,(R (R Z7473 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z601,(R (R Z4835 u60 60) u124 124),Z601,Z601⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5340 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u49 Z2502 49),Z6837,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3677,(R (R Z7744 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,⟨Z1003,(R Z5003 u102 102),Z1003,Z1003⟩,⟨(R Z1763 u102 102),(R (R Z5518 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2773,Z7167,Z2773,Z2773⟩⟩,⟨⟨Z331,(R (R Z4410 u60 60) u124 124),Z331,Z331⟩,⟨(R u24 Z1206 24),Z5123,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2084 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3011 63),Z7395,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z508,(R Z4742 u102 102),Z508,Z508⟩,⟨Z1368,(R Z5238 u102 102),Z1368,Z1368⟩,⟨Z2279,(R (R (R (R Z5860 u60 60) u107 107) u124 124) u126 126),Z2279,Z2279⟩,⟨Z3454,Z7525,Z3454,Z3454⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4886 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5385 u84 84) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),Z6873,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3724,Z7794,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3794,Z7851,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4923,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5427,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z218 u13 13),(R (R Z4179 u60 60) u124 124),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u24 Z1106 24),(R (R Z5048 u60 60) u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1834,(R (R Z5569 u60 60) u124 124),Z1834,Z1834⟩,⟨(R (R Z2837 u103 103) u127 127),Z7245,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4555 u102 102),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1254,(R Z5160 u102 102),Z1254,Z1254⟩,⟨Z2164,(R (R Z5723 u102 102) u126 126),Z2164,Z2164⟩,⟨Z3264,(R (R Z7438 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z546,Z4772,Z546,Z546⟩,⟨Z1403,(R Z5281 u102 102),Z1403,Z1403⟩,⟨(R u45 Z2332 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3555,(R (R Z7610 u40 40) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z931 u84 84),(R (R Z4950 u84 84) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1639,(R Z5452 u126 126),Z1639,Z1639⟩,⟨Z2626,Z7017,Z2626,Z2626⟩⟩,⟨⟨Z265,(R (R Z4242 u60 60) u124 124),Z265,Z265⟩,⟨(R Z1145 u88 88),(R Z5071 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1867 u104 104),Z5603,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2888 u88 88),(R (R Z7300 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z462,(R (R (R Z4612 u60 60) u102 102) u124 124),Z462,Z462⟩,⟨Z1321,(R Z5193 u84 84),Z1321,Z1321⟩,⟨Z2187,(R Z5757 u102 102),Z2187,Z2187⟩,⟨Z3318,(R (R Z7460 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z580,(R (R Z4810 u60 60) u124 124),Z580,Z580⟩,⟨Z1425,(R Z5322 u84 84),Z1425,Z1425⟩,⟨(R (R Z2458 u16 16) u47 47),Z6803,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,⟨Z3619,(R (R Z7710 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z4980,Z991,Z991⟩,⟨Z1712,(R Z5492 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2720 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4332,Z300,Z300⟩,⟨Z1193,(R Z5100 u126 126),Z1193,Z1193⟩,⟨(R Z1948 u40 40),(R (R Z5647 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2963,Z7346,Z2963,Z2963⟩⟩,⟨⟨Z496,(R (R Z4712 u60 60) u124 124),Z496,Z496⟩,⟨Z1349,(R Z5216 u107 107),Z1349,Z1349⟩,⟨Z2242,(R (R Z5809 u102 102) u126 126),Z2242,Z2242⟩,⟨Z3366,(R (R Z7485 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z611,Z4845,Z611,Z611⟩,⟨(R u29 Z1477 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6842,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,Z7752,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z164,Z4104,Z164,Z164⟩,⟨(R u24 Z1007 24),Z5008,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,(R Z5530 u126 126),Z1789,Z1789⟩,⟨(R (R Z2784 u102 102) u126 126),Z7177,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z343,Z4431,Z343,Z343⟩,⟨(R u24 Z1210 24),(R Z5129 u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2115 109),(R (R Z5678 u102 102) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3023 u60 60),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,(R Z4749 u126 126),Z512,Z512⟩,⟨Z1377,Z5247,Z1377,Z1377⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R (R Z5869 u60 60) u124 124) u126 126),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3460,Z7537,Z3460,Z3460⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4898 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1507 29),(R Z5398 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R (R Z6909 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3737,(R (R Z7799 u40 40) u104 104),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35237 ok35237)
