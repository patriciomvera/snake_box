import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 17181474884) (lf 57349)) (node (lf 122608365592727) (lf 819750793317302288) (lf 122608365592727) (lf 122608365592727)) (node (lf 1663171) (lf 810743598894448686) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 140754334285892) (lf 7449927719) (lf 7449927719))) (node (node (lf 13355835527) (lf 819744752580083736) (lf 8707755005684329529380) (lf 13355835527)) (node (lf 11611234443) (lf 7822203197156533583896) (lf 11611234443) (lf 11611234443)) (node (lf 1486246156182241290) (lf 8265105215404137693238) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16309182643) (lf 8560226073697495678984) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 11544059948) (lf 140753461166136) (lf 44531361898509)) (node (lf 31339638579221) (lf 7822230220953321111580) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 137998239465486) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 1153051256509267982) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 963880277192015939) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 7822320294045380313118) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 16375832692) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 1153029266813255702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3219847) (lf 15570108504) (lf 1204359)) (node (lf 10773132750418740527108) (lf 100064014286864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736542807803314182) (lf 8265042160611307880494) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274569) (lf 138004682096728) (lf 7047274569) (lf 7047274569))) (node (node (lf 110511187370119) (lf 89620399243288) (lf 140749300875302) (lf 110511187370119)) (node (lf 130304812916909) (lf 7379562404179991855128) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062970472298741900) (lf 116561655005256) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2023543) (lf 9395961868) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 1153055658985029712) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 7822320292945868685340) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106505241) (lf 1130517865612050452) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522833) (lf 135249863294996) (lf 3522833) (lf 3522833))) (node (node (lf 7896026205551422750854) (lf 963886879429279828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499757) (lf 7084333445201925619756) (lf 499757) (lf 499757)) (node (lf 843877) (lf 137999715860516) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 114360215797796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 98966985793588) (lf 135255903092846) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 116556688949264) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 819754096684089396) (lf 57729796874311) (lf 57729796874311)) (node (lf 893035) (lf 140754334679156) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 963859940924637212) (lf 17181311032) (lf 1155085)) (node (lf 11142328842320922066958) (lf 6346391615862070296604) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 1130484879457419272) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 9076536751577721241612) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339658901) (lf 107214464335924) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 94568603549726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 137998776336406) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 1153055654958497812) (lf 3440927) (lf 3440927))) (node (node (lf 10330573028832560971784) (lf 10200743952) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341879) (lf 100067101294636) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1130534359494672422) (lf 1925283) (lf 1925283)) (node (lf 3359063) (lf 130853024677926) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006706695) (lf 116553869975568) (lf 882795691481956388) (lf 1006706695)) (node (lf 15637815463) (lf 86871619387416) (lf 15637815463) (lf 15637815463)) (node (lf 99135754527527676485861384) (lf 1008905281033994292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040935598) (lf 9127526408) (lf 16040935598) (lf 16040935598))) (node (node (lf 774704907278172292) (lf 10603749406) (lf 129754184122456) (lf 774704907278172292)) (node (lf 11879702701) (lf 7822194192156302082076) (lf 11879702701) (lf 11879702701)) (node (lf 990909030104334484) (lf 140747891343368) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884026638398) (lf 9530179598) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 17044108140563) (lf 12885426211) (lf 17044108140563) (lf 17044108140563)) (node (lf 1405158271937314840) (lf 98966650126366) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6241820701) (lf 13153894427) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 738672808166719510) (lf 3309867) (lf 3309867))) (node (node (lf 10478164998020038606868) (lf 810734797835190288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028280) (lf 116559775957036) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 138001863180344) (lf 15638241477) (lf 15638241477)) (node (lf 3440993) (lf 13959299128) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 129755660517446) (lf 155655)) (node (lf 999903581552459918) (lf 954858784151683088) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940559313576148996) (lf 7822239238048180518958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118569510) (lf 1130533262130511942) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1122313) (lf 864774695835664408) (lf 1044925280483475492) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513099) (lf 7896107289032050409536) (lf 15906513099) (lf 15906513099)) (node (lf 7852679221) (lf 140746615881736) (lf 7852679221) (lf 7852679221))) (node (node (lf 10035389073414974177288) (lf 963877534184423468) (lf 1153055658179723332) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 1130485979774369812) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 14228414548) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 116558836432926) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 16846340214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 8781541974282720559126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3441021) (lf 16509747288) (lf 1335435)) (node (lf 12148121765) (lf 1008911876090232848) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044231) (lf 11677974574) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908967) (lf 17181925464) (lf 1908967) (lf 1908967))) (node (node (lf 13490004101) (lf 711654507528044572) (lf 1153029267886997542) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 954873080621727816) (lf 5436416017) (lf 5436416017)) (node (lf 69826975162423) (lf 134149814779916) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 46731190542357) (lf 864790095440904244) (lf 1153052362329145452) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 123155772080156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 1130537656821645332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 116559172321364) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559197) (lf 7895990184446622285868) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1130538757407031332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260743) (lf 130852890460196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 78582687194285503361908741) (lf 86865915133968) (lf 17181884534) (lf 78582687194285503361908741)) (node (lf 12282355879) (lf 6715317487938654404632) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 82472499068936) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957921293) (lf 774708756708950046) (lf 1044942877501489220) (lf 24740957921293)) (node (lf 97318524510351) (lf 7084261378811794538524) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1130493675550572552) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181884648) (lf 140746884317196) (lf 17181884648) (lf 17181884648))) (node (node (lf 117110136316053) (lf 900827140072210486) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 774706005782396958) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 1130537656955863062) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 10066788374) (lf 3178789) (lf 3178789))) (node (node (lf 10268885140) (lf 711654505045000208) (lf 10268885140) (lf 10268885140)) (node (lf 12953575607) (lf 819749698637578284) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 140754334040102) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 13154779204) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1543626759) (lf 123158389325840) (lf 1062939679261130788) (lf 1543626759)) (node (lf 15637717129) (lf 6641602569237720039448) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 8265006136212335362102) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 134149546344456) (lf 7449944145) (lf 7449944145))) (node (node (lf 25840603766799) (lf 954870333990141982) (lf 140753461706862) (lf 25840603766799)) (node (lf 105564995961004) (lf 6715398554930970476572) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653250196) (lf 16845471756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371))) (node (node (lf 30238650327059) (lf 954868685058244672) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 7084369466302363254814) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 13288824902) (lf 15101304989) (lf 15101304989)) (node (lf 3359023) (lf 1153011674626949142) (lf 3359023) (lf 3359023))) (node (node (lf 846763051944411276) (lf 10603446288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304816) (lf 7896161321232462676012) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 138004547862584) (lf 15906676901) (lf 15906676901)) (node (lf 3539297) (lf 15972810808) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548883) (lf 3277173) (lf 17181491270) (lf 548883)) (node (lf 319523) (lf 864790088797028368) (lf 319523) (lf 319523)) (node (lf 15369576645) (lf 7379562416274619760686) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 140754334302278) (lf 16577847527) (lf 16577847527))) (node (node (lf 40133852274697) (lf 10200834072) (lf 9003074047650059616292) (lf 40133852274697)) (node (lf 59926403915789) (lf 810731504266543128) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027366541) (lf 123158187999296) (lf 14027366541) (lf 14027366541)) (node (lf 16443662549) (lf 82472767504396) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 810743601377476654) (lf 1044943972181147718) (lf 1204243)) (node (lf 64324987297813) (lf 819740902544556060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 1130493676355878932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 107762072190996) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532423) (lf 14362632278) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 7896161313535881281566) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 747687708499165220) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473729) (lf 1098960780235833366) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 134155988795496) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 963880277192015888) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 8265105211006091182126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 819744752848519196) (lf 1153030367398641702) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 900803496814116888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 14228111444) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 738667308461096972) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 12080144436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 8265105201110486532124) (lf 34638441930775) (lf 34638441930775)) (node (lf 778333) (lf 738675561106538518) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 882802293920530452) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 123156242088032) (lf 31337759285257) (lf 31337759285257)) (node (lf 864795044384964764) (lf 7084360466799689891884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 91269867438118) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 11812519974) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 98966985670672) (lf 747687704002871332) (lf 13221568645)) (node (lf 15503646887) (lf 7822122132363240767512) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 7896107282434980642868) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735147) (lf 1153003977105915912) (lf 8523735147) (lf 8523735147))) (node (node (lf 9887652997286160605188) (lf 810734798842003486) (lf 936857585956028486) (lf 9887652997286160605188)) (node (lf 131403519221903) (lf 8264852999531353325596) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762089264516544363790356) (lf 1130511267736879112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 208914994790492) (lf 675618013189423118) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 117110136283269) (lf 954863182198366262) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 7379481342685233922078) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 11006148635) (lf 1728667) (lf 1728667)) (node (lf 3326245) (lf 127553416003606) (lf 3326245) (lf 3326245))) (node (node (lf 237595) (lf 819740897712504848) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 7896071249239915102252) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 138002669371472) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 15570698344) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 702645109250031640) (lf 7305793448880598712356) (lf 4764917767)) (node (lf 127554490237064) (lf 94568200896536) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912455598217) (lf 900819989488533558) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317388120144) (lf 7305658325498614562824) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 96217938911371) (lf 89620801896478) (lf 936857579513495608) (lf 96217938911371)) (node (lf 12282405043) (lf 7822203199355556839452) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130533258238197772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7231862345302922264590) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279848181778) (lf 105561572532288) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1269848) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 747680007421476886) (lf 3424565) (lf 3424565))) (node (node (lf 8117414155484147122316) (lf 783720896249823248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922736) (lf 963864886713696300) (lf 140750441922736) (lf 140750441922736)) (node (lf 9003074085041038983332) (lf 135250333057080) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260771) (lf 108864805060676) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 130855843250256) (lf 1204357)) (node (lf 1368227) (lf 98964502642704) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 8265006131814288850990) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 140751448268880) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 954852741401444376) (lf 882802295128490022) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 7822239225953552613400) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280788394124) (lf 954868682575216704) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443547829) (lf 11812306956) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 11677491246) (lf 1044949469739286608) (lf 14161191059)) (node (lf 134702322573461) (lf 7896071240443822080028) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106603593) (lf 138000521658388) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375377) (lf 127553281785876) (lf 3375377) (lf 3375377))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 963857190132301854) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 137999715598372) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178821) (lf 11812503588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 134156257230956) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 14362001424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 140753461166107) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 10469531676) (lf 108863462883384) (lf 13624254603)) (node (lf 61026049810471) (lf 10201579544) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 963886876946251860) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 8560027917512914272268) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626131) (lf 1008905283517022260) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 6641602572536254922782) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955020955674) (lf 85222217941014) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490077) (lf 1107966880112902164) (lf 3490077) (lf 3490077))) (node (node (lf 10330428896601853558792) (lf 810731499300257808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 7896017206044386557996) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1130517866820010022) (lf 1892547) (lf 1892547)) (node (lf 3277139) (lf 114360350015526) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 286736) (lf 9076545771971115532324) (lf 11074183301)) (node (lf 11879637157) (lf 6420178589958019465240) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 123157382692916) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 9127264264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049477) (lf 864777994370547742) (lf 1107994371796418630) (lf 95118293049477)) (node (lf 8781442908838841073806) (lf 6715389547731715719196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206597) (lf 1130533257969762312) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711431637323710524) (lf 9529917454) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7822230218758660702340) (lf 100064014393398) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 8264925058224903012382) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 1441819) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 6125057705276382412822) (lf 3260711) (lf 3260711))) (node (node (lf 1269907) (lf 954848888546885648) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 7822320301741961707564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 138004682637422) (lf 7852564517) (lf 7852564517)) (node (lf 3539291) (lf 16510222454) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 774702703288090648) (lf 9076680879959936892964) (lf 11208302727)) (node (lf 3154485291) (lf 6641611576436974796824) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 12214845494) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443662547) (lf 891787498916200456) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667109314694) (lf 878297596391964716) (lf 114355115524152) (lf 95667109314694)) (node (lf 16308953267) (lf 6715425576528734748700) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 140754333827084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 96766553161742) (lf 3326211) (lf 3326211))) (node (node (lf 100615582834835) (lf 954873083104755784) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 7822284265248361283614) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 15838961772) (lf 8523604055) (lf 8523604055)) (node (lf 3522871) (lf 140749300744214) (lf 3522871) (lf 3522871))) (node (node (lf 10551960982613777399822) (lf 11543085072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 138001863344196) (lf 7047274567) (lf 7047274567)) (node (lf 3178857) (lf 129755526299716) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 114362497499206) (lf 90117)) (node (lf 855771350710796430) (lf 864786790262095888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130517868967493702) (lf 7986798663) (lf 7986798663))) (node (node (lf 11208417415) (lf 819738699561877528) (lf 9002902910864219226148) (lf 11208417415)) (node (lf 15772000427) (lf 7895990173451506008088) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 963870384271835190) (lf 1925323) (lf 1925323)) (node (lf 9224480056519836713138) (lf 1153035862943596552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898505) (lf 11543273516) (lf 1153030369411907652) (lf 44531361898505)) (node (lf 64325255864371) (lf 8264952078723155656732) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1130531059349127182) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 1153052356020912142) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834823) (lf 963880284506996808) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 7896107270340352737310) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 16846323828) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 891795195497594902) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3375485) (lf 15838576728) (lf 1335431)) (node (lf 10773348927599370608674) (lf 900825483422728208) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 116559910174766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 138005084799064) (lf 7047258185) (lf 7047258185))) (node (node (lf 13490004103) (lf 83571339976728) (lf 1098969576328593446) (lf 13490004103)) (node (lf 130304007577741) (lf 105563317338136) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 117661166649416) (lf 1712209) (lf 1712209)) (node (lf 69826975260759) (lf 127552744914956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220629) (lf 95668451393582) (lf 140753058463832) (lf 1220629)) (node (lf 1098981675319574692) (lf 900805695837372444) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287332425) (lf 137998642118676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 17181081620) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 963886874261880899) (lf 1253401) (lf 1253401)) (node (lf 499741) (lf 7379481350381815316524) (lf 499741) (lf 499741)) (node (lf 942181) (lf 1130533259848810532) (lf 942181) (lf 942181)) (node (lf 3162439) (lf 11006574628) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 83565232717840) (lf 17181818990) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 123153758814224) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 7379562419573154644020) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 76974940848136) (lf 893029) (lf 893029))) (node (node (lf 15944059559947) (lf 963856087936163868) (lf 891820490170613828) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 6420178592157042720796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 1130485978969063432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134952) (lf 1153011673955860492) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117108525703317) (lf 864791194952532022) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1130531059885998102) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 90170020102166) (lf 3473695) (lf 3473695))) (node (node (lf 84122774184073) (lf 954846689523597328) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 7822239236948668891180) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130537658029604902) (lf 1990851) (lf 1990851)) (node (lf 3408215) (lf 135251071254566) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543577607) (lf 116553870237712) (lf 891802890870915108) (lf 1543577607)) (node (lf 15637733513) (lf 7822131139562495524888) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 7379562420672666271798) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040902830) (lf 127552476479496) (lf 16040902830) (lf 16040902830))) (node (node (lf 1171471) (lf 13087522846) (lf 130853695766616) (lf 1171471)) (node (lf 106114751783085) (lf 7895981168451274506268) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 140754333794312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884494345342271550) (lf 127552879132686) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 30238650343447) (lf 12886237248) (lf 30238650343447) (lf 30238650343447)) (node (lf 516157) (lf 7896017198347805163550) (lf 516157) (lf 516157)) (node (lf 761885) (lf 13154607172) (lf 761885) (lf 761885)) (node (lf 3375405) (lf 8560027923010472411158) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606860) (lf 819741997224149008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223011896) (lf 117659287601196) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241445) (lf 138001997414456) (lf 15638241445) (lf 15638241445)) (node (lf 3473761) (lf 720952) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 130855172161606) (lf 286727)) (node (lf 8191210140077751713934) (lf 1008901980485435408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1130534361642156102) (lf 16577798375) (lf 16577798375))) (node (node (lf 13745036271623) (lf 900809545872900120) (lf 1062939679261392932) (lf 13745036271623)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 900825487046672448) (lf 14027415693) (lf 14027415693)) (node (lf 7852564533) (lf 1153055654153191432) (lf 7852564533) (lf 7852564533))) (node (node (lf 1225023080250851340) (lf 1008900885470511148) (lf 936857580050448454) (lf 1225023080250851340)) (node (lf 31339638464533) (lf 7822239228152575868956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 9932333076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211529) (lf 91269397528596) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 117658348077086) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 2097179) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 1153030366324899862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3473789) (lf 2097240) (lf 1597579)) (node (lf 11611185285) (lf 105561572507664) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575462789314) (lf 7896161322331974303790) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241481) (lf 1130534363923857512) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490135177) (lf 774708756574732316) (lf 8560181054193896308774) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 864774699795087384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223377) (lf 1008916276150272072) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 135249326424076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801155093) (lf 900818892459933748) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 10470015004) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12691792317210438565912) (lf 1130538756333289492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326231) (lf 8560027921910960783380) (lf 3326231) (lf 3326231))) (node (node (lf 31337759301641) (lf 116561319805012) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 140748495478820) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 134151425392676) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 94568939094032) (lf 747687701855387684) (lf 9463472261)) (node (lf 11745419399) (lf 7084252369413516525592) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852101) (lf 864790092957876276) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 6124994647185017716744) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888517) (lf 878296495940796446) (lf 1071964475265761348) (lf 24740957888517)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610133) (lf 1130494775062216712) (lf 64327403610133) (lf 64327403610133)) (node (lf 17181868264) (lf 1153055654421626892) (lf 17181868264) (lf 17181868264))) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 6641611579735509680158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 1130538756467507222) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 108861718052886) (lf 3195173) (lf 3195173))) (node (node (lf 84122707067016) (lf 774704900767711248) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575599) (lf 7379562415175108132908) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 16845766712) (lf 7315726437) (lf 7315726437)) (node (lf 3211609) (lf 13288996934) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617368583) (lf 8456003600) (lf 1098968476816965668) (lf 2617368583)) (node (lf 15637815433) (lf 6715389545532692463640) (lf 15637815433) (lf 15637815433)) (node (lf 114912455614601) (lf 864791192469504054) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726417) (lf 135249057988616) (lf 7315726417) (lf 7315726417))) (node (node (lf 25840603750411) (lf 963859941058854942) (lf 140753864360052) (lf 25840603750411)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 17181032462) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 954868679756505152) (lf 47830836371475) (lf 47830836371475)) (node (lf 516123) (lf 7379517371482252951582) (lf 516123) (lf 516123)) (node (lf 1810645) (lf 16845946950) (lf 1810645) (lf 1810645)) (node (lf 3457327) (lf 792724803948953622) (lf 3457327) (lf 3457327))) (node (node (lf 990878240020267148) (lf 954849988058529808) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151792) (lf 8265096202707324796972) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 138004682096696) (lf 16443547845) (lf 16443547845)) (node (lf 3162467) (lf 16375513144) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162487) (lf 13959364688) (lf 77978150488493595035746308)) (node (lf 352291) (lf 900818886352863248) (lf 352291) (lf 352291)) (node (lf 13490495621) (lf 105564793733166) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 138002668650576) (lf 16040911047) (lf 16040911047))) (node (node (lf 9739988966106397196292) (lf 10939990040) (lf 9076861023945032040484) (lf 9739988966106397196292)) (node (lf 11068316684945203691532) (lf 7084369463003828371480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906513037) (lf 12885934144) (lf 15906513037) (lf 15906513037)) (node (lf 16443662517) (lf 1153003977374351372) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 140750776631366) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7379562406379015110684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 747682760227078164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 108861583835156) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 8265096195010743402526) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506497) (lf 140747555405846) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3383707) (lf 135255500439656) (lf 1089541)) (node (lf 99517413499013) (lf 1008916274136809488) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 963865986225324078) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1130537662727225452) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 864780749122306076) (lf 1153035864956862502) (lf 5033287691)) (node (lf 8707709976289488437388) (lf 116558433779736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7231862344203410636812) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 954862087988478004) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 963856090620674076) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 1130493676490096662) (lf 761939) (lf 761939)) (node (lf 3391773) (lf 891809493175287828) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 702645106632753168) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 7379508371979579588652) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 137999849816102) (lf 1876131) (lf 1876131)) (node (lf 3244363) (lf 11140530214) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 100066497314832) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 100617059360903) (lf 8264843990133075312664) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 900818889976905780) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735143) (lf 90169080578056) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293049483) (lf 819744752982736926) (lf 108863463030854) (lf 95118293049483)) (node (lf 131403384938639) (lf 711654511487467548) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 1130512367248523272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 208914994790460) (lf 90169483231246) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6641530511650192507012) (lf 963870386754863158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 95668115193886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 16845668388) (lf 2056395) (lf 2056395)) (node (lf 3162407) (lf 130851950936086) (lf 3162407) (lf 3162407))) (node (node (lf 253979) (lf 864776894657298448) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 16845766744) (lf 7852630117) (lf 7852630117)) (node (lf 3391835) (lf 15839133804) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 734173610880778264) (lf 882795692824231972) (lf 4765048839)) (node (lf 127555161342088) (lf 7822194189957278826520) (lf 127555161342088) (lf 127555161342088)) (node (lf 128106595131529) (lf 116560447045686) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986913395) (lf 1153012773199069192) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 107212987940894) (lf 1044943972181000248) (lf 96217938911367)) (node (lf 12148170899) (lf 7895990175650529263644) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1130537656284774412) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546404981246148614) (lf 107215269642304) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 819742002056183838) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 2056280) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 96767090032662) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 810742494416699408) (lf 1302559) (lf 1302559)) (node (lf 140750441906352) (lf 1008900882987483180) (lf 140750441906352) (lf 140750441906352)) (node (lf 1892455) (lf 138005219033144) (lf 1892455) (lf 1892455)) (node (lf 3309923) (lf 114362363281476) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 134154378182736) (lf 1335429)) (node (lf 1400995) (lf 864791188308672528) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 864786794422992942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 140754334384208) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277830) (lf 954846689523949592) (lf 891809494383247398) (lf 9740205143287027277830)) (node (lf 103915728511141) (lf 7896026202248525037592) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963874826322060) (lf 8265105220901695832128) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443416757) (lf 9395699724) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 13087653934) (lf 1071971067906162768) (lf 12013723795)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 85222083723284) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408145) (lf 129752305074196) (lf 3408145) (lf 3408145))) (node (node (lf 7896026205551489900690) (lf 1335422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 1008893186406088734) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 1130511269615927332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 11006312484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 135255768875116) (lf 4630585349)) (node (lf 1368103) (lf 15033171984) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 100067638165556) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 140754334629998) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 13087506460) (lf 114361021104184) (lf 11476787339)) (node (lf 61026049777679) (lf 954846692342661144) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1008922873220038740) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 8707601870102859120652) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670547) (lf 1008913530995081268) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 6715389548831227346974) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827037) (lf 137998776074262) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 936830092259754004) (lf 3522845) (lf 3522845))) (node (node (lf 10330573011789929414664) (lf 819738698689216528) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523358271) (lf 8264952087519248678956) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 137999850078246) (lf 1892515) (lf 1892515)) (node (lf 3375445) (lf 11140792358) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1335312) (lf 1153012775078117412) (lf 13221666949)) (node (lf 11208532105) (lf 6715326495137909162008) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 12080627764) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040935654) (lf 107761266884616) (lf 16040935654) (lf 16040935654))) (node (node (lf 10537246853) (lf 900809546275553310) (lf 140750777352262) (lf 10537246853)) (node (lf 8781505959783715651726) (lf 7084324429206577840156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330671253) (lf 1130534357481406472) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 107761669537806) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822230220957683957892) (lf 107214598553654) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 783713205037154334) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 1441947) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 738672806019235862) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 85770362912784) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 7896107278036934131756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 138005085290612) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 2097328) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 783715955561054232) (lf 1153029267752779812) (lf 13355786375)) (node (lf 3020251147) (lf 7084333434206809341976) (lf 3020251147) (lf 3020251147)) (node (lf 1044945627757707400) (lf 7896161326730020814902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515))) (node (node (lf 95668115988618) (lf 810742501865848876) (lf 1107999865461932088) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 7084360458003596869660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 10403037198) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3350935) (lf 1071953477867782158) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 954873077803057219) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 16846258284) (lf 6376054815) (lf 6376054815)) (node (lf 3178809) (lf 82469278122006) (lf 3178809) (lf 3178809))) (node (node (lf 86441664369572064459407374) (lf 954857684640038928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 680003) (lf 7822230230848925761582) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1130531062973005892) (lf 7047274535) (lf 7047274535)) (node (lf 3211625) (lf 130855037943876) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 13288276038) (lf 155653)) (node (lf 999886538786652302) (lf 900815587817930768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 7379517380278345973806) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 138001997561926) (lf 7986798631) (lf 7986798631))) (node (node (lf 13355901063) (lf 864774695634100248) (lf 9076689887159191650340) (lf 13355901063)) (node (lf 11745452171) (lf 8264925054926368129048) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1008906380545622070) (lf 1663115) (lf 1663115)) (node (lf 2007157) (lf 1044909887320686600) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 954857684640038947) (lf 1153035866970128452) (lf 44531361882121)) (node (lf 29140480991253) (lf 810733703289798684) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 140754333843470) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 82473304375316) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879239) (lf 109962102554696) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 8265042151815214858270) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 16509747227) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 8560181045397803286550) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3391869) (lf 15972810840) (lf 1597575)) (node (lf 10773348923200854310916) (lf 12885426192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023060679) (lf 117659421818926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 138005219033176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268778629) (lf 107212585287704) (lf 1107976775717552166) (lf 10268778629)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 123158724870216) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260727) (lf 129751768203276) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46731190509587) (lf 107214061682734) (lf 140753461166168) (lf 46731190509587)) (node (lf 1098981675319574676) (lf 116558702215196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287332377) (lf 1130531059751780372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 1008922875703066708) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 1130534359360454692) (lf 827427) (lf 827427)) (node (lf 3211591) (lf 127554355527716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 89620398407696) (lf 135256305746036) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 5829873772398985314328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 105565196386356) (lf 57730333745223) (lf 57730333745223)) (node (lf 892973) (lf 81372987424776) (lf 892973) (lf 892973))) (node (node (lf 15944059559941) (lf 89620667678748) (lf 936856486444400708) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 6641539521041959993372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 9127026696) (lf 1744981) (lf 1744981)) (node (lf 17181884660) (lf 1153012773467504652) (lf 17181884660) (lf 17181884660))) (node (node (lf 99516071190661) (lf 900819991971561526) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 7895981169550786134046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1130533258909286422) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 91269531746326) (lf 3490079) (lf 3490079))) (node (node (lf 84122707067016) (lf 963853888912556048) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341871) (lf 7896026213243641315372) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130538757541249062) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 17181229094) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 116561319460880) (lf 90165859516452) (lf 2617319431)) (node (lf 11879620745) (lf 8264852997332330070040) (lf 11879620745) (lf 11879620745)) (node (lf 128106595147973) (lf 105565330604086) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976937) (lf 129751499767816) (lf 7449976937) (lf 7449976937))) (node (node (lf 17043571204107) (lf 954852741804097566) (lf 17181311064) (lf 17043571204107)) (node (lf 12953460911) (lf 774704906270769180) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 1130484879725854732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 129751902421006) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (node (lf 499739) (lf 8264952079822667284510) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 16845930564) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 9002749780780306956310) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 864777994168942608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197744817) (lf 123156845821996) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 16845045816) (lf 16443613413) (lf 16443613413)) (node (lf 3490145) (lf 15570108472) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548871) (lf 3539315) (lf 134153707094086) (lf 548871)) (node (lf 1335331) (lf 95665967710224) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 8264961095818015064110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1130537660177088582) (lf 15638257863) (lf 15638257863))) (node (node (lf 40133315338247) (lf 900803493190197272) (lf 1107975676206186532) (lf 40133315338247)) (node (lf 24741897609229) (lf 98966247473176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771269) (lf 116561118134336) (lf 14832771269) (lf 14832771269)) (node (lf 7852433461) (lf 81373255860236) (lf 7852433461) (lf 7852433461))) (node (node (lf 1225023080250851336) (lf 94568939765804) (lf 8560226107782356140102) (lf 1225023080250851336)) (node (lf 64325255864357) (lf 7896026204447548293148) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 10403086356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 11812372500) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 2097307) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 936831191771381782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3506557) (lf 129757942218856) (lf 1335443)) (node (lf 15369347237) (lf 13422362640) (lf 15369347237) (lf 15369347237)) (node (lf 963880284776317062) (lf 8265096203806836424750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908965) (lf 1130537662458789992) (lf 1908965) (lf 1908965))) (node (node (lf 900803497552822404) (lf 783715955829489692) (lf 8707755006783841157158) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 109961363914776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 117661971955796) (lf 15101206729) (lf 15101206729)) (node (lf 13798700558169410289718) (lf 17181016076) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46732801187861) (lf 900818886352986164) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8265096193911231774748) (lf 1499191) (lf 1499191)) (node (lf 12691760790363645214744) (lf 10403102742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408153) (lf 9076536755975767752724) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 117658683949142) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 783720901618548780) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 140754334023716) (lf 1925349) (lf 1925349)) (node (lf 3342663) (lf 135250937036836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 107213926793232) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 15503581351) (lf 7379400274593406222360) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 109963242962996) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233580) (lf 7305586267904576503816) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9887652990688889487364) (lf 783715955963707422) (lf 1107993272284790852) (lf 9887652990688889487364)) (node (lf 131403519221927) (lf 7822131141761518780444) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 138000521560072) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 81373390077966) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161174) (lf 6715398556030482104350) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 140747891458070) (lf 1728715) (lf 1728715)) (node (lf 3260709) (lf 114359276273686) (lf 3260709) (lf 3260709))) (node (node (lf 10268885128) (lf 783712100156669968) (lf 10268885128) (lf 10268885128)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 138001864065092) (lf 7852597349) (lf 7852597349)) (node (lf 3277145) (lf 13960085584) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764852231) (lf 10939777040) (lf 1107975676205924388) (lf 4764852231)) (node (lf 96768164659336) (lf 7084324427007554584600) (lf 96768164659336) (lf 96768164659336)) (node (lf 128106595147913) (lf 109963377180726) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370640) (lf 17180983304) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9961376916589078724614) (lf 963857187447791646) (lf 140753998577782) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 7379481341585722294300) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1130512367516958732) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 6125057700878335901710) (lf 3195139) (lf 3195139))) (node (node (lf 47830836371463) (lf 963875879145463872) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 100066161770526) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 16846028880) (lf 14832803997) (lf 14832803997)) (node (lf 3506479) (lf 7231871356900223533078) (lf 3506479) (lf 3506479))) (node (node (lf 990895282651873428) (lf 1008893184392282128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 954857687458938924) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 134150821412920) (lf 16443547813) (lf 16443547813)) (node (lf 3195235) (lf 16509747256) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3211639) (lf 127557308317776) (lf 1106053)) (node (lf 417827) (lf 12080021520) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 7822284274044454305838) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1130533262801600592) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760533807327459983364) (lf 10201096216) (lf 1153051257985663012) (lf 79791760533807327459983364)) (node (lf 11068532865973856059428) (lf 7379517368183718068248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906414733) (lf 7896161332227578953792) (lf 15906414733) (lf 15906414733)) (node (lf 134706483601589) (lf 90169349013516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 8781695123058330501190) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 105563585773596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1130494775867523092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 114359142055956) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145159) (lf 14362894422) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 954849990877544478) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474257) (lf 138000521789476) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522881) (lf 1153051257046138902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3408255) (lf 17181769832) (lf 872488965)) (node (lf 125906229502117) (lf 109959619084304) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1008901982499110958) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 140754334613612) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 140748629147686) (lf 9597722763)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 14362329174) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 7305649320498383061004) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 954862082686738484) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 1008892086894460956) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 1130494776001740822) (lf 778323) (lf 778323)) (node (lf 3440925) (lf 936845489449074708) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 711652306021711888) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1130511269750145062) (lf 1925351) (lf 1925351)) (node (lf 3293515) (lf 107763280150566) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 105564055535632) (lf 8707610890496253411364) (lf 11074117765)) (node (lf 127005875364007) (lf 702645113209454616) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 116560312827956) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 91268592222216) (lf 8523735087) (lf 8523735087))) (node (node (lf 10537246859) (lf 819741998096760862) (lf 1044943977013116998) (lf 10537246859)) (node (lf 7010555477762724118670) (lf 6420241642551826022428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319301) (lf 137997836812296) (lf 134704470319301) (lf 134704470319301)) (node (lf 208914994659388) (lf 91268994875406) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7822122132367603810436) (lf 1008906383028650038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 7822203200455068467230) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 11141341222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 135249997512726) (lf 3211559) (lf 3211559))) (node (node (lf 1286299) (lf 900805692213133328) (lf 1286299) (lf 1286299)) (node (lf 864796144030826654) (lf 864785694911365164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693605) (lf 138004279984232) (lf 7315693605) (lf 7315693605)) (node (lf 3440987) (lf 15973351534) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597689991) (lf 711652308504789016) (lf 8560172045895129923620) (lf 9597689991)) (node (lf 127555161325704) (lf 8264916047727113371672) (lf 127555161325704) (lf 127555161325704)) (node (lf 128107132035209) (lf 117659958689846) (lf 128107132035209) (lf 128107132035209)) (node (lf 13651122103080490516530) (lf 1153029265873731592) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 783713206178758790) (lf 783720896249823267) (lf 1062958370958917688) (lf 783713206178758790)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 1130538755796418572) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 738668410120208398) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279848181766) (lf 13422362691) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 7379562407478526738462) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 15570108443) (lf 8523620447) (lf 8523620447)) (node (lf 3424567) (lf 96767090294806) (lf 3424567) (lf 3424567))) (node (node (lf 10551816850382935736334) (lf 819749693805658128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 17181139000) (lf 7449944167) (lf 7449944167)) (node (lf 3342691) (lf 13154058308) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 135253889826896) (lf 1597573)) (node (lf 1466531) (lf 12214255632) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 138004279394392) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143287027277828) (lf 963859940656201752) (lf 96768164036646) (lf 9740205143287027277828)) (node (lf 97318390243469) (lf 8264961083723387158552) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298791052) (lf 963875881829974080) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 134705544077493) (lf 107761535320076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161207443) (lf 954870335063883822) (lf 1098992666073038928) (lf 14161207443)) (node (lf 134702859460757) (lf 864776898818342940) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 137998641856532) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457297) (lf 130851816718356) (lf 3457297) (lf 3457297))) (node (node (lf 7896026202252887867526) (lf 1032259) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499765) (lf 6641611587432091074604) (lf 499765) (lf 499765)) (node (lf 140752589668560) (lf 891802896575283236) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 107763145932836) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 17181802604) (lf 1409392645)) (node (lf 30239724199943) (lf 1032208) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1130538762775740532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 954852741669879836) (lf 11811881016) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 963853891597418520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916691) (lf 1008923972731666518) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 8781388846397831544844) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136283283) (lf 98966986276916) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1130511268676403222) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 1153035863748902932) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560988180) (lf 864774695634010128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309039) (lf 810742499382820908) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 127554489745446) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 548880) (lf 96768029818916) (lf 13221798021)) (node (lf 15637733541) (lf 7084261376612771282968) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745161) (lf 7896161325630509187124) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407344877742) (lf 108860778528776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 900806791725080606) (lf 114361021169744) (lf 11610988677)) (node (lf 8781505959783715618958) (lf 7379472334386467536924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 1130537656016338952) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563640382) (lf 108861181181966) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230220957885309060) (lf 900825489529700416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405154423445291032) (lf 7084360459103108497438) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321693) (lf 2056368) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 7231862349700968775702) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 774706000279355408) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 8265042159511796252716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 138005219508342) (lf 15906709733) (lf 15906709733)) (node (lf 3375457) (lf 13153894456) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134610055) (lf 810737553325326360) (lf 891802892078989348) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 7379481339386699038744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 8265096208204882935862) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880275) (lf 1153030365385375752) (lf 16577880275) (lf 16577880275))) (node (node (lf 95668115988614) (lf 819749701120606252) (lf 140751447654456) (lf 95668115988614)) (node (lf 1482805) (lf 7379508363183486566428) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 16845488142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375365) (lf 1071934784022183950) (lf 3375365) (lf 3375365))) (node (node (lf 87421443301511) (lf 954873085252239432) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 864777998329970718) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 15972810779) (lf 8523603999) (lf 8523603999)) (node (lf 3211577) (lf 1071939182068695062) (lf 3211577) (lf 3211577))) (node (node (lf 105014031999119) (lf 94566456066064) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130533261996294212) (lf 7986864231) (lf 7986864231)) (node (lf 3260777) (lf 134153572876356) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 127556637229126) (lf 548869)) (node (lf 999903581552459926) (lf 11677319184) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910847266882) (lf 100067235512366) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6912794663) (lf 1130531063107223622) (lf 6912794663) (lf 6912794663))) (node (node (lf 13356032135) (lf 864780748853870616) (lf 1153030367264423972) (lf 13356032135)) (node (lf 15772016811) (lf 783709906502271000) (lf 15772016811) (lf 15772016811)) (node (lf 14027415749) (lf 109964048269376) (lf 14027415749) (lf 14027415749)) (node (lf 7852679253) (lf 1071931485487562760) (lf 7852679253) (lf 7852679253))) (node (node (lf 1224988445433233416) (lf 954857689941966892) (lf 140750642413636) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 7084369465202851627036) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068487) (lf 698140415546802196) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 675621311724306452) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 109964250038344) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 900806795349000222) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 16510050422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 8707754997987748134934) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3416479) (lf 16375513176) (lf 1204363)) (node (lf 10773348927598900822020) (lf 954868679756480528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118210990497927) (lf 123156980039726) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 17181139032) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370117) (lf 734173611149213724) (lf 882796792335859750) (lf 110511187370117)) (node (lf 130304812884109) (lf 7896071238244798824472) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750363153) (lf 13422805064) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975162455) (lf 130851279847436) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29139004497941) (lf 819754099167117364) (lf 140753863868504) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 117658213859356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972287513) (lf 1130534358286712852) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 738671706507608084) (lf 3162391) (lf 3162391))) (node (node (lf 31337759301653) (lf 1008922877850550356) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 7822203208151649861676) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 1130537657895387172) (lf 942183) (lf 942183)) (node (lf 3227975) (lf 129753378816036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 83567380201488) (lf 17181868148) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 6346382606463792283672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 7822284277342989189172) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 1153002877594271752) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740152582149) (lf 107212853723164) (lf 107763951403076) (lf 24740152582149)) (node (lf 97318524510375) (lf 6715326497336932417564) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327403610181) (lf 16845438984) (lf 64327403610181) (lf 64327403610181)) (node (lf 16510779624) (lf 96766419206156) (lf 16510779624) (lf 16510779624))) (node (node (lf 117108257235077) (lf 900819985864613942) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 8264916051025648255006) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1130534358420930582) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 11812388886) (lf 3522847) (lf 3522847))) (node (node (lf 84122707067016) (lf 83571339624464) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341855) (lf 8264961094718503436332) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 140748629696550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 1441848) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764803079) (lf 117658683621392) (lf 1044925280483213348) (lf 4764803079)) (node (lf 15637815461) (lf 711652312464211992) (lf 15637815461) (lf 15637815461)) (node (lf 110514274869385) (lf 7822284278442500816950) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976913) (lf 130851011411976) (lf 7449976913) (lf 7449976913))) (node (node (lf 17043571204103) (lf 954849988058832926) (lf 1071986465498316908) (lf 17043571204103)) (node (lf 12953460909) (lf 6641611578635998052380) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 10403020812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248813248) (lf 130851414065166) (lf 17248813248) (lf 17248813248))) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 810734802801426462) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 13288128539) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 9076536757075279380502) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 900806791724777488) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728433) (lf 11543756844) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 138004279394360) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 15838576696) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3195253) (lf 135253218738246) (lf 286739)) (node (lf 303139) (lf 819754091852234768) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 819750798149206062) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 1130538759688732742) (lf 15638257831) (lf 15638257831))) (node (node (lf 13745036271621) (lf 900827138058944536) (lf 140748494929956) (lf 13745036271621)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906513093) (lf 117660629778496) (lf 15906513093) (lf 15906513093)) (node (lf 13724904574675183108148) (lf 6051198665889813790732) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023080250834952) (lf 107213927465004) (lf 1153035867104346182) (lf 1225023080250834952)) (node (lf 64325255864341) (lf 8264961085922410414108) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 16845537300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 9932570644) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488007) (lf 14362001443) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 10604232734) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 2097403) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 1153035863883120662) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3539325) (lf 130857453863016) (lf 1597587)) (node (lf 12148056197) (lf 954873077803057168) (lf 12148056197) (lf 12148056197)) (node (lf 1035937878814244998) (lf 954858786970566702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908937) (lf 1130538761970434152) (lf 1908937) (lf 1908937))) (node (node (lf 1138699) (lf 810737553593761820) (lf 8781541983078813581350) (lf 1138699)) (node (lf 8707709976289488486540) (lf 7822320290746845429784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097864) (lf 123159530176596) (lf 15034097864) (lf 15034097864)) (node (lf 16577880279) (lf 6125057699778824273932) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 12080930868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 954848891365916700) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210304249880) (lf 16845553686) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3424537) (lf 747678905762365460) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846103) (lf 117660831432790) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992669) (lf 6715425585324827770924) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 138000521805862) (lf 1990885) (lf 1990885)) (node (lf 3375433) (lf 17181212708) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074084997) (lf 95668450738192) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 12282290311) (lf 85772107743256) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 7822320306140008218676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 7674521149379438624776) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 810737553727979550) (lf 140750643134532) (lf 9887652997286160605194)) (node (lf 131404458762415) (lf 7895918118056491204636) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726248130400632900) (lf 137997836550152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056427) (lf 82472901722126) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 954863187500105782) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986125593821334) (lf 7084333437505344225310) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 140754333909014) (lf 2056403) (lf 2056403)) (node (lf 3309861) (lf 10067050518) (lf 3309861) (lf 3309861))) (node (node (lf 10268868744) (lf 810733698323546128) (lf 10268868744) (lf 10268868744)) (node (lf 12819292335) (lf 7822284272944942678060) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 138001998282822) (lf 7047258181) (lf 7047258181)) (node (lf 3342681) (lf 1441880) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617434119) (lf 734172511369134104) (lf 140748494667812) (lf 2617434119)) (node (lf 127555161342116) (lf 7379472332187444281368) (lf 127555161342116) (lf 127555161342116)) (node (lf 128107132035269) (lf 7896107283534492270646) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317522337872) (lf 1153011673687425032) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 9961448974183116652550) (lf 1008895937332641822) (lf 140750642249784) (lf 9961448974183116652550)) (node (lf 7717969971) (lf 95667980976156) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 3219847) (lf 738668407972724750) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 105564056043584) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 7896026205547059920926) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810589) (lf 720923) (lf 1810589) (lf 1810589)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873420) (lf 86869874556944) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151792) (lf 8265105209906579554348) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369543845) (lf 138005084799032) (lf 15369543845) (lf 15369543845)) (node (lf 3228003) (lf 2097208) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 129756331606096) (lf 1138821)) (node (lf 1351843) (lf 954862082686615568) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 7896071250339426730030) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 1130538760359821392) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205138888510980100) (lf 13087473688) (lf 96768163774502) (lf 9740205138888510980100)) (node (lf 11068532865973856059404) (lf 100065759117336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472298791108) (lf 8265096213702441074752) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16443547861) (lf 91268860657676) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 11678277678) (lf 1153055658313941062) (lf 12013707411)) (node (lf 99517816152213) (lf 7822284264148849655836) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 96766955577364) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 9932832788) (lf 3244303) (lf 3244303))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532541) (lf 8265105202209998159902) (lf 532541) (lf 532541)) (node (lf 123709958095056) (lf 90170355810340) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 130857722298476) (lf 1409359877)) (node (lf 125906229436549) (lf 14227767312) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 7084369478396991160372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 1130538762373087342) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 10940022812) (lf 107763951239224) (lf 11476770955)) (node (lf 25841409253391) (lf 123155503644696) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 15033417824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 738667310608580620) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235091) (lf 963869287243235380) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 6420241643651337650206) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 138000521674774) (lf 778267) (lf 778267)) (node (lf 3473693) (lf 936830091722686484) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 774702701744422928) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130512369261789222) (lf 1990887) (lf 1990887)) (node (lf 3342667) (lf 108862791794726) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 109955994902544) (lf 9002758795676143108132) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 6346391613663047041048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 117659824472116) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324271) (lf 11812274184) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988683) (lf 864780749256523806) (lf 1071965574777389126) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 6641602571436743295004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 1130531058946473992) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914457788476) (lf 11812323342) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7822230220957885309074) (lf 100066497904694) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 7895990176750040891422) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 16845684774) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 17181098006) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 10469212176) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 109962706092076) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 138004548419692) (lf 7852564549) (lf 7852564549)) (node (lf 3490139) (lf 16376004724) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 774708756306296856) (lf 9002893903664964468772) (lf 10134560903)) (node (lf 1400875) (lf 774702707247513624) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 123157516910646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577896691) (lf 7674737322161552801800) (lf 16577896691) (lf 16577896691))) (node (node (lf 86871016292486) (lf 783720904101576748) (lf 1071965570347876408) (lf 86871016292486)) (node (lf 12282388627) (lf 783712105525526556) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 140747891376140) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 747675607227482126) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 16846225512) (lf 6510338079) (lf 6510338079)) (node (lf 3506487) (lf 1107982275423682582) (lf 3506487) (lf 3506487))) (node (node (lf 10551960982613777399830) (lf 864785690750451728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 7379508373079091216430) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1130512371275055172) (lf 7986815079) (lf 7986815079)) (node (lf 3424615) (lf 127556503011396) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 17181573200) (lf 1138823)) (node (lf 1351717) (lf 954863182198259728) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 7822320302841473335342) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 138004547862616) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 963853888912908312) (lf 1107982276497424422) (lf 10268778631)) (node (lf 130304007577765) (lf 819738703521300504) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970471896088716) (lf 1008911878103760960) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1103514964915290292) (lf 108861046964236) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161436819) (lf 963865988708352046) (lf 140751447720016) (lf 14161436819)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1130512368053829652) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490065) (lf 134150351650836) (lf 3490065) (lf 3490065))) (node (node (lf 7896026205551489900678) (lf 1597566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 6715398563727063498796) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 1130512369127571492) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293509) (lf 108862657576996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 95668450910254) (lf 134156391448686) (lf 2483134469)) (node (lf 56628540203047) (lf 1008922871206674448) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 8264961099116549947444) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 140753864188020) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 954848888547205148) (lf 135251742343224) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 1008889887871205400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 1130481580922486792) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 9002749775282748817420) (lf 17249001705) (lf 17249001705))) (node (node (lf 86321931657349) (lf 98964502765620) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 7379472335485979164702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 140747421188116) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028832560988168) (lf 900803493189845008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309023) (lf 7084369473998944649260) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1130533259983028262) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 129753513033766) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1597456) (lf 140749300858916) (lf 1105927)) (node (lf 11879637129) (lf 7379409281792660979736) (lf 11879637129) (lf 11879637129)) (node (lf 99135164195684672269221896) (lf 963869284760207412) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407344877742) (lf 114358336749576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11611119757) (lf 10940039198) (lf 127555160834136) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 1130538755527983112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563509310) (lf 114358739402766) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 900825483422752832) (lf 1237015) (lf 1237015)) (node (lf 1405158271937331224) (lf 7379508364282998194206) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761941) (lf 2056248) (lf 761941) (lf 761941)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411))) (node (node (lf 10478020865789331144716) (lf 783713199668314128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175926223028284) (lf 900814491930394668) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 17181311131) (lf 16443580645) (lf 16443580645)) (node (lf 3408225) (lf 13288128568) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 810731500307120152) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 11745468587) (lf 95667712540696) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 954863185017077814) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880243) (lf 936823495189987336) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 864785697394393132) (lf 17180590136) (lf 9346855575561)) (node (lf 31339638579237) (lf 98966515908636) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 1130493675953225742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3416479) (lf 140747018534926) (lf 3416479) (lf 3416479))) (node (node (lf 100615985504407) (lf 963880282359513160) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 109961766567966) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 16846274670) (lf 15101321431) (lf 15101321431)) (node (lf 3277113) (lf 882787996242837526) (lf 3277113) (lf 3277113))) (node (node (lf 122606218043535) (lf 810743593928343568) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1130538759554515012) (lf 7449927751) (lf 7449927751)) (node (lf 3309929) (lf 135253084520516) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p33787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc2c54fc98ad6103c24c4f4583a60efc0b181f69aab0edc9094a95872e156c2b987fd8b1a1dfe1ef86ef8fca1f9c3c9420783ae081a1f9c27f05c60b6a0aec1d10b16132c0f0415782ae00640ae43f187e60dc41f846ed80261bbc376408b810a022a397c58d0deb1b84219d1450fb90b4e17191a281fb1f84046c81d0e5d022e1ff85090c2e10ca005c06300ca019c030808d0116355407e8edd1e963f2c7db82cb05a617cc00544d98ba20892005c261200e002c00082591f3e1dfc7ef42d380be098480382190016000412b8fdf04b20d1c7cf900f0ba217dc37a40fd80c60194030805f07fe0b4c6968ecf1e8a3d1c165861b01fa10cc8e7858307a2081a169c3ff020a0194030805f09b20b4c7e68edf1f721ff430d91f1239d0b4e26c808d00ca018402f82d30ffa2a547e0861323e647dc2318fb4952b017c30d8261239e48341a38ee31dd217dc8fb846323763b6a3fec7fd1daa0b447e047fd859a0b2c77342d39dae3ec47ea82d3241913666aa81050116023403280610016000426c8fcd1dbe3ee41658261202a09642fa8fe11f421dfe2e886f58c4a1fec3fe86ef0dea1d2c3bf822506be0a2c1eb82e889b30194030805f09b22a548e68fc904c2483477151cda4063ef27e4c2cb04c23b8a54ac3ff1aaa022c046806500c2017c8e68fc91daa47cc07e8fb508c610b40c9818115293f2602f861b1f9248368e7861b07fe47c607e81930865473626c808d00ca01848f882cb0c36017c7e4d1f708c6473476d44d980ca017c7d8861b23ee118c9068fc889ab135426c8554a3f7003400091faa4331a6c363521785e20d2a90ac05b02b1484e1cb83dea42348143be520f903e1fe28f6c8030efd3556031806500c2017c19691ed1aaa3b3c7a28f470596473a8f6c32d020a0234032806700c2017c005800120063b747e58fb70596086412b85f30c2a183c12c900b200e3e7c2e891cd0c4a47b43fd86ef0e960894148848f20113556082808d00ca018402f83ff241e3ee46aa8ed51aae484407e80f903fe02f48f98fb508c610b4281848d0aa94846907806500be04147dc80611daa480c7de8fb1011a0b447e091f1a3e647c424786651f7d47ce02f92031f7a0ffc90884330c2e47ca908c05f24063ef428491f3a3e63f0a907c32d020a018402f91cf241e3f341658edea41f017c19691cf0c360194030920f23e2118c8fb520f865a017c8e7808d00c2483416682cb04c23b9c8e68ee2a41b186c1ff808d00be480c2198fd10a1247cc7ec520b89721552904c4652401481e90386248e4720843915207a40a1fea3cfc7db0f3d4816410874aa40711a4900c60d23ed47fe08b838c8ea3016418f81588df71bec3a851fd806202fe0ed80bea3f7173c31291b908151f3640187cc8f8f02f407b473d8f8e1cf28fcc3ff085947de1ff842ea3df0ffc8f747078e8e163438387e8a3c3478439e51f58c9e0b6a8f9c5f7237547c676d8fc905963ed28f7c61b085d47b67f891cf1f6947ae10c8256a3d3046c0cb51e7822a065a8f2c4ad0b2d44d62b49134a3c70ebc0f651e190661f728efc14d027600c28eec137028e00c20f6c56d03d9476e2b584e0a3b3185c8ebc3ff086547568e2858ca3a70e9c17383e8a3a30ffc30d8432a38707548e151cf8432186c12b51cd8bea46ea8e0c1d523811c964018724a39720843cd47c190661f028e4c7330fbd471e4138764a38b45443ef47c79066208a3e2c7e70f8d1c0638087c48eef1f1c3f38776a38715bc8e0c3a903dd46fe3cf87db0e9d466e1d3919aa26f15bc89b51bd8ee2207439a51bb801a00042e784090c4a46e63cd88210ff546de31b864ca36b0b941f44809901219b28d9c771103a20a28d8c6110cb546be13f82d6a35b09fc325822d055546ae2db85bd0cb546a62d585ad0cb5469e39c882c9063030431f919a901320c441988048e071c0c4045185873e46128d2d1451045468e1d383e8a3430d4c1c182dea33f036c0f7519d843608741c6519b84fe0aba8ccc4850aa9465e3c78733904e1cca38fd17b07b51c16382871e8ebf0eac13f82e10452465424982aa8dd71bac3af827ca32b08a41d582a8a32703cc1045191823a081a3b7c8270edd463e20084030aa9463625984fca317037411982b0a2a7454c338518982461a1427151878c8a0a5a8c2c5632307191436b518185e245fe13f83ab071945f60e8856303c145ee8a8878ea2f30eb48bbc14107c545d61d58229056145ce0f781eb075a05628b8c5630da945be0a481cea2db075c0bf8206a2d717ac20d51698e92198e40f87528cc319842da8662a2cf3b9c07dc0fb003e03f28b2c83d22c70f6c3cac7070f291fae37587eb0b5145768ae86e0a2c3027c8afc1830399457641c876b90161daa3b4c8330ed1456e08a8030a2b3075c10451578972138a8aac66d0dae454e4039151904e20928a7c1d307720f7c0fc914d8f1a452e419873ca29320ec3a2c7e70e89451e38c9145906620c28a1c0c1055d45061f48373069544fe1d283e8a27b0eac155513b87be44e641888330f1944de0ea80df226b0ebc0f75133872a07441ef80c90f26078c39cc7050e7144c639988270e3507b60ea814303d90f8e0ea81ec87c30f8c1b183e0a25f07442ae839503c144b60e98577077207da2c8c0ab039d163e2c885310b1d44ae1ac83b507c1) (ReplayFast.packedGroup 6 0x12637e804880271bcc00946f18de2004a374c6e900251bde37b80128df31be400953358b7a1932976c1d525d94b8603692e0a66715a492e52cf80e64b3a1a8c3ff06a14b7622392dc86570ffc19542578432095a942c217250908962ea8224a4a701cc92951f183ae47c2169c3cb05a544d60ea91348243076409046838d9a1a0a144c21b051107a60ea81e883d707540f541f183aa07c211cc217047118f6367863c88630ffc21842fb843a0bea261c403098508160eb82048417075c105420383ae080a8b8c3a322e1208630b8820a39f021c8e752bf87060df41a5441f8bf20fdc95f841ea66312e4285532f82ee00c28dcc45123714cb633b86b8a657173c123c5fb04224c7412342b386320e32156c2ad06ea0aca994c46723ed4c9e03d91d6a64b185c8fb442d87fe13ac216532380f64c8630991f6a41f17dc98e92b08f4b1e9421047538bf21d4c9079286a3030f3c8c047a385fa05623aec78b0eb91d4e10883f70ea61e8c1238423065a13ac0ce4717902e1c5c07644098082102295ac3d706c146e6022921d23724ad2397c5750e5d4c7e04e931da482189298dc5cf0bf249ea946c56f25194c663ef87bd904e1ef295ac3f50b9e4ad298bc21904e14c568cb83d8a6130fdc98451d1810e4742940c1190aa9136e26d9280a62713c4651440b87ea102a988c211048d4bae10885fb25d54c3e2fc8420a59b084497082bb25994b062fc92c0a61b03fc04b5269810608641a39268a61700dc0d98098a61313c4211530781721552982c08123ad4c0e2e69286a5b718dc32d480190021c423cdc79b0131140628385008feb1d742d4878b0fe94a8e040925a90430ffc04285090861205603792a28fdb15ac271472b8c1a10be1ff807b085d05ce032860525b5003e2fe86310d5a205440d88210f161fb439585a9001e05ca980c3c906994bfe19a921301391e06419878106dd4bf631685c6a5df13c41fb860725de4bee19992cea5f3013405652f78c5e02b297ac3ff0c1a11b421752db813a19cc35692db0eb913a635b834e89cb139429e84e8a5d301cc97452f3874e0aa2978c6b70a21106e1fe841aa5df4b1421152ed8ada07aa393c81f0e4d16962d285a125d70ccc12352e9a5964b1404e52e780ce4b5e96b8098854f0a9c326409d84220272972c2b501f14b8e1fb833d255e4b3c962d2c50f5514062808554a5c317fc21052df830e073296ec06725954b6e3c5881a9027207c4094005800a05ca92bc21100ca027630292568137026c000809ca5b30fd401d840aa5af1c443c587ad24a54b5631b865ea5a71ccc39f5243850e0e323cdd2430f354b4601d92baa59f08443038246a59b1eac9628244a5970fdc30184ef08454b263ff8624a54b484c95252c78bf60ccc952924125851e968e587a4a58b1f6c3ad52c38b961892960c7110f161eb421052bf8c4a4af691487f8a5770fd42eb84c7081548de317847c8a270ffc23392368a2314442a28512a3df021c8f752b98972143a95bc6770bd6171a95ac4c9081545ae1fe916aa567018c0b9800501314ac619e92a4a55f180c27b8422a55b4a1c03387ff01321c3e3ed870e86a3185c03d8430869f0d3c1bd8350a43f083c90f52a584224a92955c8170e2d4aa600a8198a54f0844122924701314a962fd806f048d10ae1ff842aa547084408981a70666091c0b987590e53200c394432b810210ba0a8c22f02a20c9e1958373064d4a862b2929f8afe165a94ec1810b06143a94dc1430ada138a947c4ad251d4a660cf8f0f03663f8a0cfc1b1036e3c5a0cdc19f0042066a94bce451cd20c447295295877215dc8e65293a5263c5c7f181a71e9d4a4e9498f0f035e3c12949c1b503523d22948c11502a54a3e2b28596a51b009c06a9172a51720ac3b3c80b0ecd4a260f5811522e54a1e2fc8624a50b17bc11c528385222eda940c4d70aa90dde05a80e084130ddc1b885810411095e1e883d304ad49fe1e78348a4db04540cc515da2ba0b0a400c78b10011d969368764a36f179c8db527d8bf601cc93dc62524f31fe440f87a308410896107803f0522089293bc11502b149d60a78324a4e702d407c5271816a03d2937c549071948ce1b79233104549b64138834a323075c8c88554a4c304ec930526b843249a630c8256a4cf1b942ce43f387960fca2cfc2e707e116762cf853b0b39499641e878986de1e5c3c45263868620dc3bac81d0ee949862b683e283df07540f7525f8796197292ec5810b2d203e410880ea4b702d407b525984360a04018523f80ce48fa92bc335048d495601185c6a4a7181c210c3f708414946167865ca49f0fdc0398422a49b1d34408c8031021492e178838ca493086430a85c6a48f198c3845245812e1d2e3a5924390421c2a920c6630ff148fe1fb8421012e48f63d1881f0e1148ee010802701ed48e613f82d49a5337bc1858d288f7f20743df523780a2106a91ac5c70d9a19f42aa523390661e02412c3b707b51bfe41286ff24631f7c2c5522f872e1b4a916c3f5081148ae1fb841ea453207c3d15227841e0892912c0770159488e1ce86d28cf31b3433c522187ea173c22684088cf319e42aa521f861617440218226a43b173c2288624a43708440378333048a484e1ae8753103e1dea906c11502a947ce10383d30cc147c60c08583041545b61e8916ca39b)) (q (ReplayFast.packedGroup 6 0x18942e685cf20ee1aec83d40ed815610d423380ed20c641943ed925320da48a43fc87e720d61aec83740ed8bf601a40af92eb06661d6c3d5925320fa4c7c0d781111d6a040484389bb0d760d3a020ced30e4a01047ac8f5b01da10d47af925324521fe4944881d1ec63d843f38f650d763da2076c0a3086a119c8ec8f5c80831c94076804108ed1c5e2e78624808303b402087251f4a3e8438b84950cd641a238bc4350e2e413c03685f9084248a43fc92c3092a415238bcfa1268e1c5c24a866b2115044624a81108e2f10d424a8111066a3e7c92992290ff24b0c3f3909321221aec84a411180d6091c98885cb0eb642043d5925281db1c9405180ab086a119c076904b20ce418403585cf022204540ce86ed865a091a088d0670bf63c9a076cfa51f2e01ac07690730b9e200c045908c81db17ec0358f9d0b9e4cac8dc8803065a067408a808b1e59010639280a3015610d47d08f2b0dda210c08887170082413c3d2904c80830844076804107ea41c238bceb51d5e3acc92985cf24521fe49434041816201ac9a380ed20e201048fe4111886a02ac37680a301521d5c08881b50e2e3ad47578e8f022a42249444717820202c4758904f1e4a01b42fc842124da1e9c0f987169d6303b47cf4843a0c6412c0768eb08eaf41f482880ed1d6d1bb683f905301da3ae2088c1111d6a3abc03692e90bf2494c3fb92891d8248a475e832d0c221fe40ce87e7258600b475f8ebb0c6e1f92088c101108e271442186ed00d64d1c0768111022a06741968247262217343ac908323da13743d1835c8ddb413c03684ef0bf2108482c922920b61fe435d87e720ad0446058806b268e03b4794803d0dda0cb419a819d210a044437b87ff0c4a173484386bb21051bb601e934700d602c408093110eaa1bb4088819903e61d5a076c06b0162040492992890f4e0cb4955819b03e603b2795c725014602ac0548fa108ce3caa8fed2210f32198c374931102224226196819c9e570ffc7959089022a49b40ce83d123ae022c8ac85bb257e151c8fe50899e123e6c0da8fa29e574b341ff88451e5606640ce803107a2022c8ac92bf0a8e02fa795c843108e044408a811d1f3a42247928e8f1e5601ac058804125dd42267ce8843108e01149a690511d6e42240359338a69b3e7426491db138504f609e8120a6971734312522180824882637c5d708152dae5b58b8302c631ba5b5c16702ca2daa99cc0b125dd03be99c80eea68729849a18a96a693151c2cd53478bf6181c83f534587520f8a956c3cd04051c9697d92ad0e494d0e1e88202a6830ccc9444f27a0c23c9c83391b920c94cfe1798120a67b30940b78c06a55b4bec9568fa0a67715bc0f552efa5de488299cd2ab0de14c4e2b58f6789c2153424c4f438a8e165a3d2c5f900da01043d292208e4b1c947a18f9f26263e8a7aecf631eb63d747b38f590b9e01ac40153378b02081298fcf5f20fe418c827908300d20ccc2e68246a60713748b552fb80f647e2971c07b103d468624280be9b3b36746cf8554a0eb0f3c8d0481d86660cd47b347258e4a207402592e31f411c9603b9075103e207402887251f414bbe3748798a0eb3e8440e8051009641d4971ca2d259b3b4c0808e94a0eb01dc8fc907520fe1134838475780d603b4955875726224b3c2fd907e903b20747cd52c5a29607da95bc5fb04894a269298827a58a4b3a40ecfa1103a09ac7cc46778d9619dc364481d904e01dc7d1881d19462ab40da851f1e124a24652482780ee47e44135075888210dc83a481da56e068c0e18fa31da63e947cf8f0900da17e48dc84211f3a48a440e87f90fce3ebc7d584ab146213bc35d8faca56f01dc21886131f4a19a47d452af879e0d2a956cfa3087e3e7a953d15123094a2608a926d033a46b61e8919f8b0245628c9c6e507e1461e2b481ea904f209c83e8441211145ce2a284e28e4b1c9483e843720e51c96225843f20e1004e392801290671b041f8482788ae10fc83f481f8c1a10c240ec5f908421ea491487cd0ff214bc94384c50b92106a0aec55d02b9206603292a6902f1124956480d83aa4a22405c1d522e510261fa8408900717ec98f47f78bfe4b323f9c06525fd1fc603992ee8fdf0e848c347e7888a4c0a0b9c33502e5169603785a48fcb0ff495b47db80e64b8a3ecc3f7255d1f5e03992fa89b3083c26c41e183a207820fac1d303e907e60e981f88fab15bc8cf4223841e088a110c20f0441089e107822683c707440f141e583a207920efc1d103bd101e1fa8406881b0fd420641fb83a607ea0fbc1d303ed0906108824088470fdc211424584220912121c21104851f4e1e991928f2f0b848d647798f2e1de23a3c7970e8d1cee3cb873a8e431e5c39047878fce1e1a3c5c7e70fc91be63c586f88e2b1e2c38a47118f161c423b0c7db0ec11bde3ed86f68f571f6c3d547b190161ec238ec80b0e39182640e86088ee320743b84785904e1e12379c8270de51ece41987b28ee720cc3b944b7900612da3e8c80310311e0e40b87828dd3207c3744675901a19d2304c7f70c1116a63f985a88f731fc42d447b78fde16a229cc7d90a711ed63ea85388f671f4429c47878fae14e23c2c7d30a7112de3dc84b689031edc24047838f6612023b0c7b509010dbe3c3836e8dfb1e141b746f38f060dba13ec76104f9) (ReplayFast.packedGroup 6 0x50ee00a91f6a873103c23f54378666091aa1acd631ae210e46b451bf8bb6011c8df47f780e61fda92ac02524a946fe91691bf244d413e2ed904ea86750cc4dc8129139d50ce096812b136550c62e7922ca85f475436b52d58c2a0b3496a533d85764cf45a9542d894a3072a09c4dd282550ae8b49226a48b4914913542985a203eaa13c57d03f150962b183a30dad508e8a683dc82631d9c3c84013802604c2a10c48f055d48f60d684f12479507e0c386b7069950760ec81db07fa0144018541b8bba19329fac05927e9506638787ff0e2d4b6e30892daa82f016c948541580ce108aa09c31f02b5504631b9248a81f085c10c826ea81b0ff41ff847aa81717dc312540980ce501e0db8098a80b0c3419a8926a80708943a7870f241d4f5e2bb93d6a8030ee41ee53ff88060ffc286537f8ab64dfa9fec5830d6e064c287463b8d9e18ec2aa53fb8ada02f405a855506f207ba9fcc55d26ad06460c5819100614fde2ba81d10aba1e129fac31f05b94fce1fe8401092d4fc61e885830326081a9f7c55d27a54fb61e8817f04054fae2c1818104094fa62c18181040d4f9e1e8818f04054f962ae93d32392162a9f1c55d27a64f868e4858ca7bf163c08587218e421fa29eec5eb20ce106c9edc0db03e14f662a685470a1d4f5e0fc93d5a3c2162a9e9c39f0192078a9e8c24f069d4f3e259851b09a5439e32a90e6a79b050419353cb8bca19342de869e85bb17b411c42d985ba0df416c53c982864bb29d5c3ad27554f1e124834ea78b4afc16b53c3830a07329e0c56922f14efe89c86dea77b1da415e53bb85d60e329dcc3cb23694ede3729308a76b0f2c1d493b38dca0fb29d8c3a507d94e669cc8828a75f19549d6c3c70afa1b829d5c14103d14dae091936aa75309e4845411982324e9e33e84c2a3eb038c8fa53a58f021d8c14a476d8e8a1db29d1c3a91ce14e861d28e70a73f1594984539d87520fb29cdc279052d4e663df84d2a72f094c93f53958dee16a29c9c3bb0dbd4e461ce868d0da94e3e3e284fca71b08a4190538b8caa1b829c4c2f106494e1e2a3849ca70b179c20d53838e3e1b529c0c6a102be0d3a9bfc3db26fb45ec36b537b89c6153424e53798292138a9bbc569226a0f8c02980d3026600c28d9c39d23661b529bac4bd0241454e04f81cc8da3454c36853738746158c31f86d6a6e30504192536f84520c8a1f7c3a705c60fba9b6c4b90a194dae3428324a6d31b942cf4f439e8612729b3c1490649202632a8808a6cb027c13a480990121b823d2c6110f494d8e1e483e8a6c316048b6535f8c8a46149458294a6bb0f1c36f914903f14d6e30b842aa6b3451436f5357824e07828d9d1b306294d561c182aaa6a712e426f5351818207929a7c14f07c54d368d286d4a68f1e1c41d43ef87960fba99cc56926894c7e35586dea61b1b94396530b85da1e02984c57f0b311cb62b2859883731cb40dc47c58f8a20ea981c617085d1cb6399872ca423016490852f5879244fa977c15f0d420d32975c24905a94b962b491c0a5c715a40f74f6f810a47e2738c3c907d9393638e87429c973dbc726807300e2392a726cf6f1ce201bc7264f6f80c601940338f6ea47b01942238607013248f421152cd838649b2964c46d25c54aae830830d0e2549ee0239061237e4aea8adc07d22b548ae3038244a42304640a946fd8ba200e43858709240a198c26c8227256e0e6413c86fca41f0264005809a8dfb17ec03292b726220bb41de82c30ed61bf28fec08126411e6e01d81b70f364aea637c4cd18dd425601d8816a12717ec31250918bf64872846c4eb0855422e3c08763052d08861858220a0ef17bc83b47a38bb61e8a844c58322b142161c6867b8cf60bea841c05307fa137401880d502b542063e184f8a0ff0a241c6507d8076026283cc03500c24c3283bc05d083541ce2438554a0e30b2c939506b8e1e4b22834c1a50131419e02d9302a0cb021c9045061861a4182831c08524011ba630686e8a0c3176411350558bb648b231ec4830c79414e178834ca0a3089c389d21106b91ba6234832a819b1ba438980cca09f01141858226a09b01bc19993109ed301cc2fd85cf087649ea796c04708763cb41134f639e4e1fea7afc2f1079e0d327aec53b0a1d3d6e0bd81209e5b48143fd92868f4315142cb46fb808e176c796830b0f421bec1134f2d8992102a1b0c30b243e48441b04f2b8bf63ca690f85d1240d3c9e90282269e4b01ec97a4ef586664caa779c1411de30eb4777c56f07c51e8e023840b044e13143d144a180ca4c2a24dc49b0a7e1282776c60700e6198c97282449d830f441a64ebf8bf249e23d3c7a724553af603893089d6718e47594ebb87920faa75cc58b0f0a1f7a75bc2f106413ad614385c68083010412f8f989d6702dc1444eb18d7e1672757c3cd07dd3a3e34d84de9537137c0ac48438ade4d123d4c16318e91e9e3e687a88f4b46ac35c47578e6644ba392c06f25d504461e583ec81db184c8eb40418e4a18bc7d280410e4a10d40768eed1dde01bc2fd92eb06661d6c3d58247086a173c77884671dea4c2477940ed80821c947d08f9701da044483085cf0bf6028c21a8625241e1fe4836922924a6476483141118bf601a4055843525d60ccc33187f90eae057c0d7921d02220d3c83c84f315351d5e99590728223))) (q (q (ReplayFast.packedGroup 6 0x4632aaac6b703260d32a53c56d294d553e2be8f44aa8b0bc4a8b91810d9a5512a77c3210d0a048ca77917caa3b030431f951c965b32dc5969177196e0eecaa7878f0dce45dc1cb8fef29da5532aa3c1232a8d4dee2b5937a965b0bc41dd839707be1e3c8a88b2d26dd554e926868eaaa30bcc08a8320aa9f0f841ef83952a9b294c1ac8b0eaa970e5c36a55498caa198482155478182077a1a0c3410db955161789181079e1b3c12a554383020722aa0c69b02920c9aa9fc6110d7154f634c8231064d54ee0648e98aa7308bc1905537845e0c9aa9ac21f064554ce11d80e3057954c60a28320867303a419c552f8ac2078aa96cd8f2339541e02b84e0aa0701d403e81c6a9fb1a8436251779de653f417891772a0e0e5c1249461289a057c0c3952d07720f7c3c6878f22961ccc0fb857b2a0554b65a3947d15a153f68bb83972a5a54ac1da94fcaa5b45dc5f2552ba8fa2c3aa94c185084e1442a93d3912a4b45240fb52efa7224bbc0fb55238a7a153424f5503aa062cc2a90c21d298147d69d691f5284d547e6c68d8f2301547636b950ba34e4d3a9c3c53b270d541e3739177295553b68a8873322fa45c49e6c1232a1545de1cb8cb707760f7c3c7915107561b9ca8393ab22ee3f6c14e855729da4f32a83ccb7072e0eec1ef878f22a22cb43999506aa37155c8bc55198d9e0a0c1c65517875608d434c83228673074c8a5876906721e02a5ac57d2969545619d82be8e0b1c14086532f82fa4cbaa89c7ef168d54465d5947d15e9543e3228279052953f6a7e83deaa1b037c0f4550b8d0a5312a84d4e722f9541ea62812322fa2ca2a7ec78f0e6653f2a82c2350d320c9aa81d48117dd54065a3948115a153fe0bb9374a9fb2f94a408b28a9f745340fb529b89724a6aa7cc5630dad0d061b682b9068153de1e181f8a9eb1cfc2af91510dad45fe0ec82f322fd53ce2b183a329de0782a6ac0f329a94f6e0a593daa9e303a41e1949ca9df469c8b854ed8d0a1b52a75d159016a52baa74c139029600c2a73d19707bd52a62b594a8a9cb45341ef5275875a49d2a71d14d03f15386055815f0395537e1db83b916b1537624294aea9b708ec90b54d981824d3a75ad043206a199481e438787060dd41c38eb4a9af0e0c1ba8322a9ab03c401854d388fa123c23d5191840e46440ce4c81953a32040b28b70a9971a1434d94caa9a30bc4a6454cf8d0a533631786ca8d070bd434154cb8da61b54322855f17d55326124834aa98f18bc3634a75978e0d6453a4b2d8d0a1a6c36a91710abe2cb2a62c229064d530e17082aaa9830bcc01854878ad6103ca4384de86730af419c81f4a97f0524a3f47d98ade0eb43ec87d507c61f4c94694bd827200c2382c7050f253ad68ce8eb5071952ee8cb83e0a9733a647e681011dad52de17a838ca96b03a40fc547b82de07d2194d47b065152ce1c6919d0506171aa58d4231e8952be103915900fa03e2a56c02703394c9e2b7901f092607ba23fc47f264e11daa55c2e91fb552a62078496a307157c8c154a7829e07c2a52c69b28fd51a62b694688c7b0a0c31e54a382461a14a3f54a1876a1c7aa4fd169262152762bd81f8a9370ee40fc5499875e037c157549781d2058c0fa549585c23f6aa49d47d166952461e8838ca91f057c0e4548d875a1f62a45c16f291315ec0fb54878a9a125aa42c3ab029e037c0f8548382921392a40c56327a551fe20784e4a8fb46142b191a727a509562e386b104aa0d2aa3dc383056151e618b82b08d631ac435a85c69d830bc47605477875a0f8aa3ac3c510114d7e1d1935ea88b10eca2253fb83aa4fea9bfc39726fd501e0329406a813111ca045403807e500a796c5db1e59519e228932aa63710ec98d528d802e4a32a32c69b28cd4e2e1e2938aa8a315cca284257810e095aa24c5cd281550f62ec943ca6bb15f49ae5371875a4dc29abc39b26ad483e01a920ea6df0eac9b744a188ba1282110c043044112de1fd84b684fb084c13e46eb84261baa3c1c3f90f0512061fc84808ec30fe43b053918afa519298fc3c1263d4d3e1d19448a0e301fc8385055808e4152915c07324554b462af939098df114c9684045808a31ba966c07725991f662b6934e80e301c43ec5473879a467a3eac1d50fa91f4e0eb87d2a8e30ea40f640558bd20152942c05d250951b61e3914b228a51b2a37c3cd27d151b62be946503ee1a840af850ea8d716042cc546987c607bc05a91dea8cf0bc493a5465878e1b7a9b5c3a30ac61ccc8a881e126d645c2a31c55f02520e8c0f05461849249fa98fc579263d4f762b793dca8bf15849e9545d8afa452c8a281f7066e1b7aa2dc5750b154dde1d793768a6f15cc2ae858a8677451437086dd0a6e0cec3c04013816200f400954598af605940fb54578a3e163a1f9c5770b1a1cbc3ee864f22960fcc07181f8a8ab162ca29c4330dbd514628b918ca5d70f3c975544f877620229bcc69b26f151360bf83d10691512e1c1837304520aaa9aac3ab26aa4dbaa24c56303c5511e02d84db27090cbe2b781ee854b0cbc15e405580aa0a9411c54458076173c40b85f90b9e4a1c01d87fb0ff2472c914840b0a36505212bc61b23ae160c12b8206a88700e42e88816a56f019495b47a3a39648143d1472b88e61caaa20c077022a070c0ce543f8c26196aa1ec311044d) (ReplayFast.packedGroup 6 0x57543618b7116f629941ac86e71fdd1b0eaea95d1165a1b9cadb8fef14ea460c642952b0d8631a28c1cb2d14ea5534a469183193e0d6455f5183877e0e84a2e878d104608fc8c18c96aa9b29d4a4983bf28ba1cc4a40954d1635575e1ee914d2a9d575615295d3874a4ee2ae8cef3165a5722ae7cb3128fa2fbaa65c82322e11b0e5e38645072e0eec11f878d0f1e45148a894cb0dae14c42af86df18fa1a840a786c304ce0c9aae6c28501aa4682ae5c3b507b10a3e14786d2ab932f94a3e8b28a927524c5f955c782ce058c5cb55c58c9e038c16c46d98c8a1b62ae1c4b92b83103c8ed55bf831e4e5aaddc6e7218108de2f2864c8297052c11b8326ab57459437055a58436086416b559b874219143f7957da5161b4aaadc07524b555562f4864caa731aac371553785e21a643498254a4871b3c92155358972544e2b5840f09bd54462da864ca9eb45149d654db831e062401854bd8ad6455aa5bc6cd296d482e2b5920aa7b7005407c53bb8ade0eb49ed528d89821552759c3ad029654e253aca7517a506ee19b81ba9aff0e4c1ef4d7d84760d2239bc741011a06f2161d48d075a07542b78ef30faa4a34a5e42a5854a1cdc1d68b2d05861b9c1e68c272b4a198465b8279074207541e286450caa470c6be8d7f206e03048458eb3277552f6a5e9476a94f085c10e8322a77b191432a8e309c9b1a1409193ce900b0f44aaa474383aa15bc8c743398d3615b4a7a42c3854a1cdc1d68b2d0dce1db461395a307420b0c17883c928ca0ce45cd8cbb0c8a157c36b88231056452c3b38e4d2a1e1a14a9a433985860e8413c95a30e862e4c32286550abe4ef441186d685871cdcabc82792b460eb41d082c317360ce4322876310464e6c36b80c10abe529c65d42c3874209e432286552a22201441182c30dae1dac298883927151d0e0748742a5df15f41e3914b228a4bbaa48c3210bda0c9236cc3a1052e4a2c36c53b185e252429b8d5bb29690a9659682a5295549d6acd823e87db0c8c1c6821f04ee0a52152cb2d0e6e0eb4ab5876d07da0e8493a8279054a2e6c322865526e24ef43b188232a264ec436b53bdab4645143b495110dba0afcabc86a129b54dc632a827907420dec1e4832316e2087ca8887632a1d0a9639b83ad2ad60fb49b892752b46556c59682a50ed949d65968737075a55ac3b683a107da4dc45ac8a85186a15f4322927507d64ef4606957d1e8a1cfc8a886d70aae157c61694f5829e455a9dec2f12a4e0964191527586f60f2493a8c0d185a53d47a253b18182157ca538b9287db1cdc1d6956b165a1db41f68b59173609e4ad183a10c8a1954a9b882310561da43b38703058656aca8943eda7622cb439b83ad2ad61db434295bf054b0a941f64e4d874203a413c81f903ea14c40af86452b1e1b6411d93bd10450a96ab595a307923934074827903a6068c1d0957902c60a9476c8f4900fa49c48f381e8ab7f30d41d0857d078e1914369882322964514aa781f727223034adec15f0d424c029d8c737075a55ac1f893b1150a568caad53b18e6e0eb40a093b106f60c8413281ce8edb1db45d555bb8e8a0dbaad6c0c123854dc69b8837b276154de34286d90abe1a6c5c9549784de09d403c91ea9c9b52d4a4b8c84820f39340835515809a0552402c6450ec62014ad65511878a1da4a8a5395828a54da39bc737165108fe1dd83de847b08fc11e9394877b01f40cb4341877a45143b983410f011cdea8895a504f2032439b5511965a5442adcd17b07bd56de3738fdaab6b0f1432a82c2ab670f348ac55b18ad6125aad7c735011a06eaad6c7ef2b57040433655a98b06064c10555a7877a0f146424339a2960ce4a5a8c84a6030bc498055a5965a2f9239bd4810e6e1d9c3f7476d97e655dc5a34743aa4e52d411d876c854b1cfc3a186f30ed60a92ac0c0c92b01568e1e183c517351db63b682bcab43153c2a084e0a98709fca615131a262043aacec5612b3954be1ca952ea2ef45dc648559f8ac20e54acec12903c1566e8a694b4ab0b087cac2559983064e5aaadd55b1509565e09493ceaad70f341f646158c2a1972a93c57d078e0bc41a5958f28971a840af9526965b2cb4ab5944b07963242a25cb2d28963242acac3a322f9512eab583cd05ce512c89b8b3515ea564eabb8ad08d0712fc35786930d0554961e3857d2a4a4eb2ac8cfc5066a3fba8a4c3c72291563e1788348aadf0304ab7558d840e01f48ac558ba28a4c7aac4c545040d54767d88ed705763f52a77d2730405512e11483ab0746512ca77936ea897158c1d18383289654748ca556b965a55ac1d583e91921561e02580aca90b15b4a42558582460c82ac1c07524e555e6abc8c0caab72994aad8abeab034d3c8988106aaff4e4419e8fb2aafb30346188c3516b255ee2bd83c7263e05bca92557996e23214abbc3c32ab555d681190250cca40820dcc3a3037245f218bc317071955ce254810caae320b439c9462aadf1ce49a74ecf80fe020c767556d83563a22ab5cb2d05ce3242ab4c077033953b61d194ecaacf12a438d810ca29309fc16a91af01c6193c8a49426846b08d49aa5565879a0fa2ab1c3cb05ce44faab0c4350c49557e13a826f2abb01e4935555b8caa52d48a4d14927592cb61eb8b2caab315e49c54b2da26e2cb28bad4d722e9555e0af918d8a36)) (q (ReplayFast.packedGroup 6 0x9c01080f4ac1b495401580f4ac0b0874016802303320d4aaf4c02901ed19fe33f82fa8bcb179434f52238ade04fc91155dd82f25782aedc39706aa4b448bd8824ab5b1a6c9b35579830a01d40e6550d875e5432162c3a707960b8c16254fda5a232ba8f4c08323d10dbe1e0836ea96b0f14a5a5439879e576a146c399051a0c3417f95dc862b1adc0cc417587220c520b8ccb702e205d41528fef28723162911c0db03d505c61528c5902ea05c4abc83d71fde09241c8835b2bd256dc17083bb07220f7c3c791510f1a451496895ad168e191436b92230a621a14a7e9392ab5b2adcb02837303da32ba3fac2110fea090aabcc17507ae56dc0ba817107ae44dc17454dd872e1b5aa25c6af097e142a91ac61724694e8e2a394dca11709e41cc86f29d5f0ea47574d8b86ae0c523b6c6610c3905d60b8960d02ea3242182c3cf04920f1c2be946128960d2a0bac59f02e20ea4088817127460c14abc8c2702ea0bb43b683a10c8a09e46c5908aa7474e8c0b84175854a05d2845d5ad2115583e13c83a1238e1bcc17f950eac1b32441d4956aac170d6ca5d9356ab8f571c55b55938456564a787c1271e1d58261aa9422ac0f193c8d7560584925132b01c7ed0a9a56aaafdc3551f8d57ce05e95aaabcb3e6c8bed52b22f956ae2b5849f2b5612722f8c22d0d2e17c225dc029004603d21b6c4bb07190af61b682eb1afa0af2aebc027004203e2ae4c089038956ae20784ae86870d5c1a155a38c7e0ab28ded1bd26ad564e06e82a8aa731a0426082faa8730d5463b532d878e575a17cc2f9069545261708249079e4522189c2ed062546be1708249079e46ba97bc3bb2b5549d623580aca3671b2499686ca95eb12bc80f4171ab9205c457a91b2a3eb0f4c2dd85c10cb656928d9c6e72929465e2b195fe993f4bdc1364c318b76170432d4bffa29645148fa4b038d1a157c09591b295eb05c416995c895a3193c36d4a858c5e50e21b7c5792a7105c665b8c27150a05c4a6f82a506de2c0c5b2839524e90dbe0b88a8529be0e441b7927515a10dbea6f839107ae1b9c1ef96030f1d05c665b8a85054a05c40bacb65232e2ffa0b8ca852b92309c0b8959305ce0e9c1cd95a315ea4d3c8be80c106de05d257ac731229605d6a5a8b8c82e355dc5bd400982ea00240b84a85abe60a945428305193e2bd45ff8c35181a30641ca835507ba1e343c791450e66454498f9501186230b4aa4c56b20df45f48b881232bc9327e54295f3054a57ec59a8c8518c2327c1aa86e7072a0c141ec878f0e6645f48a8954922e21a1418886cb04ce41baae7d1710d42573ab01c2a518b255347f75601aa02469c96855bb8b064ae2542ca85196d5526add95491aa92a16af986e7150957f61d195fcabff0d6c98a9356a1d308ac0528274950b2a1487455fd906a20f48b1d54d22c557e635b86c8a1d357cc15290e915ea2ffc60c839b047e56ecaa4d54d0f1d43a632a866121d12a16af982a50dce2a1459a8c3518c2327c1ce85631aaa1e3c39991512a9a45f49ab917102462afc188817f2a912a16af986e7150a57cc37382a502fe57ec57a8bff18320e6c1dd83df0f1e1ccc8a8954d22fa57e48b855fb854a3164af995fb16520e6caa6878f047e3242afdd5f30dce19543309100abf3048c1889549a0de09940e54a85abe60a947f7954917fe2a141ad8c18abeb57d465b55f78456037415655f58caa309aaf9d5c92be30b9c1e691a2a4c7059c93155ef85ee0d32af6c4470c0e2062af5cfe120360c347d055df84de577c13955e9877615f48a783df01c61e348a5914503ee4e449d6815f0d42193c83a55e784d6073aad4c60d0b8d569e1e895a8860b569c60683c118690a4e1828292abc7092483a53c5879e092417295e30e8a20ec9c893ad0d42193c9e255e385ca0f1c2be8a7503ee038c0af95e325d557963429156abc70e0ca30554d87465532af0c2f728c112ee25e84bb05f5450612482e5079a4502aefc04f05b9498e1e086ab24c64c7aaeec789105e1b4a163c2c7257d576e8a5914525de0e0c8fa42c584fe20c441a873f23e90b06162836905810dbe1d1856303a21cfc3a291510dae45c431f8309055e09dc1b755d98cce1b5aaeac6a10d915746ae0854d1f91573e34286c4aa9b1ccc8a8917d061e45c22f8c4170be154c62ef869eaa570c448b855018736158409681e0a9271e3cae548318746158c3999151106147d61e391f4a91701340a9545d877e522a418d34f10621b5aa13c60b0d714d6639981e0a5eb01d407c5197854a55dc63051838d2e171a8bbc40307fa137a759c4911fb92f4e1c98294852f0e4c14b4b71802a0552596c32500b20c8a117c22f2a612c6e2be83c703ed29d61e394268d8715ac24f854d09cd0fb62548ca4854b2cb4aea82a50d860bc41f695bf27e20f4c0eb86e71b1e0924a30834b03121a845f28c9114ea0eb4759919d071a0a144cc803094eb524cae78b1b077615e49ac46c3abaa1b9c7f7917718ee32441ac8ab687db32dc36182a5079e2dc4596824917a60e5c3738d8f1b1a0bc4a938a75047e2d1c1d6878f0c8a490c8e3903d046e0fb25e9cb7b2a4e327a53acbd3168e2deca8083a114e92f4e5e992ef16370e84398878d290208fc58d4bd397a62fcc1cb83b907be4bbc3c64b718d860a9417292f494eb465c11f46c3aba2) (q (ReplayFast.packedGroup 6 0x42d2215c6bf19ee10ac2d385a52169169e2d3843f0efa3a0c13190b08efb1cac22c90651ce5169e85985a584c64194741442b99ee1afc215901e8a0f06bc2d2442b8d7e40ac35f842b087e4042215ccf70d7a1afc407877d085638647138dab08b209a4670442b8d7e1af467b8ce3101e1df421a88211a9a5abc316860b0e56141c744908f0356085c83b84c50b4a0c3c2158f3e8a0f1afc35e8cf719c6203c3be843510423534b57862d0c1606bc2d384591f42085c83b84c50b4a0c3c79e842b88560ff428345a799c61cac35f86bd19ee203c3be8435104235341fe96af0c5a182c737821720ee13142d2830f1c8e10ac283c6af0a0e34142e345a586660d743bd85a70cc61692407d127224211643958e8a8efb5abc35f8cf7086a20846a683330c5a0c342ec872b19f2106c26285a706ba06bcab645a78efa1dec40786630b4d35367c78f9308b21cac7284d058906136a67cc03300b6440c9554ce399ee0ff421a96af0c5a1af430586bf06f21b343678e291c82386c2e38459087e085c10c94a719c638446d68dc92592208418686b71a9e0ccc4934cf787fa18b430586bf0922447c3748cf719f20e041bc86cd07121b3c682865b0b8e38ec10b8219091e0ac46d68dc905be38d414882bb11ed33e667b911f086a2084b5786bd0d7e33e471f8d4d1c4e06bc8328dc71bbe33841358d5a9bbf0ccc01a92ab1bbe099c6d54cf9886a447cb59911f086a182ca1d4cf7a23e124435f8cf720ca3b1267bc4910d7e3b24b578435223e208474981af19ee1af47658cf906665acc019805d25563b0ab59d2130c5a1af4305841b091a121c26d96b2a427141c9ad511fa23e09ac35f8fdaa23f447c35f902b088e404288fc6bf1cd9443e90992ce9d073a0c88791130886447a887c44708b2443a741ce891d0610fc73e5103a2063a240da8e46a20706dc0d88f3ea1df43bc88791030896444a7a0c30b061a3d02882c45321c939d688184532225113e2278e751d12112c741444f889e11642299104889f441c227911ead7700e495556b9ad723a2421e9106ad7310e42238e74a1df43bc8838437223d43be20e843f21dd421e843908ead6f45a43eb56b580ea02b2b59d15708555ac635b8196812f00e404b56af8d7e3fba927c607249d43be8828439221d4136877910920f63e0485481af06660c341ae45a78d1e169c826524da49a089a79bc3111e6d480e03d9202ad5b4544a1256aba9ce44bab54c5170a6d4efe1dd8579277e593ab53c56726115a962b38598ad4715dc2c68433272158761d4961cad43153429f84dead3f15fc9b643eb874a59741f554538aea514ab4ec56b09bd5a6e7d09121061a43f25b8c02116e15a6621e81ab222620847c95087a10e10e483d569782c60efc9ea56958aca455a194c3ab04520ca28e2c5630b0e47148b85693802e005405395a2a5a7565496981f6ad234d5c9699458a4c70bb4931568f8aea0e5c2c687dd0fbe45148a893930daa1a8434286c6a6cf0bc49b3568d872e19149be8d7ead17183421556898aba275a932c27924ca4e2a9ccd2d10d1a4e62b43c39b03c15a161e29454ad071e541f0540980725022a3dc3bf28f553fe09b94fea8cb0eb4a3256798aca51aaa1ec04328794fe61cd93f88ea701cc3a943f3878e0fca19dc3c1067550be2ad942e8bbf0e54b3c42358bbe08d2b40c6b70a151bd62ba86f50b1559fe1dd83b7076a303ab3ed067064156e6adc909cacf70e8436a5679a62a078a7adc1351eb559de2ba85770ae62e62b11c0e92c4559d62ba857713dd59ce2bb9230ace30ee4a2c566f810649b28a1d36b269e0e0c8a154f781d253dab36c085086159ae00f801501c147868f0858cacd3186c2e35667977e55ec5e85665a5de208a518ca770a522f7a4e2c9c5137e147c51856638aea1ff2b30c54d0a7e138ab2fc8210409514ea29858cacbb0dec1b88322acb7163cb2cc6ef07c1139e34d84e6aca7085cb2949c58a522712b2bc4dd093104f625e813c837f02440df53b183ae4ec2b2ac39503c5594e10d82aaaca32084363564f872e08fab26c15f0a21271628e89c49eb713047ad5635ac6a4052b25c601243559262f0841aac8f591c552851f1929591e2928517154d59161dd905cac87471436a564187920f2c8e7405780ba015ab1fc9b50a4a27aaa2ac57528a958f61d69521064a0c8c10b94e8ac7715bc24b5317842e4c5ab1cc1490b2158ce10b9632827b0bcc09e4f5b85e63d6ab1bc3b907bd1a7634e8322ac6b397c22a8ff2a9670eaca595633843209b2885d10b2232112473f56319f360a447f3562fa04217e480251e1a3c207da9eac57727aa07dab16c5d12c5701bca1b56298386081a02bc3ab00ae016c194562780fa01fcac754c1875a07548ce94c1071945ee8bd83e0ab730aec871505d872e56e4aa54ec79d8e0a4482e56258b1a47840fc562387864f5ab10c78b0b1d587e38283e0a95b007ca5651838d22460a3b2d39b0eca4e2aad1d1dd039d53e61d1873322a24d3ca7c80c12b45571e8d286d69903571c640561d8ada07bab06c4bb2c1a171a95fc249257e4baab0dc07d033158662f48238ac2f020c8f55615a50a08e42f48496ac2300e4af6528986663d5a1ded611077904fe06c813f03d13b5e21a92889caf3a6472b80ff1dad4f6e00b93daac27005c00a80f6ac23) (ReplayFast.packedGroup 6 0x22019c515006619943058d7a80e336e46da848f1b7d00ce031851506be17dc30580331b7e34d46e085cb19ea18943fc922900e2336267ac44919b3330c6db40338c1617dc032809d0cc61fe40198d471a8a4b0c2248cc31a7d182e367860a8067019404e86630ff21d6c38785f703561fcc17e8cd91006026490792c30b9200cc11c829f053a33c266cc1ab00ca02743ad870f1a7a117422487da99871b3ca1f47db9c0a37e471086131bbd0d7e133851319ae332c661835f0fae336c3098cd30fb6111466a47d78d9e199466c860b853e55521afd2b10cc61fe428986cf0d9a085c6ef8cd119ee334c1ff85c70bd23364332865b19b5018e28a82670a260d7c0318cd71996330c66f85fb0e4a185c3318ddf0ff2334490e8cd480c70ffc3678553071615242a082170c1636f469a8dc500c606ac30b92351bbe17b46da8dc31a7a36ec67a870a8c1701943eb85f30c2e38bc6a5872503561d6c331870f0ff2182c22e8e249a7b115483e47d780ca0ffc36786cd042e377c2e385c90bda1f5c6a785fb00ca50dc3128d3d1a92350467a87fa9a9f1f5c6a18dfb1c5a06ac01d80990e16387467ad1cb18dd1f5e3eb8dfb08a638723ebc45d08aa37e21afc51504ce0e141c083490a260d7c6ef8daf1c96353c3eb8cd719963bd466847d79a9e1f5c67a4d4f8d9a350c6a58d3f1a7a371c35c84eb08464af467b47d7866606ac6a787d70e4a381a6a7c6cd0eb21d6c394870f25660264275803b0d7237fa67acdbd1a6a36dc6da81ab0b9e42521afc5131c96145413385f306be36f46658d351b6e11246a78cf50e11353e0d58449241e02646758037053a34549fa8dc326961fe467ad2291d7a36ea1afc5f30a26392c28a826706be18447178cdf1a96383c224872503561d6c331870f0ff2182e9078099269633d401b8e3d053a4fd4695435f8be6144c725851504ce0e141c083490c3a0d7c1998cc31a8634fc2248ebf0c150d7e2a4854f0a1a17cc98886630ff21d648f685ab04ce144c3678e350c160d7c15a82e10c9a353c7158cd719b6199466c4d4f8be6144c6a78cd7258633626a7c5ab0be606ac40c8d4f06b938d62f985131c0e38d49a58e110d76383271accd308ba38121afc5f32622198c3fc875b0e1e1d648f6872904ce144c1af860a9c57144c0d5844906ba353417e92849a9f0bf401982388c17330c6a184492696353c35d8d4886bf0d7c21a934086bf38d43058cdb1c5606ac22492b306be4efc638460b8caa320c3058c709c6b3014605860b89e238742248cd48a2b144c1398629042e0e141c083490a2609cc2f1860b0d9e1b346ef85150b8d38666d98d3b1bc61f6c6f9451587fe36bc31785490a9e0ffc28a838507020d244a48983130e1aac6f98dc50666352a6d7cdaf19aa381421e8df89b5f36bc66884471bed36be21c845319a5182e36786cd0a92182c35c93ff0b8d144e1328daf086a386428993031c75144e2898e191b5e099412d82691c7e371c21a8e271c6a381483b8de31b6e34fc70784f3102a347c26e86c69c7f144c6d784350a92153c28792fa8a27144c6d78e1904ca37342288dd28a2709946e9838904ca38fc6d78435009e17bc28988211c3209a41bc84571ba2123c24882af243208e271fc2651b5e38ec70c4e1b9c3635aa71dcd6b1c6b11146e94e279c4e10ec2228df89c4f38142288df69c3711146b94e1984d209946ea4daf84d209946ea8e1904ca096c6d74e138c2e142435c4dc99ad601cc6ab4daf8cc60e041c28daf1b9617ec3928d371c261fec8e58dc90696377419a809d259e373c6e98e1b1b9a119c6364e1b8002013c8dc91fb257634642628ddb063e070c93b4dc99b96384c3fd91cb24521b3c2a9838b0a92150410b8dd324a6373c1ff8617246a377c2f485ed1b9a375c6e48dda9c27085c7094e1984ca096c13482170ff237546d78dcb1c27384c6ee8dd30bf64d2c6ed86cf2122373496187e51bae18442478dd90cd23742709c5fb0c4a4b0c2e78dd71b9a377c2478dd31ba24ba43348dcf0c2637626efc6cf0d9a085c1fe85ef0b8d37262e984c7080d371e2fc85fb1b6d36ae70f848f1c2535367038dfb087a335a682c04f04dd33e6036930e99ef173c21d928683d30ea40f44ce3898e175c3474ce189de180c356480f8caa1cba3cfc4ab01d21d3a3bec3b90aee1ff23bdc3a10c8a50ba3a7c5770ab65892393c577285d169e1d388308b4b1ccc8a8878b089f05748b8442b825256548e496a8881b16041e68206800b1afc002840d04c63f12206c6bf08560014206844f04c242d42298e728a0f5ae473a8e7c889f1afc2158005081a4414736440da152098486740058d7e10ac80086bf0d7a5abc215844f086a114c21c8005104239f488b82690bae131c843804720c21d3c3cf840c800b1afc35e96af0856113c22980050a0e09a473640058d7e1af4b57842b000a113c21c8453222e44849018e8a8a0f1afc35e96af0856113c21c84c70b4a421c7c5830d0a0d169635f86bd2d5e10ac22784c708a6169418685071ca209ac7bc45a58d7e10d4305842f1cdd113e21a9107224e113cb5c8e89222600ecb4c88211f260ccc88292ab04ce423a227c26b21c9001621a84a3089e43bc134826b04c64b2441084eb0b4a4394225910920f641347c0877b066601bc0d78727000a4aaa2d2d0a90896))))) (q (q (q (ReplayFast.packedGroup 6 0x261e1dd83dc9277128c1fe83ff0c5e11da401c567100521a643482a51275260e8d3942492931ccc8a89595099a45c240bc685024653ca40ac3fd1fe9200e20083fd27e6126431f87db81821f5ea8594248edb0ff480046378c6e18e416d47298bb2011c9268ce2812703fc04946ed80ce00e49224615874219142ad86d68b4f0b8c2d346118c22408480984412009184e3098f4b09e6403a309c4f109de3d52264c4c91e22131c78f44c9899613247fe46118c16405422290028c17115c21f90068bdf186436345ed9d7a34ea2f4c3a30e3e50922f1c46725f5172e6518ca718da55ec5bf45158cca382a289c2b5256d06c6033803703620262216c6cf059a1852205c655194d01c67028e1d088236aa004c071042e002420585e90c36096412e8dd51bae1b3c332865b1bb101c60388d6a88171b3c36683ff2cd10d7e2ad968e80e3144c6638071001209746bb40718012096436786cd0bf2112403883fd0bde49241af92c30816375c2478dd0881719a46ec435f889217e4033927880e3019c98d800904b23732031c6cd0c320d1c35c4045a39650c2004c045001235da022c629042e178c0198267008a357c28986cf0d9a377c2e380631bee00ec6d780710d7e3842038cdb71c1e495c3ad870f280e3812031c54907020e142a78063087a01c41a58ddd0c5e261c4a486ab0a16260a038c063087a15042a786bf0d7a18bc26f897d1c52131c720406380c637fc35f8e0080c736d492b875b0f564b746fc40458012144c66b8267199900ce36786cd07fe56a2004cd5f0012144c30f827300c600cc6658cd10b9e3da46698045000201ac65f808b19be0cd40389093086a1f5c8fe8cda80e3144c66f85cf0bf61b343fd87f92396204c03884eb0d5a33543398451237233742058cc10bda172a038c0850a260d7c8eb40458a263da466985fb0d9a01143fc8663013a4c4466f832d1c250116289909119a900ce031803300ce4c6c6b2403380c6144c30f82731abe002410b80331b6a019402292570cc61fe4038845d1bf101c62fd92c30c1637f2022cdf70d9a37fc03885090c2e20842e486b9086a1bb2019cd5f0012173c22a842d0c2200cc8e587fb0c4a424c6e3808b1b8900ce6af842d08aa173c019870f0ffe424c28a40339abe10b422a80330c26370c0228d148c2701943b68d3c8067173c01d845525b213140048d5f085a184410b8059022a145403280331a7a068c0ac82311ad61b3c2a9838b0a9215041ff92351c49184622a85cf0bee18943fd87f92396198c92b85159b8631bc6dd442d88aa173c01d842d0bee18943fd91cb245910b62f684550b9e1b3c2a986cd071615242a082170a2a0ffc2e392350be618943fd87ff23961c3c96c842d0b97131418f869e8a2b11542e7803b1b6e424c3ff870f00663812216cdc51a5601940d88d3c80e31b3c2a9838b0a9215046ff8df707fe48d2031cd5f0a26187c139806300e2184c004842d022a145430887290b9617343058e328e5300d42249093102e1ffc0d181b70e1e1d4c83c807d1a01184e21684dd0e51184630885cb0b9a33cc24a8e328c23357c289861f04e6018c038842d0a2a112493e45159bbe36ec28a803519d60a749fa8dc30fce1fe491492dd1b8a18446e08669092236e228acdbb036e184c40b829f0b9a4fd46e1442d885a345401b860b0c2510b63b6844900ce377c21692d7089200dc6918d2125d234ac30886691a4d10b63b68515092210b2394c44900ce10746ef85f30bde187c28986cd20ee1a7c23e82fd04520c7c248848f085a184c394876d836e06c469147298132206438682b523da1c5e95a82e88c2736ec6df81b70b96205a28ac44925cd10b601a803719c901c603185130c3e09cc6af8ccb0a26377c66a844525d2337c308807080bb0174a0940639bbe144c30f827300c6334c1afc61300e31f5c66d40638a26187c1398d5f1bbe101430580631b6e382403285cb0cca382c30880711c1d018e6ef85ef07fa1b3c2a9838b0a92150410b92350c26018c0b9ce370cca40ea031cddf0c2610140318e311b82172c0328071900611743ed4063880a199433480711c2a495c248875b19e21c3c01a8e1f00671174a0340098a2614541338009199e36cc6f38d3b00ca17ec0198df300c605cc6f087170ffe1c3c69e81ad1bc905ce2898ccf04ce379c03180650d9e154c1c585490a82085c1fe85ef246a378c75f8549042e0ff42a086cf0aa60e2c2f792351bc6144c66782671bce018c2fd835f1bde05cc14f92c31bd10d7e3f38de482e7152410b83fd0a821b3c2a9838b0bde48d46f193f51a3a00dc91e8de480c711542248de11bc6185c6ef40338a2600246678db300ca34ec28a82671bce4ac43ad86630e1e1fe4019806308ba3792031d4491bde4fd468e803720d100ce28a82670012379c2898ccf053e37a403184490066378a031c6a11c3200ce66186651bd5002628a82670a261b3c366821700c61a841af80331b7a350c03283350c0a495c0d587590eb61ca4387876d1bf600ec04c84351a9a0ffc3f982fd085a05cc11680090b8d05ce16e82391c5a16ac8468172885b005402c8d25085a20523b6c2671b7a495c3ad870f0eb21ca40d583350d42377c004928505fa1fca004c2671b7a019414e82e119de00d49078093086a03fc681876d01f602040f991f909d6) (ReplayFast.packedGroup 6 0x12ac3fe43ffac8e0ffa23cc01925510ffe64b8c9b0a362aa21fecbed0a4a29da00ec869003900be27b9004803b25f439486030b7e007445a83fd118d007623c8dc70b7e0074447802f07fb156c31783ff07fa11dc251968e88f31a142df8479114a156cb2244798b7e156caa5882d105e1e2c3ca912b102a15c42ba8e1308f2256a40acdab0b19053e255965a803b16fc44b801d114a37542ad8397252a23cc65f87dd0fd21f043ca881522560f841ef892512b60d6c1d98941029e0bc412489ab28c2201490b815f135e232e3509450912f156c1dd85751b791bbe2ae945b0dde170a447c8a50a4a26aa432c4ab0b1d1d5e3ab87de90bf0e441ad83dc909b1adc9e34743872e4a522e1c395130d16fe00e8966854f038ca8e401d854e44dc00e44018aea4e2a150c3c5101d007600e82a685130e7cace402f8c06223a012c2e51b8100760128869080215bc1d4802f003a0f8cae98158805714949ef4025854221a42008e010e8615bc1d485bf005e009400e802b051203e444b83e302b2170c2c192ad276206722e1c02b004a03e44cc88650a4a217c77045b1878e5162200d48d075200bc2e184011ce20bec2d883a903aa38042df802b079a3abc1c682e5051116c608885b088030ea42b681d51c02463c6638e11281a4ee415089990ae221a420084a3004a00ac07c889712121dec426890f119655dc47c49098ae2100425182a113320f342c183e904be374428f877b121137463018dd107fe40948028ee10fee3eea70ccea71f520a4481b45b99d3e3e7c14890088b6316e42df85c30b62583442f8eea9c2b0f149324e138aea15cc4d74e1188020a842574e0b83a60f1c9b848e98c8a51d2200ce0b003a00ac070840107fa23a4b1d4cbf997e162a705c3fd11d2126a703c3a926c5380670385491c020e048ac885f19f9381e70083890702374417282da9c030de41c08025005646d407c4dfd8fbe377e8a8861492371bfc36b48e38712377a42fc8e3123603a442f497d85422662447c97d0a4a223a6fdc3a51d7537de1e0872e9bd7571c9d64de7877235fa474c5bf0b621932432c86511d137861db83de9bbf00241554dd9878e1bd26ebd0932482090a6eac729118d2476004838906f20b8c1554865923a1e7c4324dd18b7e16e432d48bb85c622ea6e6d003202613c47a64dc78ada45da6e0c3a907d136fe1dc839507bd36f61cb91cc9b7359c48a694009b5f156cb4b4dab8956217a3bec55d072a1df26bdc55b072e1df26b1c51f02ca4f52201c6ef07b9053e0a784029a9f47249fc4d4d87865a426a5c3d102fe414a6a3c69b2905350e0b18f049a83132478b44e784f24d7a201c3fd080615b42734d3f874a4e2269dc43d1cc534d61cb93828e3f0e7438f92d09a4f0f241a44d25a392163a690c3c50de9340e255858c92ef409c7f1830d1f4521a6301886912ed34063ef8cf7a2a24b4267ac6a10dce1b12679c15f225933c62ba939299df10cc2c34ceb85c6466a672c69f0d95338e3098f4e99c315fc2864cdb879a422245dc3cb2471180e45d8ce1088a336c1fe86031fed33861fe8cdb07fe3fc266dc8bb087211441ff8603200d33362b48598917722ec666826b1f9d33661e993e899af14ec1f14ccda0420ff4666843b1fe933361ff9004933f588441649958072418245dc3fd1176265421c84471cb526561ff8e5d11760ff41ff84531fe122ee1ff83fd10073fd4802843d1cc11db62bb83bf23c111e61ff84032d010a9e39488ba85431ca4150856911750a8640187290b3a1db466685bf0b7216c41ff83fd0b2e497423b865b0afe1afc15082a72082267c4ca86670caa40ec7ec93bf123619341718966854316fc2dc865b07fe0ff423c9005201616fc2d883ff11762654333861320123f2c966864d05420f8a153c3ff07fa11e42df85b11176265427784f7204a3d3c33392cd204607ac15383e2999b0ffc1fe90132006165c23b857f0d7e40742778994998f1b048bb4803895a1db64bb83ff07fa1db466394351005331e1ff8d6b0876180c6bb48039006331c1ff86030c21331e20084030b2616542aa48038eda0ffc808843920551db63b683ff07fa3332394c72907fa0ffc7f888030c063fdc2228ff48e53200c3018729087210ec810472990060ffc301900708a24012301c3ff198e180c80886c1000a403480790051fbe19cc2298e5d04d23e7c18687288c07331c21c8603205533468b490608c07331c21c843d000a1b04730902720523f8c301826904c63e8c7dd804700e60cd4a4f9060998f0ffc1fe90011fe21b040028ffd1ffe3fd47ee86730c06111c72d82631f6a01cc19a8cc7262133367f8843f1fe9331e3ac87d119c1260e4c19594934f0bc41d5938c92e7084c10a86f28f3f0f0c3cf48159aaa25ca401c8151332200c4bb498d87a6081a4a4c3a512770bc49b548159276158c666881507fa1f7c3999151129256549a79171284a048c06086850c7e1b0c4c64815902a24ec3b689770ac6100c6639171105a1ce43c59595024657044d38ccd997e1632663c8150d0a26342b5917690d30ffc1fe862f015611ea40ac93b0eda158cb008869197e16343ef873322a256548b884cb102932fe2ba899e8edb32fc3b683fd0b2616546b28d63231d33060919594997f0ff47f94803895a200a49dc93b12ed31be39a87bf09a1)) (q (ReplayFast.packedGroup 6 0x94417e841f0c32171c3f285c912b64a1c02d87f924523af4a0a84231a66332402f806d24d20d1c08a81c319fe53548f3441f8a9e154c00485490a8236740318d990d9a1b1c2f590670d3e344426281b50f4e14b2128c173098e010c2a78553001215242a08d9d00c600cc2f680710c3e0de41c282510d42142c628967d0d8d094600e8173098e010c2a78553001215242a08d9d00c600cc03882190d9e1b346d486190b8e172420f4063801213ac27784f11b52018c6994043803a00cc0b985ed00e2086400486cf0d9a0de42a483850a9e174421685eb20ce171c19085f30c32189428587fb240a179c6298c51044e09440218c390d5634aa2f3c01d006617440b980710d9a1b3c10c85ed085a17ac2e390670c32131c28a88c71bc60c2c68f4515924a37ca216c01d006605cc2f682190c3e1b3c366842d0bce17bc2e3442d806617440b984c700e2187c2168de91c1238cc2fc9287061a1fec3fc920524521b1c1138ebd0002351421184eb00c510b601985d102e6131c2f68071085a1d2c4ad85f9250e016c3fc87ff24521c3c75e8d5f061a50246a48cdd010621a2216c009070a0de419180330ba205cc038864504462ecc90288e30ff610b49438514898f17b40388173006600246d08de50ba2131c70292870ff6481490f8d2320ce388c830803919aa097c6e945ed80e205cc01985ed1bf247bc0048da10ba222d470245ed80e205cc0198d8f098e23e46b2879b1bc617e42e89445250e46e466787fb0ff234742fb92290bd91e6e2e8927b0f362424a228e0d0fe61e8a484c5d119a622d694387fb0fe7472c82a479b8f3635aa3d1c7fb28161aec707479b8df617442fc92870ff61fe49148ebd0f36097c68c479b9a5e17de08a81c3009a1e8a263d1ef02e501c60b98033098e00cc0b985f723de187c03886651c4210b46e945f7888a115c8f78e03091e382428a842d1b9d131e8f78e2682e700cc30f800902e609c21b0c3552b950916981850c82e700cc6c7824511f217443cd888f1ae61aec0b98dc51b6634542fb921f036a46e43a6920506c236d43e687fb07ae01442f586250dce106c2228585098a36dc263852a82e7357c3cd888f11f235cc68785fb0ba2487c0da830b23721d3490291ed0ff60d74849833508ae111435d8e0f1c2e37fc2478cc302e51e6e6b98d5711f2357c69785d10a92153c199806f0e4a519ca1b8755088a481490f86bb0a1e359483392fb1a3d131e2758f6e848b00cc00485530a9215042a78909048a36646d08d93098e256c4478d33066601bca3394371b36115c2228fa11b3a330c2478da50cca368a263c0091b32364c6d084c71a6606bc19992a4898f00246d38da1070a0de4191861f0aa615242a0854f111e138c68884cb189e111436388211b390916019861f098e1e6c447895b0fe61b1c41082451b86132c68a47f38a82153c1c2888f09c6256c00483790646187c62796510fe5091601985fb098e1e6c4848009070a0de419187f32126314c3fd87f9240a198c1138223007e0e843228001048a091c9cd82790caa0cec3b147f380120e141bc8323071215042a78e2708ae11140288e031c1a489424781c31c12138c68f8491099633b415892828f37187c2a0854f1bca36ec3cd85fb0d8e208470280731e5a37e402892250386138c6919385243e387c3a48663048a199415a86611c41131e01984c700f6187c99286c6898f00cc70d8d6b1abe35cc6ab87f11a5d00ce6bb84c704d600ca3cdcde5061a388a3a5ce0d061a378a019cd771b1e131c01982610e961b0466e474b999600246648ccf0d9e1b341bc8381070a1a1418683230e961afc66f474b803a1a8419a834b124e2502019cd77098e363c13080090e96368401989670f36369a019c0091b2636641c48381070a116422984471f42366c6cf86e91986178435f803319fe0b7c6d2834b1b520aec19a89128f3700246c980651b32154c2a485410a9e1e6c6cd85e10fe6367497486bf1b511fce0048d931b320e041c286bf00660d2c6d4833512891d2e6bb84c71b1e098401c88b512ce1afc4d787f31c4a37cc3a58dc48fe700e44be86bf135e0e141c0834b00120de419187f31bca36ec186833518711fce004838506f20c8c6af81b713560c343f949af9bde388c6e18e3d280e491c92b49ab9b860c3493d892b1b6a1784019497d9ae6357c01c897d1c1a36dc3a5d0610e96501a4bec03900ce50243858709240a48a483092cb0d7e38f24b3cd770d82363a45ac8b51ae6111c6b548b59aee18b4366860d0d9e22d2263cd77098e1b34367801d2c662502263cd771b1e00241bc8385098e1b0419144c79b1e35dc4b380770d8215042a784c70bc2014420d886909c5131e03b86c112fa153c2a084df1aca360c6b984c7189e10e49008d6a92cf363c4be86bf0a9e1524287838507020d346e58d371ba6259c6ee499986b24cb24bec6c10012372c6ca830d1bb5259e19b84f31879256e004895b1b32369c1878d1092b734a418683111a39250631492fc924b00246d4830b1a55243eb5b9060812f019404b4909801217442e68da691f300246a948f3996a1954612440b88163072463c4ef083d1f9e95e87e6916b49548fb48a5861a24aa447c04d00ee21a60e180ac902b0dc41f1472987720e542ae94e703c5180e1ad8db88b7f35548a694b489ef) (q (ReplayFast.packedGroup 6 0x1714014832d03aa1adc35e86bb262e330c3f9838d0d3e15b40f381eb0e320c041a847198432085c21a840f0e32354c7d98f971e163eec37d8fb48e333f948108fa51fee1bec78c43518112086410e834902be0d2c350801b004602b41a8944d12fe18442518491021e138438c871d0a8a452c3c88599130a235c58d896e930b593c478912d136125fe4c2895d277e25fa6a9c5fb098a10d42078d5323f64caa6a9cfdd1f3a3ca478841e7898a086400d802303ce070c26e8e971d423a8c0568e9d0bf610d48fd94669987086400d8023042e15041bc8d531aae35dc1f185d10bf6070c0568435048e46ec6e484671ac921de7eb80290036008c07a8ea901c2238c6c183011fd60ba410b8fab1b0636042e085b3043608741e7838d0c9a079c81c8f1f0616191447d4531919e03a448844d98f1a14c4962446d91f621dc09388aa860307546d0424181fe39b207ac24101ea17042d982170c9a58c2120c0f5048223dc18083d1119212ec0748ed88603090410c80f51f66085c7cd85c10b660874196834b069211b43a48663259e3f7c410864d060111b601f922709b217647f286bd1fd5090610b80f51f3608647d985c10b66087419682b5079e51841a582410eaa4814112864d1fcd0906967824304823f7c2fd800b10423f942368e58914f0d2418ac315069503d607a89008b733924204c1af1cc10c0647b84350b8216ec10c8217065a18bc486865d0caa40dc7d48fc1205e17542fd8cc30c4903d610c821d065a03d4180834b0692368c10b88a70182006c0118409015a20842dc86450432085c7d38fbf1cca4b3c3ad870f2812408a6d3cfd30c8f0a447cc4409886a032406082190046085c01488b71b4e103c04585b91b520a447cb8ed31f3a3bb43238799081136a610c8023042e00a47d38ee51f7e3fe4776879920a9369e00d802d0ade202a6d1c5c10b661932453c10101fe17042d9864d0432006c0118217114e0a447cc8f971ca63e8403580ad04d611c47d28fa328ce3e72453c2190036008c7328fd31f7e405c056826b00d611c4816902328ce3fe2180c0c10432006c011821707920f441e784bb05d209b4a0794b908ea02b207ac0c904320874a268da3114e03d4180958f24fe0f2446288ad0b7e22ca180c0c904320874a2688a7042e0c041908323038658cc1388da70d7a0d2a6d3c3c9079e0ba2180c0c904320dc4a9388c481eb368c0648219043a51344538217115e03d46d3815f0386061c460857b1b560d2c3508301118a229c0e9821904360f1c0fb873f0e8a20ec371864f211622b46d482de86030c0417f8f089b57369c0af8399114e074c1d983cf03ee12ec456873f01d209e437983011d99369e1cc88a70432087410b927f097622b446280e904f23b4c17f8e0a81eb031c6d180c9115e03d410c821d289a17046d382911b5639a411b8e649b5703fc2e085b31b5219347724da9804657a26d3c023042e00a46d440f5842e0864138821d289a068c0118029061a3e5c72980ff020a3b4c7d080f50dd20ad47cf95ed1f45368e6d180c104320874a2681a3018e008c10b8029065a4aac6d38da99ca603fc07b8ed29b4f086410e856f267607bc0e18da586e20d226d1c0c1275616cc2e293c90d3e170410b8fab0522193481c4da187920ea48ce4d9f81ee0f3c16f4d9d90de032443b434385da0d0a6cdc60d260936562528a2c8bdf12ac4e042db85b617bc16a45a78b4e1f7a6b5c2db2b4a1bf26a4d42303ed35162af87849a6f0ee4a7294f69a670f4c8cf4d2f87720e5489d4d2b894e163a0fac15f03e934a628f858a9a230ea42b492e31a220f8a358d1592b1a1ac2691c57312cd347e013802111c5346628f85369a23103461e947299ff0e5c9be83de99db15d42ac86ff8dfe4b42269c5170966162498c84d299bf1ccc8a8906e99bb048c399959499ab138ca0b84de99a716043e94ccba29644b2664c3bb198f0e448cb4cc38ff61fe49028663244e0004988473787721cdc0fb4cbf8e664544aca91890da9326e01c806528564c42409d0610ce61d2440986ac992f0cdc199909e814f3ddc19a8f6a8143029c050803098a31adc0c38510987b02d4029801c987345641b881ee84ab16d417885b70b560952554d4bb27a526be04091f8935719e426a869e92fb407477481031cd5259e2ac858a928320d441d87330e8a25024a2c823105a452c39c894183f2004eaca8013269d2496259857309f50e161c2837900120c8434f491b8afe4cc2484d1730e59200604c88012891007600e915a91f30074b4948e3803a58f2463c01d296522d600e952090d30074ad147f3803a53023f2c01d29d11f6600e91828f4f0074a6d47a3803a4cba3cdc01d2a6d0b0e00e82c28e9700743ec46fd803a53521c3c01d070d1b3600e95448d630074a3445ef803a50422f6c01d26ed095600e82548bcf00743584191803a06422e3c01d23b914b600e91de898f007492c442d803a171a018c01d0061107e2fd80650ba200e420f9311085a02641ab8f63212510b62e8906a883f17ec2e8931c812f019437e809684a301ec9944173820648fa038c0711cba10e472d407188a6111c7f8406d8ab615d448d40638966017e2af939880870b94373403382e647bc00e84c70bda01c40b982190066187c00486cf0aa61b342a485410a9e010c6ce85f900c6) (ReplayFast.packedGroup 6 0xae643e960110dd091e094812b115d08064b7835512ad07f60c384e882ab091c10d821702aa0dfc10088af070a24a41da81fd233a36642b185e90bbe18fc0608291056223ea0fec2b9040205541c28929076a22bc1ca887d06fe00b400d815304320f4c488893d1f664a4c0fe8ed9056e0aec1ec833b0f190ae60aa820110fa0dfc016802305710e160aa820110fa0dfc01682470436008c10e8d5f071a0f3415cc197119e058c7a4420189ce0ae41bf802d003605540a98247043608741c2838d1e1e0802128c39b2bfd080646282ed04022c0c45e4201a4c6230425c87ed09720ecc2dd8023005a1a1435d86c1262e080412884e10a76145428788b3079a065a100c023005a14442858201032d14561ce85570daa10c6417879510bd0e162d985c50a9e152468e895b0066049c1c286bb118a3794ad092630366230466784670a150ae61bf802d003605540a98247042e21bc2188887076a0ae48ce8d1d1b320c441a0c5631a690ae62188887076a21bc1cd81d105da0dfc016801b02aa054c27388a10a2a0f4c43d834102be07f4ae5878d0ee61e0419f85c10b760adc15c8ef924a23bf21a0c87b07360744176860b0dc61a841a0878d10491b8e1cd81d105da085c3718f39068241b4411952a8dc71aac19e889d1e0e04b4add88988c17086410b8f2f209604b4188889921461aec85295bb0d56227228ac887076a21bc1cd821910e615f4a008d490f1a4514abf44e786fe3fba218c86f07360bb41bf802d004610c41d983cd0796065c45088730afa21ec10c88450976382ca7b80e90e8a3bdc768883b05720cf43714431805a006c0aa8153048e16cc2e2919d0a9e256c1c295c100650dfe016801b02aa054c1238023042e0dfc0cb84e7079a467430587130616256c21883350a2a1aec6d6471390fa06d46b9460b805a006c0a98d0e89cf139c1ab8355110d139e43e835912510dfe016801b02aa054c1238219043608741bf84e7071a182c43e835912520f346a188ce8c1700b400d81531e0a0d5c1aa8887079a0f2c19987131089139e68a83331a1110c610c821b043a085c1ab83550616221c6c983cd07190dfe0aa8219042e0dfc1998337034e21f4187830b20ae416435d905a86ff055410c821706fe3d64185887d036a3dc21bfc155042e0dfc1ab8355061e0c2c43788871eca207435e86bb281e0444173887b09ce11b21bfc15510fa06d47a742478036008c01681d703aa05540a98247032e0dfc218887d119e058c6964431805a008c0eb8247032e086410b84311b62365c69c8d1b067a0c446f88ded0d7637d2218c219042e10c41858d3106663642218cd130666341a1bfc02d048e006c0ea815502a622044588927024e3432123c37f03ae091a0aac01b005a087410b832306421a6c0aa4301895a1672123c219004600b410e88a683cf1744123909281eb086400d8023043a085c014832d01ea079c342871908620d24180832311c60c9c1d280e103863a5474b80ad0bb210d474c826b05d23a8c15a85fb1bad091e12387fb00023c9a180c301125d14c661882de88630c0438c808903ce1a1407a821707a20f3cb2e893d119e14c4488810729690c0638c81e70d0a03d400d802d042e00a417e84310156182c070856f06021fcc1b88cc302b2103c9a947f38432087435b834a8603006c014821701ea079c30580e1005a008c38c843101561fcc0cc868506022084a66804323e92086256933286030f443428023005203e4a57919f0a920c0437394cc8fe7079c10b8219043a0d2493f83d10fe5182e74a830d1d3510c638c82190036008c10e8029015a513407b821d0432079c38c801b004602b4a268821030e21dc10b868512ee057c10d8219079e0b7c32782d505ca1c64135821d06961a8401185bb0862006c056944d011203d43058305121a25bc4d683b91bce15eca7d460b91b6235c478860b07761b748a3810e90ef085c3f948218432087438c801b004602b4a2681e7042e49fc3f9c4bb0fe6237c07489168fe73b641868ed28e33079c07a8217043209b4138821d065a18bc38c82e9056a0f3ca30834b10421a8435b87f312fe261443b8e551f76111c7db49859fc63f7c2238e5890ef085c43b8e5d1f3e40140db96ba90ef085c9678755240a21dc7d189951cc121de0388447087e124472f47f38432085c74a8e971d363a847218e9f036e584238cc2190036087410b8029065a0f241a583490d7e208473883a901c23a5474b8e9b1d42390c74f830d036e443a0f3c219042e079c1e483cf0e32261419680f510ee079c1b885bb0b66086400d80230b8a00a40568ce7069e072427486bd20ce10c43f98ce901c2050434f4ce99d2e3a6c7508e9f1d223a8c74e84510fe1339e4c2801b004602b40d1832d01ea079c1e883cf06e216ec10e82170386061c19084310e26330c74d8e8d1d3e3a54185910e9987006c0148eef01c11c4e25d8219042e3ecc7cb8ed50e263c2a4c2c1e707920f3c31782e9281d1fce10c801b004600a405681ed038603847488e971d423a7403794671d3209ac751471985d209b2389c30b0a61079e43b80f50432006c10d821d00520cb41a5834903ce03846748ce7071a3a6c10b8e9500361af475093171d460d44746831d03864a421a8c30b243e06d438941e7843208741a4834b01ea16cc00d821b0046)))) (q (q (ReplayFast.packedGroup 6 0x87410b831506e210c41918833281d029e2ef86e3014e3dca371c33d192e425a2efd0bf192e3dda2a5c3a10c8a1294a1745438ab659ea28ac57729ed141e294969688630c541e583cd0b8216ec2d9925f0c9a10c446488f10a2a2332218c3150a0e0f2c2bb8431121a23dc9c5883b0e8a52d442544318b8216cc32685bb062a497c28383cb086224f448885158c8a439a218c1d3062a0f2c1e483b308620e844ab892305da185413c9232886317042d9864d0b760c5492f83cb079210c432290e7122510c62bb81d3062a0f2c21889168a0f03dc18a83cb07920f3448589b111de2554490893903a615f4218c2ed073a385218ac31506f20fa218ac31507d20e3c1d283a9086223eca0783f11156086410e82170dca1afc485890d069623f41e085750ac618d441a87df08db1b84333858c8863191418acd5b233a0ea41d2801b0052503c07085c12836085c7528fe707e23e9c6d386c111f60c3481c4197843608741d38d5b0719055643e812d10dd03de0cf86e501ee04262c096a481ef067c08483150862006c014819f01ee0ea4070802d0212054c0118217032e4a4c43e88451b3a3a54746830b1d3503de0cf86e50212006c10d8023005a0874738851502a603dc2a08543071a0f340cb929302a903de218801b00521454070802d0212054c2e085b30c9a067c3728e710b76086410d80230b8a087410b93090b32067435c85490a9616041c680f723ae30c41e585071e3a38642364515833e1b942ce8e71021216ec10c801b0436008c01685c5043a00a40ea856925ca145498484910a92160435c819d06020e3407b91d7186202b41e5850700e23d4c5b5888a8a0f23cc3098fbb1e9e4cf47704431833e1b941d3821b042e1674173965309260aa20cfc19f10b50f6609388bc85730de41f1407180e2200a0cfc3d90b02075c15c85bb0046159c2cb85df0066141c8fb819f097241cc218419f87b216042b385970bbe042400d8023015a128c44985b3005a171410b869f02b21b8c40583e301820824071810b125e1c7494b8791033e02441f0895c8a0f04241ec85810036086c011802d005230c428345df89ce0f62283c507033a0f4407a94af05c235aa283c581004600a499b820707a603e2273c5670b024792218d3530d76246a1eec4ad253d0f664b18109112616ec00d8023005a0f641ee8567253e12b48fb84e702b21b8c1f1838f0bbe0f7a1eec3dd08610ae608482190436008c01482b90a2a160407b8c310a0e44d4971837105be0ba4180801b004602b472b4507857214542c08569261204242ce83010922258c00d8023015a16ec8eb892f0a0e0f7444545158ad24c240ea8109003600b42e2872d0b36056440584c307c60de4245855485731c642c0872d021200b400d8153057214541238f228e33042444981090b3a1b8c011802d0036054c9cf819925251b8e01681090036054c2d985c50d3e0ae428a86e3095a106a28ac9690a2a24ca371c2471a810ae608482b91131196e2b38f428a633ebc7f7833b86160cea084c851042e04241cb8531125e18d43c783d907bd18d639991512a9a5792084c109103a4d844288217072e14c431a94f90f1e3554489891106aa1b8a31ac8510a62158c1cb93610b7617144a583b507be41743c786850e66565409181cf039209ac0c086b90d8d14c60849137116d042642d8109281e0f6e10c821701ea3f6c7e38fb11f321b0435f8fd7280a3f62084c8510e32216c10c821705d218d413880ab006604241ed83d90b8216cc3268397042e0f7c3c785df0e664544298892f06aa3f9c7cd917d0ee50f6e10c821b004600a461880f705be08061e7894a821302242e085b30c9a0e5c2dd821b0b8a08740eb858126c20f4c699838d27d2081c07183b10d7251042b4933303d6128c06081090e3a1e4410083bb07b518d638c82e90c6a17042d9864d10a20e5c10d821d04d618bc35f81cd039e00cc32d886703ae0f4c0c0838d0762050c43b85df040324f410095cb12ad21de1dd85df07b70f6c43b88fb06aa23f243bc6452076252c355899090cf07340af83d911be0f7c3c6914b1636266a32dc219043a4aba31ac2190436008c01680290cb609ac0e681cf0c6a51ac98481a11862367a32dc5c10b7616cc10c821b0046171401486cb0d921a7cb3c939f0cb6367c35c48518e32258a40ec2e123e91c6642d85bb0b66171437291930b3e1c6413586cb0d921a7c9cf80f50d711fce32288c88ee7191445547198dca167c42d8023005a07340e7863528d64c2407a81a08e27191432a91288c6b006c01685650ad2056a2efc78f22a22624968892e8a63086410d8023005207b48f1837105d203dc298427d8c6a09f218ac219004600b410e83c9062a177a0aac15511011b8ea7c94928c17086400d8023042e327ca0745df843208746934515917a33244d444e78afe008c016936d2d62246a1eec1a3005a008c0cc821907220d6c1ec83dd0f1a452c8a284e711d626b49d68a75265a4e4432780e312a61a8483a88670b7e247a273c3d907220d6c1ee878d228a068c10c860311e2498c2bc955911a64e4c46686a1079e5812218c1a3005a008c0cc8219043a214449488cf126e24f42df957b122249fc49343438d560d0a1ecc3b9077623c21a9c219043a0f440c986b706a50e161dd837f88624b4219dc30d29e5) (ReplayFast.packedGroup 6 0x1c24902922920c241141108f2120ce1194929900e8443025c8198fd91fda09ac735803900ca1e6c04c870d23da1c2c902830b0442089c14585a110320ad438b47ab9fb209ac735803900ca1e6c04c8709245213ac9279209201d1e6e0db9028812f025c75584950eb719ac81d409781c636143ad8e6b08b6041433480968eb717ec2e880750f36403c220875b205202ac7f687f11e523d5479081150ea51d6e02880ad1fda40a42fd87f11e521d6a3cdc05100ea17ec2e88467015a3fb481484571e5258ac3adcf2103863d523acc45920511d5622990288df7111c81445f78b9e099412f8fed1f5a3f0cb1586fb21223d5479085f70ff51d2e2a385451f92551cae040058d8a0014365473d89724ff232fc4ad2b6118f600c80150339182e1d0917b0dad13661dc8d7f09b25a32106c20d27f1180e1ca91cc8c030e5ca7245dd8f1a0f7a2ecc3950f1a1e3c8a58733225a06a40f045a38a2e2492012c3cb004912ee1c8860288470e94ab5440386ae498a1c4c0191a3d0e1e1e4921686cf110467c421986fa08621a4c6490c790a362359322847b0a441464211842208f2199d58d23210af61b382bc854f3bcc3a54243879e1e6a11ac3a12a1d088e2ee823484330e241c342018806162a0f3c2b50b8216ec32f90430caa266a0d0c21b1b1e363410e838d042e0ea41d288ad0a622442016c2191f8a079c824802d02be0cf41a781a0805b3fbc0f39049033e08647e28601042e3ebc1d9833504861d543ac92050fa206841e883cf119a24544918b1b005a452c27581fd0f1a1ab443d8d7f10be168c11141a183ce41240d0891283cf067c10c8fc50c0216ec2e282a7065a1ae410081e7251108060cf864f0b8216ccb5782011d6a21f4a4a864c854f067c153888710f90a9e01682a70d6e244a153c397033e08647e2860107660ad41e983cf034241240f38f5704020ccc4ab88d322764e42100c19f0c9e0ecc1b896af206a3ad43348665264e17a445b41e789d61424815901100e648ac3ad87ab084600142229034834308643508349040100b610c8fc50b76008c01685c503ce0f4c1e781a10d723d5c824833d12a613cc81541e7872e067c10c8fc50c02085c7d78923123e19449df883f04321a8435586a312261fd41e8834f0baa1764466815f0da61cf458d419f9862410c10b8c311f5208641b8821b033e0f341e583e5062a0aa41459653097612542498ee71ff6406415391bf0952213a0cfcc3106e21b9c07b81e7033e182c45941e781ee15a41f182fd042e3ea410c8fc1043a3fa419186c10d7640bc8129041066a079c21a845120ce3fea453c5c10b76497a0cbc197062922961dc960928b905d61aa82ed02e91df61ca83b90aee1df41ef810129c522861e582e3032d22762ba947491330e54b5548938ab21632445c3bb2cc5221e1e7894290fb245432a896e901f12ac40748779dbe3ee415d901890df22b432a88c49083067c4b143538a2e4f52188c31120b905560aa8928841b1ccc3ef8d1882ab0554262819f116e24e4449886f0fba1f7c8a591450e664544897881d02461a141a989370ae6083443e9671119e0f4449e8219043a4e4c350834a841b15cc420820d0346221c46783b903f244b4034816b002521be44984c5111621dc34294f310de2072445c219003600b40918153225e221c39881fd119e452c8a28937225a14dc2799391127921de449888b0e62452c43b835386a612e48ab86b7119e14ec679850e9117224c2628395225e222c437c84104320834411914b10de068c44381fd119e24dc1dc857703f244b4034816b128921be411914b105e21f468c893706a6233c43781a72259224e2ae8395124e0ed482e83df2d561a143c7879302461ccc8a8878b1117552443bc877126d220628e853690ef14dc28e947f1255055645b8877125e00b400d815b2c0222040aa488784320874a2641558aba055444c912f04a21ccc1dc83b50fbe23944a78d1906a62682440d60104320874440954d06aa1cfc3ef894f03fa51344d088e50a6e147489694e112f12206b0083950432087444094012b962394a26894e91030e5410b86350f1d21de0cf88b7127258044d246e38d0a1b8a429c563072a0f7c429905c90e70ee4b46486f872a1e5439d94012b2a21cc09388ce90cf00a4a5748538d0a1e3c66e8326833f266c45b83d7033e085c4298685064e048caca87330f1e593a429c5632c89182e10e821708630c8c40b832087b7048c9ac4349ab224122053c5b30432006c011821d042e00a430581a3281e58cc31783db05fa550420d843111c6597419381c30692214405386bf2d5e001482f90eb219e49ec8724851803600a407088b110a654ec47e44318432085c36086bd2142417c86090ed219e0cd42ed804720a10f6ea07862f042e219c1ed812308621afc428443188621b12433c6c11fb50f6ea07862f042e0f6c35f96af000a417c45290ea87b7182ca07963304323c340e1834f014e0f6c42948519f323f5c7ec8fcf1e1a176433984cb0622554ca1e46479b4e3a943238e9886ff0dfc1b38b02908b0bb458148338aee3d1240ec55b2a95200e1ca93152b3d1c6653a95c527591b8e09196948bbf45142ba86e083bf03240ef43d98a4a259a123c55b20b9055612381551131091e12383d9126510c610b96af000a24ac7a0905e862b)) (q (ReplayFast.packedGroup 6 0x6c18a821b074e0304b29863f1aba065c450819f0fae21ba00dc8b712c6006c1ca8023042e0f7c3c794f90046029a014d65d2c520c9a00dc155004603d400d83b510a1006e0118315003600a447f88b3053a0384a9d40f580460c5407a821c853b008c2e085b30036085c014884b01c21934323421d90aa0eec43641558046055410e896f078e0f1446b91f51229087601183b3234505561d980231aba008c45b83d70b7616cc2e2821d042e53e47cc8d5b0f1e231c1f0833b02a9086e011821b042e4bcc18a428d9e8a4534895425d9bbe1e3a120c2792b6908861c888a483cf15d404c41b1872e156c25581738c8a455207bc3c5101d03be1e2855b101d02c62bb8d3680bb45148a5857d00ba07da04cc4ab0ef5025e17686f2805b145c8e64023812e00b401188410dcd008e89b8022805b008c04b8099042e363c6c685bb0b66171410e88b703ce00b4463853102a9026604b802303aa0ebc0f3802d2a59008e01185b30b821934077903c8047025c17480430132006c0118029016205cc07b88e3291a2434342890703430eec2af905c82e702c404c8645072e006c011802901ee0eb447192e30d0a0304369959b105e0da43ca8d7e8163025c4b1409990b622dca3e8900812f025c1d383a9074a0f9c2d985c10c9a085c81e86450ee614c447d40978b8216ec2d9809701620b9404c919d0cba0b9c3268173119a23c49de88c882e7152443340998b8216cc04c8d7905ce193204cc1d701620262077c645120102c617281f3012e216c2e085bb0b661714b0680b101d233ec67e919c816302c449084ab0aee1dec17388f681631b940d0409985ce1fca04bc5c50b6617041e685bb0796583445383e510b60b9c326809711e2233438988c8812f245c0748f031e021954322890c80cf156c67f4061a296451458d805da7024e42022ceeb04823ab201dc0f301e200c43d395e080733414139403780d202c40774035807200d47ff803720661144814403980ba39ac01d900f00ce00e201dcfd9006a3ffc02e8e6b007600dc8199029012e17cc2fd85f51f8641047f682cd010e06dc8e791d727e250a47748061008a34f204bc0351ffe00dc81985cf263a40a402e8e6b01323ba4040817303623aac04b920e83633f6402e8e6b006e40cc83892730a263f0a0b9c0351ffe00dca0c9032813340a401b9033006a3ffc2e7906b00ba39ac01b9033006a3ffc0308d3d012f06dc7f6406599ae081a022c0450e1501767ec8037206600d47ff85f7205100e601b9033006a4c6c7ff403780723fb401b86fb1f5900de01b805d0e16472c03240938f1219d2032c03520aa3ffa02ec7171f8600d47ff803700760a7a01bc0350eaa3ffa01ac037206600d401cce6b04d63f6201bc0371f5a00d4735828d08e2407401c900f00ba1fe491483671dd2025c7e1825f1fb1017601b8fad0ba20a3421a8039250e403a01bc28d006a39ac01b805d208a13749fa831f226e02ac0ab405d851a10d401c900f0bf240a402e8f550fce3af202ec0351cd6017412d8fc280bb00d4735828d006e04540e1805d208a173403b843500721d4c807405d89ba1d4201cc0351cd61cac233825c806b00e47d680350df640ca01cc035206640a402e900f08ca41947e190631eaa06b401c870d240100e601c806501264072032c037006a40cc02e900f20ca3f0c032846520ce411401c902908b20264385920520c23fb202ec05d1f8600d438b903280bb00dc01a90332052111c01c85e100b6361c6c4923d0c0e3d5402e901d092211bc24784871d56106c81d84db0baa089414894030e92326c37681a30cc60cb407f922b1dd20ad40ff83bc80bb00e4303817304423ba201ac03503623f0a01ac28d086a00dc7f6841f1fb23eb410b805d006a3aac14e93f5208a1734b158f55187a124421a808912fa1e6c04d405d8bf60a3421a80370e121c3c33187ff0e4a4d2c7aa9045022a4fd489b805c806b00d421a829fa80e40a20d8cfd90362403c8148fed036e510c12c8fac83630a34231901d03620a34231901d1fb24b543ad428d8c3e097601b90670d8d06c63349040806f3fb40d8900f006e40cc814825d1cd611747ec8f21051a3eb420f8f2906a23f0c2fa832d20820b348e7428d806e40cc814825d1cd611747ec8f2104b23f0c2fd84a10e1e1ffc961903b053e123c80e8669236e41020d8cf21205209747358037206611740338fed258206c212ed02904ba3eb41468fd9006e40cc790825f1f863cac7f6428d806e40cc2228457201e4074247828d20761994820425d84ca3f6201bc0371fb105ce2218172806f00dc1358e6a806f40a412e8ee91e42022401b81b304ce073c7d68093203a25f422c85a1201e11944df40939dd201842488eab01261c2c90282250fe1168603080950e1248a492982611f850976790825d00fa01d4040807f1eaa39ac8078fc3006e168212ed0292412097480746fb84ce3f6212ec6fb1f5a09a4735825d1f863c840d98037088e4b9a37dcf210df63f0c38bc2611fb11bee7ec826b1cd61bec8078465103e1ba480e8fed0eb21eaa37dcfd904d639ac110901d09223aac38b86fb28061fc6247903a8e2f06cc814470d9fb209ac735803900fa02047aa900f0b4348f481442219fb2025c819826b1cd61d6404b90331fb209ac7358fed0f3600e403280990e16) (q (ReplayFast.packedGroup 6 0x13ee260818b02724cfa27cc14303da488c9e4837301aa53fc19d803106e2540c10144e787a60c54101405d8492017226ecd6f1d71133e2ad858a88bf085c97643dd8dce05c21a1c3a9079a1372082c3512881029e1e680a72689040e4cb8011933a040c1a183f507f61c3c2bc84f903a2158427d87bb08be004428c83dd09ce1344267815f0d56048c0968685081a235469f88d0802315e42f387c302060d0c00888dd081a057c1ee81050a36251c9b0888c88bf1c3c2bc834309f215840e885e70e7e13ec398870d0206004422f945d2a02251c9d0892c88bf13e41e3870f0af20d0c2b081d10bce1cfca2c84fb0f761ebc0ee871707ea0fec1fb851908be0f7427384d10112057c0b786a10246071438444f99172159c391870f0af21c3408183430022128439288dd0a3213e2392c1030ace4d1409187230e1e0d0c00883f507f6074c27d87bb09a214644ba47238abe0d0a38bc1030dca128c2ce44f982060d0c1fa83fb07ee4d141d481231ce213443dd87c109f613e40e986ab11a91c26081834310e2220c096930110fd13ee1fd83f90af21eca1a1c3431339139e1fd83f709cd0d0e08187090dca0d0c2c084a10e5a22fa1a1c70f0e121c5c372801107f60fdc39188dd11ce22a4a4683a928e22344738887511aa14840b383c106861ddc27d47238e461c94a38898a8e4b1c2445c4723878e1c3c38487170dca00441fd83f7112a262c45c897502ca0ea429084fb291a39c43e48931129a1de41a1470f8e1e264a38bc70f0af215f446184a111d91c2638781030e1215c42bc930d13451c2608187170dca004438483c703a20fec1fc85630f0a1e1c41a882d2b9e1b7a384c1d107f60fe446e80050ac61a14384471782061b9408443dd8af20f72387c70f0207040c4b247138dca3332387c6e50afe0fd48008599091a1672386c1030dca25921eec3fb07ee0f72385cef3291a226a371d1510e66565437191708e131ecca6546fd8afe4ae237dc21b0062106427040f581ea1b762799390867b00cc2aa410390ba004437e8103133a25d444a8091067a1b744a683592c3e038c69989190cc219547f446dd8b0200444ba83f727e20f444c9958d0a4247e4802433d8df62384abb8919051a253419e87091bce22e489b8902867b1e348a5914516364e440af82c18d424f1a081c103133a16048b683bb129a0e5c1ef878d228a1da498f899327d206049f583d323e6038c48c86550dba0b0419a833d1ef91c266df88e08dfb12a44ba4103933a1bec47081d30d9a593c2b1855f0f1a040c8a5948f16351bee2be88e08ddb185c1954675a53a1434359832a8b9b4f7488344e78bce4202008c4e70021155e2b0812918de567a297c73329b113fe1788804802300444704463881e173434294872d4218fc3ed8fc887bb179c3e184fa825f1a1436b863f290d004625680110b3904161fd83f70d5613fa07ac1d307f60fe429c874703ed004637d86e50022041445c8965072e04bc0b280f5132504be1dc94e5025d03d625680f4820b074c1fd83f90ac60e8c3d987850e621e34411873f2b2a56749ab86d51e8a048c3428105025e05940d3940112d65a544b6412f963607dc1dc8970820b048c0828b1b127e34fc4ac410587ea0fdc0d481a51fea40142338e60802312b4933801112c902562b391e48023074c00886fb133a1b342ab83dc8023041433a8993072e10d42c28011000e15ec376855f0a5e1f2c3e787230e2204bc04a88950207262c0a188b8812b10d41fa800d000e0fdc7898f1108ce118c7228f15012a040c8a746ed8af60ee40e983fb07f21e1441a873f03ee13cc9c9899c8ceb0ee40e983fb07f2158c4c9857b0f661e1439888350e7e56540fb812302be13cc0e493931145041644a81050dfa1bb445c93c113161bec2af81d307ea0fec1fc87b512621efc33a46ed8dda264a37ec6fd0772158c1fa83f7200a3fd423284632042404c3358cfe8dfb12b493389648df715f44ce46ed87ea0fdc8028ff508c64a82366c3fb07f214e4358c7952c9d041644a81050af6074c1fd83f707f21ed438084fb02be02ac0e6410583e6157c1fa83f7200a3fd4231846720263984082840f10c5041608281031d424a8c77046758d1a133a32ec58326d90b1e12483cf257e0b1c16f46078d0a454440e45f7862a082a2f6c487250248522f3c3f907f61e122eac3a3285d17362b594f322e2048c416956f1ecd14d629292d100be20b429a85c78f160f622e2c3972942552a2e0cfe3066e3d3a2ddc2e125d516ce2c08351040d088e3148229227a088c9aa82830d2605522d0c3c905ca51849e3824907061a8456882d68a6315d42bb8b9488db518c2928d2480cf1e4c3c5878d228a0eec2ba855b08da019a296c4ab27c500ee01d852d149a04b4557452d824e04ac590403b95fa2a2c0948c4e8037006c01d4513803630f2050c01b0141095600d825489bb006c35844a18036344200ec01b003910b600d88f8883f006c43443e580361f921b3c01b0fb10d4600d87a68677006c3d142438036090a161c01b05850a9e00d82a6862b006c37e429f80361b3214ec01b0bcd087600d941c8323006c0c8421b8036171a10bc01b0a59067e00d85ec832f006c8414155803610b2018c01b0061029e29d820680470f148ae401b8036008c89b80a681eb15a494f401b8046) (ReplayFast.packedGroup 6 0x17d429492068eb31f2c3ac47d986b6317a3e5d13717c50bce1798c8e87cb4eec1d682f1271256fc1c483e50f5f0c54ae647598eb22ad23d1c7df0fd25534b41475985e628e43ac81d70dce1ebc6c787cb0956323c5938be30f461f7c3f487330f2a4fe48958c750f9f460462b47cb8ab62c9c3e587cf186612ac38547cf9aaa1e4c3c584ab0f451f2e64e80f7182d1f266128c57076e09423e1c3bb22650bce1798cb28efb1f0c59342f3956a28e43be8759004a12ac17982e3074e2c9c41887df0f450bce3d7855b079a2b8c5f884ab0aea1e8c23685d50fbe2fa431f873322a24fe49a7959522e22ee406081230d0a0e942b686c3064a2f1420c838305e637dc172864f1ad51f0ea3e8be28f77128c231477d956a28e43be87bb226e12ac2ad87c31666317c6a787a28f8715d42c687df0e660a8457993f917f91eee51c855b0f6b1ed40f38cb48f6b12ac3bc47af813215d43d5d47d16651df6255855b0efa52343d591370ef11eae04c86150aea20b465c878b0a4a163a3becb270efa1e8ca7687de8f4f030409186850c7e0ca23d1c55b0f3716342ba8cb48efb156ca3e877997e20a845d44759996628e42ad8b8b0aee1d623bbc35929611d663ac83b90ee70e5c27b47598eb2323a097c12f0da902c61cb80b08e531df4394475b88c632223acccb30eb61d64169877287e712ac1f947738aee1e8c51c475994721d6c2ad96770eb212ac1d3913705c61634567876590621f7a3adca390eca1dcc3cd91370eb51dce5ab80ef17311d96b3b87770f361de42ad957715e612acb51858d0d421f743ef914b0e662c6c3b9935702be1d923bbcacf1732158c3bb47a381322f8a3cdc79f18651de6abb8a828eef03dc5ab4773a96a553c6054765a6022ff23adc5750eb20264abb8ba88eb302645a24755a60259bc1c3475187a634cc103817706291d1e2b492e307c6014c392472b8c8a1d92392c3d10b6602d48cf4431875608a417884308e470eec89d938a80cf019c6aa4717876e1ff2387c08303391c2e1d1888a819b1ccc00383a30ac656540f18113007a0332384c3a50d9b0bc49b582468d5f0bc41824539827657021fdc0672c9d0fe61b892ee848f1cfc41a93912b7a2c6a0aec6e51ce1001e003899c8207128c3664007800e07441fc83fb020615742ba8787105a5094357863f048e040c2ba80070aba0fec1fc93f70fbe163425181d10f0e20b429c873b106a199c37093ad06c60f040f19171018205749c388e722da2542357c1030aea001c2ae83fb07f24fdc3ef858d094607443c3882d0a721cec35781e103c6048c06091710dae1b36342863f26f51abe1d180068c1708a4aa04247912a040c003855d07f60fe40e885751d7214a429285390e764d5c9fb87df1a32182c35783c707821b3438488e7048e24d44a881930d6e4c02384c0070206157429c873b06c6078c06081e1024615d41fd83f927ee1f7c2c684a32ba11b364bd898111ba1cf44a346af87f60fe4081800727ee20d42ba86e10aba07443ef858d0f0e20b433394248cbb1a6ca9a460b92ca040c00383fb07f24fdc3c785c5872a08fa2b6c69b1a7d14e600381030aba07441fd83f90aea14e226ec6b30d5e0552232c68527110fde1e685830e1e336a1fac0a52bba0dae04f80308307060c18840118b06064410540078022265c00388b8848f0dac292824686d7226c28f89a286cb35fc02e878c8623035406d803083db07b41b893e8800f001c4ce42478a2e227a07ac6450c1502e60918590801b02849e18030800f137405c89930a3a145c28f8575226e03d4003856d06ca211c04c8878800f264c28f85170a3a1c2c2ad83f507760dac6b08007081e0c44446400787ea35841fb8d6707760034003897b08ca119c9df82471aea20046624311a26e0fd46b092851aa2050c2078d0b062224b21b5c5750ab61b3207ac55b0aea264c07a851f06d621d4a3888490686236207ac3fb07f2074c9a380f48adb470c99d896b028622221b2c0d501b615bc19d856d12f60d949a28133014207322b6d47103da050c4af83712b12570207ac3c701e90dae476851711cd0d964b6851712d50d0e1cb83bb0aea05362ad84f6817302e42ba855b07f60fe41a181ed25360dc41c7868527d2053436a4343817215d44c5834303024fa49f5837107660f4c384836b010203e405a81ef0a7a4a7435086df106a45441b2441586aa17121b5c57507f60fdc1fc85110d421b7c41a8d671a890d0e7798342829b053441143438aea156c1a1882306cb4b44498434387f60fe40a6c7b303a6238205cc4dd112a14a4292898b0aea156c1fd83f90172074c3d987dd0e2e163205cc5750ab60fec1fc814d06c60dac1e087b310461b5434280b92a6a237205cd3f10172251a0a6c14d068623820a6c4b90ada15d42ad83fb07f210543c6878f228a1ecc8a886df06ca1b54350868509c6053447084b90b0656ec39293fb03211056a468723017224b442f895e8173160ca4684b90ada075432e915707c613840f5869706e20de420a89ab040e02e40c8465d8b0612e409d814d0e4a4fec0c88031084e1972392c583097215b40ea820522b230e40c88381260d1c8e468885f11b11c5e255885c804709e401144dd933a040c2ad857507f60fe426e470f8a26081a386d4eb23851c260c085e7828207221a1c5830685)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2146add86b310a1229604f81ca8ceb06042c18674914712ac2c284af0dce407a450c4cb2a95226e44d8a40913f2e545b3812b14cd226e4ed96011431225644a889b087634ea44dd00708aa397244acff11fee112472d488d83b24a32427c84f01ae00c2444d43313b2270c0938a1680b30abc1568059098d0aee15d8fba910f0ebc1f148838aee589243fc4ab203d21f60748c2290f702b472f487998a247bc0fe48758a4a28da438c9c70a4a2902358c6b1107921be29e8f5c90db0e0ca3c48698c9619240aa484f909e00c2433c3bb10bd12762578499288e127218bc009062d218e29a8a9f06aa2a4242ec4a7194d1c869688aba8c57189c31581548bef0f4c2fb453586b20d6c620412b825614d2087c58f0e42043a42dc5ab0d3d21561ce86d48c7718ec1a4485189720d9c26e84172d39213e26391a09097061c7af436187220d82407c185101d212635285a8908f01ec93a48458b060f4c8ac820703160c52420d15125a2323241fc4b90ad64de240fc155103319841a4480f82f600c2402c17b02660722400c35710891c1e2bb87070a290cde19b876c8feb008400a81588fe714945f4467d957a149465c45c7804e045c83f4293a38e0e441db82790526422a29cc5c70f25130e25e8538823b19f408e84c28c33186435c47f19a5e4e423f7c3972a9a5002032c177026601923ecd5c9021d1f3e1cd81e28f9316bc99a46538ace164c256833c821701440e74037806e194c08582e523251eae31f95228ca7194c0858567036200da1b6c0bb06da1552329ca390cc203ec15388f31dcd06c6372946a806f00dc08581b1191e0e5c51c87c90ac61f643f98cff20ba0f7c2e9878d0f1e1ccc9a795950f9e030c06286310fe60f7c3c687cf229632d48a28b8b0ca629d458d9391131e039c08986730f551f662b383970b020f4c9b0915924ba200407184a307be1e3c3c887330e3a565408681230112073a3e4c7c9164e44dc3f9839717160f7c5f1878f09b245440af87d9028607223e4c58107a6456410380f10676488c593429786e253aa0d8cc8f052e1e44381878d0f1e06c408587c911e61f3a3e4c56722a21ccc92e84a30cc223cc5938fd50cda4d3caca917105d218fc06081230d0a0ca47f4954d18ad06c689b87c8821706c41eb810a8fa3051c0e441b19966323c51c855b072e12ac0d8413f875e04fa3e5d28b0fdd1e6e18891c28efb4694968410b8216323c51c877d197a1e6c5f7947d004a2cc23cdc3cb074e0b8cab28dc1172e0b14598477d94721e6c012877c8ec31d842d447b596364eb433985fd01ce044c3d5c6f70b511e6e2ad83cb074e0b8cab28dc12cee1e6c3d4c8310fbe340a3cdcacf07e62cca3bcc0c102461a14b01470f8e66450a085c10b191d0a9e3e58b8a8217042c659429b8c7e56aa085c55b1472198447984ab0f363f543ef87330536042c9f782e70ef10a6e2ad91370f69042e0858b3285330a6414d838c82172cc407b8af2806f2ad43878369006e2f8c51c87f31afe1e343e7878f0e6652045938cb522a245145c586450fb2194432987f10afa0a349c8898f245e51943398c570d5a1a2c3e8403781ea1c3c01b836914722f8c08582a70f1e1ccca408b26854f593c3d5410b8b02075c15387d31a66038c07887a90f221c743c791510216030422f87d98c8a32b42af94dc8217042c25193328f530f84b2787d88e1f03d41b48037072e1c3c3d487f3235e193c2ee87cfa28a32d49d68b8a8f5344dc59381d70ac6582c3d483bb053e317a3d4c5632c160e5c1ef878f0e66567c65687a900661f3a387c369226e0e5c387864f101e1fd4402912b16de320c69793ac901f0da407a803710020e5c1ef878f0e660f4c89b8b272b3e20041cb83df0f1e45448b886850e66565409185810ace32b43d480332cc20cca387c36910020e5c38783df100b1fc43c647f596661fd4567470f86d21c3c400c3bb076a320a387c0f5006e0da489b827f072e1c3c1ef47ff8ba61a3c40887b88e1f1e3c8a8873307a61604593934f2b3e56548b8942502461a140608cad0c7e1b0c20c87ed097a0c54105870f05bd1fc68a587f117151ff613f82e129311fd64cc8b0c8fe70eec1dc8b988fa31f443dc4037806e0da41eb87c985d219844798fd4806f0da46129137164e158c1db8d5519fe41743c7863f0d0a1cccb2a95950182048c19487c8800f001c01b47eb800e2502009c0070025084600382108de3001c37846f9800e1be2007c007001d1ede00387b68b53001c2d447b9800e1ee23f3c0070fd51bde00386f68b370a041a84369956a0da464780f5164e166c51c87e70dca1fcc3be82c519691fce51c947d07de2d122cdc59b01e91cb604895728b3728e4372859b01f619844798b8b0f963c0a2cdc6e50ace28e42c09473081a108c03e872d0b3603e433088f302ae12b400b8f1d015a00ec0488e668fe332d4aa78c748fcf160437284230e5a055c7918127025231723f2c3bf02c61f6e09492d28f5312b4231436986d2323c07a8b8b07521b94738819b0f523d5a3e5c0e918491d6623b861708fd1d1e1d6874686d303d42508c8e85e7158c9ab40f5996603d455a42979aaa593c61941b1911632d207aca3909560bcc51c8759018f156cb4680f503621854322836906b620ac41687670e061e2c14b8bd30ce2219406385d1044e) (ReplayFast.packedGroup 6 0xf3407d417b82020b9c1d393630efe040417383a7059a05ec8e7825b04c60fa41be82a9055612542498476859b1dfc080817b239e0b9c1d382cd07d211f423d837d092250820bdc10105ce05ec330951d140d1dfe08082e702f616146ca84af1f9906fe3d8846081fb03f40df46b381ce039437b467f861a3cda30ecf4518e1183e12988ba8b4b06ac7c6450b8a7a14ec28644278972137421380ac817f0a0405f44dd80a20134270442780ee01ec9b64415a3de4c0c1a743bd971e03a46144367804e0064aeb801084e7418c285407f80fe01d4139417b82f60b4c08042d184461b82105d2991c8a39640da8e6082f719fc080820b28de03ec173862f015609d4116827321d20e9c330817b084e473cb20941f05ee213a0bdc47b08fa12441a4848f09ba0abc288952902f6131a105c10105ce19fc1d3820b26c604041b380a901460e9c17383bd0c5e192c1378229045a356c07d95d70b060f3426382d10c1e143a1b3c3a705ce0ef4317827300fe4d8c325420b8cfe18bc08082e7074e4d8c35980a30152082caae825b23d6192c36385b70b56213caa881152b861a7a105c1010cc219fc35980a901460e9c17393630c5e09bc0048229045a356c10584ab0efe0d2426e85110d8e18740af83670ab6105438385a48eff11ac7e6420b874e160c1e6820b03160b4426390850d8d1ace1d382e726c618bc13991cf0c5e0b9c23d847d0922395a227c73f22961ccc8a887dd089d0ef61f49363079a0ef2358cd41204e13347fa46999fc2404c0db8e5e8cff04041738585095e12ac7e6467983b247fa33bc22929ae4652325d1cf24d61442324ca7f01d2298231dc67719c918ae33c9530882b227c5c4855b05421052274c253032a13a2307c54f2a720e322d2c5770b1a1f748a58b1b1851109632a8b8e882b2d2c18cc12b14b10b4626e867f2a310b368e786bf0c1e585c288419185da049c6c54101820228943bf8101144a0c640c884150ebe21fa111c3a3059906461118585082a040418c8661069210940c882d0884b1984551902b2086149460a86551931064631d819085a303ec0c38eea859f129c64342cd906a169441d42cb8aea0ac61ec91c928c5088e0808a24830f229c5bb415188ee014423e4101830e0c6420a868304fe04040a882cd04460b3c32e902b0d060eac81e82af05620b2c06b864f05a23d6c00642d1acea58fc43883b90d621b82166c101030e0c640a884150d06088c16682cf8c92192c31584dd0d910b3621a86831b1e09fc15a84eb207a0ac41659429059e0b348bf8fc5109e109c808924f0f5a1d7491542cba0860d24315866520690ac61d5918a82a310543418319030e09fc08083ab0b060f4c42293e922b20544111823301ba0ac4154902b103e192443482d1059618ac212861c8633161437342238b0a365457a4187882a161445486e71b1a363c40c86e704460f54afc81fd030e098c0e6422384521a0c1d582230d6618ec43482832a320ac406b80dd101e454c45a42238d8a1b2434c862910d2231c11183192bcd20660c888190c7522a620a81010b0a1b9c81589c10a4a14a4516865d146d22861da83b71401207e35088710d6233c231dc6e709ba1a6431686ca83234a7425f81810a221b9c36286c90d32183440f41518b06075c34d84b92a6a1fb42b5969d02a200cc26d863b03210406080877f8b0a1b9c20a869b0b0a54d42558af482031dfc2c29137020222bc3948395082a22843738d8d053e0f7c451c3bb076a2dca450c78f0f261ccc8a8878b225e228425588ac91430fec454477f820222bc39483950efe37841ef83bb16b51dfe457878f0e6644bc2ae87930f161ca40808b5309562e241db858f09964172080c101115e0e542ae84150efe228443287df0fc61ccc38e959f095622cc4458ab8914313fc3bf83950aba228425583df11160ed463c48a18f1e1ccc8a888a3225d1dfe1a18cb0820322bc1ca841509fe59fc3bf841509fe59fc457839507be10542c286e70d0622bc3c787910e66454438e912f024619841a481010302541426e81550d9218342884101a25e1574b2a839510ca22dc45081012b3a222c658489d8956227245bc4ab225e15742c788a103660432450c8a1156522ce1e98f5b030247c418a80e3028a072c044810c915f22bc3f487950fbe454420a91370ab60eac6aa94dd15de18fc11494c2915f156c25591370b1a1fbe2ba8b2a882b44dc20a89d70fde205c89b8415142a275cb008a36882b22bc20a87ef226e205c58a48afa26e10544578c8d2c022c52457cc45082b12ac3f79137115e105445987292c022e2440bd535102e570a459cacb0aee0e44458c3b90299105645787ef1162157420a857507761dca20ac55d116612e49fe8c792a6a1a1420a4251876a0942459d601196122c645791370ab60e445958575077613da457c7ef226e2bfc2ae88af0fbe16342ba8c5a915f15743999151225e552c342953518aa22b43ee91450b0a552c3428c5b0aea0eec67a86de915b163c451c4cb10391fbe4518a251146365489b88a3115a5a242bb858d0fba452c89687e90f2a1f7c39988af0fde275a457c15f139e0e5489794010246069c0e489b8915b44dc4518a1513ae5a244f49601146e12e49fe8a1d06c21e4c3c5858d115715d451e48a9965e1ca45ca48a781d2304a0c8c4850322)) (q (ReplayFast.packedGroup 6 0x28da4b8c34d18e6156407b496f92ca03bc4eb496592de0e944b2496f806e15cc595913717ce026451e496d87ee03d24b5c3cd2c4e4f9a485c9cb121610024b4c6151395259659583f78ade4d141fb81ee92c74c7c54942a3a9520a8c7e444b78f721edc25b87831d71257e2ae896312ce0f142c2895f12ca149428f852901ea25a407b8a3692d3157407b865d145925962ba855d0dea4f943bf495f8aba258c4b3858512ca149428f8529117a03d44af881717ad259e2f782a092cb0f142ae86550de9258e55c8a3d09560e8ca3e8be7117a15cc28f8d19285e47143ef863f0d0a1ccc9a795950182048c194495f81ee27ea4aec42b17d9256628f85171575255e28f851d08c62ac24aac5290b15254e1d582f492a3254428f85251855254654085171505253eb468ae2928f5a345f049438b0e2c9c28b8b2491431954821428185024682429c55b0a2e1474528812f14991f0e2ba8be68c0f15743e140d38c0e034c42988bd0ae622844ff855b072e0edc8e687170a3a145c25191371426285c23189ce9143250c1fd8c0090a7181c0698bf9076e156cb468bb481a7251c4a080d3129e228406989d70452214a4a7c3970ab622f42b984ab09ee163438b83b50fbe2ba43999151225e4f3440e494d876a252e2ae839509ed251e1eb894585d21614adb49418756075c1e882f11a96545ca8c829c85eb1a6cad693670d961b1417a942681b3118c51a40d382824eaca3b80d901a614ec19d820525ea0712303c6071382181c4a083fb150d25064a088bd12870edc2558a94928329c412ec25d103d222e2928c228c0f156c445894113fe250c4f888bd11e623fc50087df0c0e0c5a4a1c55b0b0a5a3430a88a1105a13fc3c588ff01e925062ad83b71aaa5a343c9878b11fe22f44fc488b872e156c255888b1282250c45e88f328ae1f7c8a8881d0d0a303c18b8c00928725042ad83970956222c0638bac9283156c1cb84ab1116031c1db8a95117a2f9a49fc69b2979180e2ae8602927b302432e8c0491e715cc1da83970ab60d6447949398ad622e23b7c5291a550c4e1cc83c304790a3e17683990f1e0a3c3b78312926f073c9fa86ca8df715ac37d428f8f1a1e3c3c09151051d24d60bc95ee86070ee417fc5632d190a563358fe4847b09e4322829505fe08f49d44295a74a0c0cabe829492670dcc09049319e2e3c140d68e448f8b3a0488584451ced166e042819886df166c3e2836e925f18f4948492d802a054a378c7830de1166e2bc859a92570dcc6d2492985ee04dc9ba4287850e46c2493c08b0d8d04c61c98130924b1a840af864f2bc519d633a93ea924706040e64215826a05140184213842608543c04921a34a4e2a48fc579156908ce1198030842f12e42b285810fa634cc0788845042e541c22f413182624e6a3d6c6551bd504c609887ac92332a5c3558ab4922f160498642f9879e092414e82f89207240ca2e4915874632fa489d6132d6924468b29392921b0d5452447f194962a940968a888227195453f4097873a025a009c11300251ed61cb85632c9e1e3c39981e3018603140f0878d228a452c1dd8cff0c82190cb22857d0fe21ed48a7453382be1bf21a6c51f0aea0f04355834d0a665152485d1a50c2924262ba87310e661cec8a287df105e4eb4aec858c869b4c7c0b3834c920f059c0b28b688b37059c355918c862f0eac0eb83d105e24e2459683232a32545c18b829d0b35240e3a2883b06dd240634d86ca91ff15cc69448fd8a3e404a47dd45d177d14d629a83e091f30a1446942db862a0b6a47bc36118f122be457885e91e7147c10048f185e208a41908e4d26dd23be18a85ba864b0e0c1ba83248b37166c76048ed8fbe1ccc9a748eba63e0d36355938e855f08c414e422b855e0ab41c1828104560d441a648e7ab161f72472d31f180d1a0e8a2840115dd176698f8b0889d30f1c6b142558ae632d20aac3c31ac5052e35b83cf03aa0eb412a82f10d063d7c274924302aa06341219491029600c41918285062d069e1ca855d0aee0ee42ec858b0402069c9ea48e38aee0262470c4b10f65237e1c9839113e521360c9884c91bb15d464948db9786567c56c48d9877635fa46bc24904e123561ec89ea91a70f3c92548d1a2562db22ecc39511a21764a008731035e332a468d12f072a17640da9400919f0dcca6446db8aea33bc36d48cd81d22dfa464c2792615231e255899f0c29187630e858a918b0f346e048c38aea2e3a30ec5770a521872460cab90a52329a3abd1ef2c990aee77082bb2049069e0d38756877b0ef451e40c78956031a2ecc55d0bb10dfe1ad837e89a715cc269431b895636520c8c39b03210c5e18d831690db0eac43648bf8a2e348a2d9c3d10b65197e207865e868b0d148f448a38772228a45ec101006d16ee13f85ba91770f3ca684255879e095231ac3a30c6922e61d18cde89a7156426948b78772352245ac565121116262ae858891670e5494a48af876e0eec1dc8b5a915b0edc1dd8a0c82f7156c0bd48a98a4a5a5a453d1c907b120661ac881890ff1fa43ca8d5490d315dc5bb48258ab65a3240fc3b71afd20661ca95ca8f5b0e4c412477f940e195451e470f8ab616320bdc3970401040608082d302f50aae8a882aa859b4e2c51042aba6e61c3a154c6551a4105ee080859f02f6040417383a707d2) (q (ReplayFast.packedGroup 6 0x156cb468ba4800f0494003424795ee55ec5744211a2f215040a081d5074a0f241788e0705323ada009c06900260782087c55d0ab22bc207acbf90056084453f8b5306ce096c29285290a3e0d9c2bb83a50b0a22f407a8317093624f4123893b021e273224dc5250a5220cc39f8c230d3615ac45c953515d9096e2ad85770b165a5c2388c0f04b613a445e44718fbe1f741d283c905e224ec9778af686cf15dc2c283670a3e149407a88bd0672282404c8ba686cf156c2bb83a50b165a5c3ef87bd06ce22f4a4284e9185e23c460743678aee156c2c587dd22960c5c1e3945516361a840af930114020a2604c8b9e84b7156c2bb96970b160d9c5cf92a70fbd084653f802b08e22d4c10883ab117a147c0b2825b0772156c9ea425b8aee280c575855b093612ac17d8588842300ac2388b5304b60ba47e7851f0a5200dc49f865d024630445d18aed042244ba12dc28904b604041d588bd12a223fc6b196970fbe0ee4601893b15d50bee49d87de851315dc14481a705f614e4578449b8aee5a5c60183b91b7911c689b948d05d2222c7e7446d82de1db21b3cac31b5e2ba218bca0d01322eb2144cb4f14f630541448577114d0bee6f38ad4851329ec5d08c1505122baa15dc55b0e85096e2ac8c2281a7061c501404f8fba1f7c8a29151263e46145cf402b81a6013c0158bf9182608acaf88a07079a44fc4ba946f006e0e94255855d0ae64f8c2c68bad174e1f7c111893b263e2e7a115cef315dd084639d882f0c2900ae027802b13fe12ac53c8211079a30042ba855b0ef616345ce87df0fc60e9c89b88bd0e661ec4573851f08560d342ea91c52b2a4d3c5fd8bf50c7e1a1409180c128fe1b0c5fb84050122118433282e70db61a84115402b8422013c53f83a50b0a00ac506855b04b627c4080913701ea273447f834d0fbe24ec500425b8ab6283430a83a1104620b48a287390f160aec4e681e111fe096c091893f14710aee1d283f7057600dc047d31f140100ae01583a5011e22f428f88650fbe1ef417d82ab85ce0aaa17dcaf7069a156c57483170d3623c4578408f8b0a023c28f85290a4a03d408782fb0cba307217dd47d174d043e57b81e715a9023e17d88650fbe1ccc9f78ba480570e94a46856f07ee00dc4a88c23268a12ac8e185730ab222fc259812301821f743ef87e309a600ac08787c10f7a1c0c0718091011e134495685d7245a057c3cc91cb231a168c91487fb28924b8433742fb918e2b52165c8b90fbd0aee4b582c284b728241658a0c8423013c0698c12809f013c06982112be23112027c211009e28520c9c68105f5013e027819328de084401b857304ae12ac082855d27c603dc5de425787520f34032922323860354188833b22a5064e10880d31889041604c8ad681074f945da4079a4ee1fd4a77404f8422013c45e8a8d0ab623fc3ee914500f212ac1508c5a80f3100450c404f8422020c546866101a631141e68105009e01e421a82570152096c15d826f06ce11b423b91d1239e160c35b95a703264ff4363837725724f2ca91446d886a08442338411081e055c62a846d08e200dc21584ab13ad11c62c1944b0d3e1b1c35b955e88db3e8488d90f922323cec2fa8f2886cf128c238858f0fba1f7c8a2873322a20d9c23684cd2b2a315409191da86cf100458242bb84be3e8c81090251fc60aec2fa95d71e52054c78b425b842216141b3425784e2082c0ab840f08f6095c8e88193239d01e62ad8a8d0cc2161418d84af189a14a42c787df22a2096c0ce85ad04de01e4056958700a2126c31f86d7284a0e8456b45ad84be21da12dc271202a397c8f784492005013e0418211151a04142ad86610b5a23f4105808904ca013c12d82dd0d8e51fc3508c550a4a56e4b428a19177a560458248fda50a055c9fa92112d3916b69428585063612bc6269635009e5864056966b09350d9e292851f18aa03d41b381532b8506769ed96b4820b084454685850c5e0c6c2578c4d0a52404a041c0d3042231141d483f723861f5406a856f268a041401b85ad118a23f41389071255a020c08a83510339041608285c7ab064ab22d6d28500120ea41e681d7238615bc3ea94eb268a08e416e85450b5a171c54d48fd8b0a18bc18d84af11fa2a323d5cbd1192a55c48c2469d977e0a24633452f8ab612ac2ea858d0c7e1f7c2979522846308c434e44cda69e509406087aa886751f4539436f918e291a193ca2501322f3212cc51719190846069836f0866257c4a18a3d2be2250c1e6946f006e15cc89f83a50aba25d425593e30b1a2fb43ef851707461754399893b238a0784320864317921a1c091812503c61a1401e84cd064e1644a9e80c3272a096420d82111f69250eaf88943080220d48a8918513f1257e1b780d3192610cc51289438aba03da485c51d0b0d10ce4af8ef3165657c477983cd28de00dc89f890b12ea12ac2008433128525d6aa0826522dd250e2b9855b1285257e7798b1486df257c069836f12ea2c540778401106a454489b861513ed25d61b78c9292db1494463436f86de25b45278971080220d48a891370c2a26da4b8d13714e22276322889c92df127c2a294ea92db0e942c28a55138e52342ad84ab12de25b42b989590b0d25be3ef91510c2a259689b8a7686df0e944b2896f291a0fdc161803712d625c43bf8a1d06de) (ReplayFast.packedGroup 6 0x1f7c252858c837f15d405487a70d3654d40df877a8f5b02a43a147a795960ac45c446df92321b7a39bc3b90aee058c3bb83590e6e0e4c28f87f28f33379c5e04797965e55ec585469d8aee1a741ec8c8d034e0a34585469d8fba1f7c3f4914b0e661e54419869d1bce236a34ec69d160d1d6e1ec88ff172118e61dc83bf152517362c284af0c7113fe91d961a85b70bc44698009064509562ba8254815302a42c284ff05b60bf4172802c85b70b6c054858509ff1b9c34984138c5e24021f2c4a3150a0c6a16dc2fd005a0f4c89f423188864442054c75b03ae0bf401680a9053e13fc11882f107a6075c1d683e50497490c12140a98eb6363c21182fd005a0ad416d80a900220b0c01b869301e6092c0518799086a18bc7e28e6d0b9a40d42fd92b7208e198c3fc934a85b70f4c0eb827f07560b8411495930f2e45fca5b82db298502a634980a9046300dc118902a815318bc1e98583108a081c05484128d271614257831b203d17363498011075a1b248918eff0d7254fc30b824d224a444c85a80730fee4c6c21a85cc8f3316141ff89590a2e147c1dd87ca8a13186436442318a3e08c2209c41308f61424364475b85fa00b42c295d30dcd1c5e535931f14ed19de4b18aaa8463145c5288433138508661c18231043119261cf855d03c118e618d90128c6f18dc11b4515850a468227dd171103a2c72268c4ab147900461e984fb27760c54ae68010855716bc2d586b8805b00ac02782d1005a0aac32484d107920bc428a87310fba22fc31c856d28ca048c2ad9595062e26ca268c6490ae613448a5855b0fba17bc2c64649936a03bc5334639938655dc55d4515a2964bbca7889c689a719244e044d1a8ba14544dd442b8c721932155c2d1009e1e64016802b009e0b442ad88ff0fbe454428f83a508560aa430a8b49290a0aac569442b8a3e156c47f82a90fbe2e543de9151085618545698b492a1a037c09193cf0d0a0b9c33b425d8c2a2d0a0aac615167500b6168804f005609740aa8aa309a200b40e983b70ae60aec28b855b072e35543008d7b0f1e52740fb84a30e6645444b9801310a500b61db8573148a156c01683951aaa0d9c38b878f0a3a128c8a8812f14bd1346551948d005a0aec28b8ab2805b0edc2b9855b14c60e5c016415582aa156c43f88fe82ab44dc2ad815511fe2b243ef83a30e6645440f081e30dae1e9c36a425d85a215cc027802b04ba13443ad83b7072e0f7c3c6878f2296454426981d3293a07dc1db839707be1e4c3c588bf0f1e1ccc2ad968d12e6004c523475b8ae613ac2c28a4b14ba2214536855b062e152c034877b15421eec1ff44d18ab605543ad425d84ba1e6412e83c30ae61eb4268948d0f97209453947ad94da1dec25589bc8f33156c0aa425d8f32297412e8a568f33156c3adc8ff0fbe1fa48a887951aaa185459e470796d20d345be42d185a200da2d6c39f04f20f0c0e99185104620ac41687810ece1ce417582352b0a078224dcae50a962c8a168c04f05a216b4779883f09351b362ad831713b229044fd8655074619146f5449b8ab61b343838577062e126c51e4707862e28da366c31713ad16b62d682d08cbb24240f045ad809e00ac2c280fb0cc21b342d6865d063612bc80c87071dbe03a4b4447078e0e1dfa366c3390b5b156c2d6831710e221d44b345ad8786588c9eb83bd0efe3762168c04f005616b4779883f020210944618b8916821b344f789c9078a0b423a7c8c7139116b6027802b0b5919be06086808b5b156c080866f0e8615d415485ad0cba2d0418d877a8e8727bc569947d169119be08083390cde0aa42d6c5ad113a58fa337ca67172a2d24292866e8d9b230c25593e315951a0613c87cb0c2919be15488c713dd18ce1d1857727ae4f542c591c90025113e1d1844e83e307c406a8311101e2292305c5231459175e2bb858b0fd21e5440f88b315bd16b652b85251685168ea47912c8b13161455383ff0a521d6a269ca45230a295a24dc223275d11c632283a10f590c5e255870684b715dc193424790d20262108c655004501a62ae83c30aee4f549eb858b00d203ac3ef9151230a03320dfc4a516fd049625589e881ff12ac4f540f5895628da027cbf9007b03d4015825b16a604942ad803d074a22f402782110d9a0e8cabd83c70aea156c5008c09095624246a3869b297e16342ea872f0e9e4d3c2028c050fc6199407f851d037d08461d183c703a615d42ad8517096622fc9eb86f528aa01b475c87df0bfa1a8c31980b312e6190c3b0404f917a55ec1d2804f0422091c578822b85e256b2108d47104223022027d57b078e145c0274125807a2d6c77985770ab622f450684ab0b1a1f74238914b28ba303a027d3d528aa057c3509301180d00f6269803d045615dc2ad8317024a27c45d384ab029216342b6883f009e00da092c577024a128c04c854b1412118c502403d807a08aa092c5770ef500f62c4857704460c5c9d693910bfa0f1c1d181dd0ab623d44f884ab121219442c688830e4e4d3caca84710c8600f4092849b0d6621222c4ca070a7315dc29644d3966e2d6c2ba809913bd11b6255846c89372e7ca3e8a0084b703d4015825b16a6126c60944d18a2e0aea24dc8bd07720e5c2bb855b252a145c30584f714110d9e1cb855b23990a661dc882484b700ac5a98c130772)))) (q (q (ReplayFast.packedGroup 6 0x5563ef87e922a21e546bf83b502a90d4e1fd8b48866f051412d95d3048f2cf412389e485770efcabd816f06a6326212dc007005a096c12581f1006e0a641dc85770ab60aec1c4424b82820eb40ea82f1079e092c9c442bb866e0aea0f8c1f1000d0e261cb84f713f907c60f8802c84b7574c12d41f19eb605041d693bb0ade07c219bc5172af62f0a13ecbed0a2e2fc20b4cbcf0a2e2f42007d66717a9001e007800713f1032e47d8bd0800f051400789e9000e003c4eb4013a7222c6c38c86a10ead001e00782b5146e15dc227864510b228f43eb849b14ea2c6c0658006801f162456f85890a1215dc2ad80130b161f7c3ee8729001e00dc0b482f112920f3c9778bd482d315dc2c587dd229651743ef9151179212ac2ea91710746174c059400f8a121ca42c4855b002600b415a84eb07120cdc1d285770b161f7c8a887330fba452c01681a322e250941d1934f26d6174c06280c305d605a45e48bc3078e515437a8a7516361a1c073800e82d315dc2c587df0fba074c1df93d527ae25cc3c081690d6609f2009c5090ab6162456f82fd005a068c2bb83a3095616343ee87df22961ccc8a8959522e2132c4828bed1636004c53a43378b0a1b9c5ea8bbf1fde12ac19b96a28b13238c284c145168205140f3874289eb228c1ef43898d6e212a1b1c5750776252a19cc76127ed0c8e29b88bf15c10c76191800904290bee342964285b724543ef421585e2566410a825d83b623e20a2d5d3005a161416d81450b2209720a2c135028a070c27342db805a0f4cae981d70b0a073c0e68135028a0cec18a828522b2152413a82b38dce53343494275863a0aca12ec6e70d25052e8ac828524dd010e13a827100861422054c0ab0c5e073449394d2805b052c17e802d0b0a558c054829f0dce3632054c2fd005a052cab188bd0ae6094c05491370ab6097431c82db152611b44de42db8ab615cc3b989bb055f1804a2e425d94ba26d452d894d1489094e0a582fd005a558c2c286e72a3e161417e802d0296558c37380a904ba094c275816503363d5a12ec14b05fa00b4ab180a904a615cc28f870711460d9a129c8bd029507864ac867c8167074c2c587dd22961f7c1e386f528aa29d458d89730c6217f435184f50f6e3ae40598782837706ec0e041bf95a627bc9e98b488297078419c81e104ba06fca468ef10246052c2ad82af02724eec1d681d505fa00b4129855b0aee0b6c47f83d918f50b6e3ee87df2296454430a8bc52ce22efa157c5850e6e0ffcb4b4253879e0bc4921824305b60c8c142803104a60abc90b425d84ba0bea19cc55b0aee17bc2c687df22a21854538425d837e052c01b851f03c202a42ad84e91ac623fcb4b83630fba1f7c3e091510c2a1b54342825d28ca2f0212ec165178234fc5f688cb0ea9052e0df81e105fa00b419c814b0ab609745e08577069b026450e425d82c65a5c3b6852501e907860548a61015206fc0f08ef1024652342ad83ad03aa0bf4016834d2cee1d6c3ef87bd22a2185412e8b45167a23cc9e78b3b0d0a0f3c17888bb24860abc191434d81520bf4016814b16821854417879511a22dda0f0c0a914c206fc9dd80a905fa00b42ad834d006e23fc3ee87df228a1f048a8861503c2055498f8b4883c315cc1e583ad03aa0bc4a32924303c209721a6c0a906722d041a6967512da14c21a6c615105a1e2c04c88d483c3090c69f82db07121d5414280310d42555c9cb41bf837e156c0f080a914c20d345258873148d0d365388303154506fe0f080a9037e59dc1a6861d0b12192456d8ae307721804b384589815259dc0d38bd50ab618543bd882d09461e2c47f85890b1518762ad83c709d218744a78b188c3b156c27481a709361eac5e881230d36152ca3f8c88869b02a40f081bf2cee156c1a687a716910d362ad85750f4e0fec59e41bf83c206fc1a6861d15ca192630a882f0f2a379c58a461d8aee069c5ea82b10c2a20b439c95950246141e49f8c8c869b06fc2bb81e105fa00b41e3834d0a0e2b6c1cb87770d5e2b62283c55b078e5a3458a434d8aee0bf401681a709360ac4091893f0d3a2f3c1e782f12cca18520f0c1e105f729c40548a610aee02644e041e1874a0bec0f0834d0c3a141c5f88ae50a3e34642ad96970fbe24ec5e445078d36156c2748ae30936048c2b6947f178a141c5ed461d8aee156c30e84e912ba2b9230ecae305622fa21a6c1e1069a156c30a882d0f1623fc65a434d83c20bec1e3855b1ac600da0f0c2fb0aee07841a68ae50ab60ac45f6869b0ad654d425c8915146248c21a6c2fd005a4f141a6869b2a6a24fc091855b09362b642838adc8937156c1d1865c869b156c1a68ae111522b621a6c57705622f0c0b188330eda549439f86672d59078617d82fd005a07843d68577069a1a6ca9a893f0936048c2ae86490e621ccc8a587df0c390d362bb8615104620b48a5878b10660f6463f41e185fa00b49e28577069a1a6ca9a893f0246156c2a583a11212078458f434d8c2a0e84322882300da452c292883318e50bee1d280a90ab60d340df87cb168a2b0417d88fe8f9759dc2ad87a68f5b1adc45d434d8152156c0df96770f4e2d1459d834d16911e9e30a877b0a9620b4251878b07b223fc5c88acf08c62e0a0dfc0a90ab61eb42ba81bf15820ac45a1869b0ad654d425c8915167e) (ReplayFast.packedGroup 6 0x19e04185850282065c57781c7079a4e8c5958147263e20d441c91510ed6019c11a92ad0d0a086419d42358ab62152033c0e300cd08662b5858522b2151426f8219082e07f6ad5842b2341071e17495fb1629065e0418141065a13ac0038585038e051c10f819703fa0b741e9858502ee510418a91590a8a5704257831b1f420b9479a830b2175065e2c28083038e051c1e98141065a15ac2758007039a073c0be817706760c5428a848522b2151410c869105ba065c11a8497095e18bc021423585ca18da10cc0072d3a4a142078491063657aa0a3c017002a051c20c842d083e12bc0259312838f020c1968007038e0ec410c814b043f139c09b81c882970f4c0eb817706760c5433d814a8433001c04183b10d2e0f4c2b581d70b0a005c00c8015028e106437d867b0a9a490c32684970b2212ba0e3c083065a13ac0df81c703fb07f42738137097a1fb20fec3d302ee510418a87ed0a8a45620e3c083037e07f42738137038d07f604181bf07a60504003817706760c5428a915907ca1514b4e9285081e12447d08fe106aa0c34589851d223906fe0a3841909c904ce25c8674810706fc041813304ae32340e2c55b0776251a0dfccb10267020c2b7806502664fac9f495d706e207bc1888075124504ce04180370966145c032802b037e0194911856f26760f8c06a83710676080ca77807503890196911806502ee1ebc19d406587a6139c103813300ca151449941bf8246017a0aac175180d032e04c8ae08107032c041815519622f840b9c5750a5905560418a3681972c94041c0cb02e658040aa8083000e51bc6224083800e285462b8575000e145c041415582aa51bc6494155800e055439987df117e00da0b9c0cb02e600ac09681bf077622620dfc02b2a021ccc3c783951bc230a20b9c0cb02e605fc0df81fd2a021cc48a282c119e107f600381250c0e2ed20dfc00702aa1ccc3ef88bf109a00da0b9c1732c020eec2ac8007024a44cc5da4173800e0554399878f11ee001c62d4155aa022864a2f8bbc81970554065802b0ab21fbc58a946f037d0556065817300560e442ac87ef02aa47341ef85170f1a2c9c5778adf03fa1da4ad382792a6505ce1db83bb15ed055657795db1611032e66c8b270ab2336412a80cb0b161f7c8a887dd228a05cc0aa41bf81961bfa0b9d3ed01e205fc1fa81cc82ab001c968815482d32c7498f8b0682ab2c1498f8af8828b4c7c89c83608283001c57f4125800e2852065c517006d02c63be938a80c7145c031406784822b7a007c3a102e5001e2ad800f05fa001c168802b007a019c05880cb0a2e050417e800705a2032c28e80b1007a019c007802b005a052434d812528fe2dd20a0cb79024b0edcb4640cb81620bf4003803d00ce003c16885730056162c3f48795103e2dda058c3a505fa001c01e8067001e0b442b9802b005a02c4a3895ad04b60bac1d0874303a23852058c2fd000e0b440588517001e00ac01e89eb01ee2e52058c06705fa001c01e802d0162050433781e881630bf400382d10ae6162c3ef8733001e00ac01e82a9037d019e00782fd000e00ac4ee8b4905fa001c07b803c801f00b4033951b0196003c09282fd005a019c0a0800705a213ac05882fd05a200f41e1968d0a2e0c5c51340cb801e049417e802d00ce05041d68007007a0f0c16885732c464f542c5816f0fbe1fa48a88795103e286c232854281631a6ca3280ca801f0bf400382d1028a145c092806709d600f40aa9465001e02c44fe957b13e9055613e81690b7e27ea0a2c12505fa001c01e962313fa225c4fb412585fa00b40338141000e00f40f480c1039e05143408124828b05041d68e0704ca3ada033c55b000e251417e800705a2019c0a28517074a0bf401682f12b5a001c366803c828b0f2417883a505fa00f416885732c46162c3ee87df25de24ec4ed406785fa001c16881450a2e0e94033802d007a0554aa095ad043e0bac13c83c303a60e843c08763046905561d285ad0f2d051617e800705a215cc2c587df1bbe019e09282fd000e00f4168857309d605140aa851d0b0a1b9c10c8397048e1a6ca66806717bd091e391827c843305a42098bca82ab04940a282fd000e00f416885730b16175c3ef87dd05e22b6c5ea83f91275051617882fd005a001c16884eb074a56b40a28323117e09f43848ae0828b0f241d282f10fba1f7c977893b15c9049617e800705a200f4092957b2aee27d2092c31713f903fe15d8c66800f00b40a28007107e086407f80370ae60494125825b158104960168145000e20fc01b8573043203fc123835302aa04943874219805a001c2c295410d3608641eb916f04d21b9c365421983ba09340168007107e00dc2b98dfd043109360168145000e20fc01b857301fe052459e856d04322cec4738742848f00b4126824728e2096e04c89c8849b2b04a388b3c83e3129458f40cb8aee07c438780370fba1fa48a5879528ba1e6401b945d0aee0d3406540ff800e15dc07f8219805a052434d870f03e351fc18d40ff805a001c0a487dd2296168c3ef9151005a001c34d814901fe1abc69f861517a903fe0168007107e00dc3ee914b28ba1f7c0a48ddf01960b945e483cb074a45148a58bff0e32093410c86950649001e19b814504b600b4003855b04960d4c0f880370ae6055445f80ff0b19)) (q (ReplayFast.packedGroup 6 0x26e61480498f3e000e5038a15147a000c45e8063078615dc0e9938b0caa20d441c883b107a54943b587450f2a057c0fc84d313f2553c43382792116287451282bf05d60f246be4003947a156c27482cf073a0f0c2bb81d32716195423882a1055220d441b883b228a54946f584a509e613c4276915112e605b40b5834d0c86190433587870daa03ac24087830d12033438887150df21e743db8003080e182415b86f301360c24183804884670e4427b42158756097410a82f11d6e56641194483876a0b2a232c7bb0635113e2ad84ab0f461632216c1ff016a57ca215c55b06b6596447f441f80c626dc09589fa882f0dd48d04413a3c6018a0c3c18714490fe689b8062838f2bac608855d2d0e1f3c20781230182071a1fbc0e327bd0fd60318a6d27ca292a1f2ca4f28fa27021dfc6ab09f90de601689b881fb147c07e837887634fc401b43a5a7a654045f643798ae6129c485412d824e04b21bbc51f149d080e8fc8f6f0102080a12bc25715d50c965278ab9077657f42008a7e825b04b455942f987221c8a16dc4a308c650b2168c65519250b2e1cd87df22c61fa2160c65518250a0640781cc8107020c37d427d8ac2565a12dc5af05f1094e1dc827c84830ea41fb42398346094a0c9c2fd05a1047e08f819283ff035c140403d85fa00f2068c48d0bd9033e2ae870a8007034400180ce816f128c11c858c80c7096c05b824100c607fc5eb840f0aee157416087bb0b190b062b582398fbe1ccc8a882388533163429782da816f018c120855d0ad607fc05b80370f860b2c2c684a713f102de03182410aba161444087df22a21ccc2b583a3269e1b5c48a80c1016d096e02181ff168109060ff829900c651c456f4239899a24520ffc2410582018c11c857703fd090616088e300c60a64a3889d684730b0411c8539058215dc6ca877a84730b042bb829900c651c411c8377058108e604c89d483ff1eec3bd41e78142457c01840b9a35208e2031c0b900c62f8205cc063017215dc2ac800713f212ac19240b98482018e05c804300c614c404c41258a5a2c9205cca3700c707fc2bb825b03ce026409292d1104645141d082990aee018c51c80ab004a4b7c05c938b140d02e60e98a0d06f22882031c0b900c507fe12d81ff00860a641d285590956003c159802505310e96b3a89ef25a2208c8a2938b004a277a12dc25b11c6001c50a960113ad096e0038043077e0ec4b0083a504b50efe4e4960113c10ec6562852d0aea2d9a0f3c0430b9a148c30588e303ce2e1a1d2c5750aee1d0a1c4cec721c1041608289ce86f30efc46443778aee152a1b6c21b10450d4e0968062869b0f1c9eb84f326b90c962c682fb0fbd0a6614c804310d20c9a14cc397064a0a642bb88b085330a64120433786862ef2192c29913f10c8e3c782fba2a20bea18bc4ab11262f8217dcbb525a22f8216eccb10d1a316a14cc29905810b3e68088be8583010c4f488c301310aee24884e0856710945a9429b99325804625427d878e0f0c60d4257809e540460a417982f224a2126d2d11615086641a873f0fbe08642c5424b91c22452041c1db0105091e5af851d16c509060218b40846b193ca7a421ba296451410cc6dd163507fe021800716c107f6a808c8c83b3056c0ec928083cb2bf450993ef1765071ea9191da832f15ac27184e5097a052e20c85f6810715ac2aa84850df5010e0418043006e15ac0eb8583030212e428692b910a21b3c2418500828f1b0c94286348283156c2b9851d000a0bec2c340f388c60b3a06cc58d1102128c06c4043810613e402140a981322b92021c0a90ae6010c0bf855d010616140a381c9039a087c091802b2d0e1ccc3ef858d01560c6a021c0a90aba010c041856b0ae6161450e8d030fbe23b48a889150182509405bc54d053502a60418043000e16140a380a9161205fc8b693ed043e151c1bb95ab0c7e2cac2ad8adf07321b5c3418822815300ac57c817f043d019e2558a1480870cb404180070b0a051c02180a905ba019c20780ab0c5e09c48e7847a80cf02a407983cd00864e8c01585850106051c033855d065a15ac00384af0636050405b92ad03920ddcb2b40b7828e0b742578fa100661a5c1cd83cd09d6075c0bb833b1ede19ec0a580c1016e07941f8830b0d7643ec87c84ef21e1052e2b581d703fa12640ff84d4816f0e6c06080b703ca0e3418583e721f902a60338043005603cc1e680830aba02a410381c90a8a048cb4e840f06360504b4340a9808600ac07983cd27461614041814700ce15ac19d81972aca0de40a5840f09be1514a7580a92b55052e1cd855d0ad6075c0038585095e0c6cb0a8fa10282052c0ff80b5093a19fc80d41978b0a020c079814706760f3402193a30056019c2b58197081e02a44b784de832f0e6c1e6855d065a15ac0eb80070b0a00cc257831b2c2a5a6c1f38141029607fc1b6414ba2b215143f6969d0246105c0f280c103f905062ae857327c1010e2c2808301e6051c1e680670aba0cb42b984eb000e087c0bb833b062a14548ac80c10a8a050434882dd05ca0fc4360804301560c6c476858c8283020c033855d0ae61fb4b4e8123081e0c6c17281412ac903ce2c286e72956020c1e9814b040603cc078821b0391052e0038083032e0ec42c2832d028e052a0cbc585056505061c793e103c9) (q (ReplayFast.packedGroup 6 0x3112079c55b007a00ac11c80cd01e603d427488bd11c62ed207ac02b047200f406680f30aea026489b8b3881e72d9c47191371779033601e802b04722852063c12b196100f6066803d0056031c43387930f161e3c8a8857506b60eec2ad937f2a96163431f86850946521c18d40ef81e25732063c0ef005600f451e84d102020d6c1f087930f16156c06387c30b1903be01b802b085600f2066c03d005603342ba88670f261e2c1ec80ef02020712077c02b019a15d401e88670f261e2c1ec803701ea515a066c03d005603bc08080cd02562902066c1a3019a031c1fe40cd86b60332077c03d00560d6c0d181e1019b04ac06640d9847214d2066c14f148101e62ba858b0fba45148a581d3078e29d458d93ad2722084c07281610bfa18c425b403d807a01e40158575019a147c45e8326819b01e42ba8003073a01b431f87fd064d01e6649803d804a000a015c02b07f200f42ba9137013229c201ec3f9157100ae1fc89c0800703cc2ba80cd007a000c01580790aba4fe439987df07b2163416d8c2280f303640818003048200dc01580cd01e6100c1e6870d0ae244dc01e80ef051203bc25580cd0206000c12080370a3e00ac17e81a300f20ea4930856f23820c4406083f727cd040e08180cd007a000c0158585117a0ba43738c1306b64302081c0cd007a000c01585730a3e03cc609835b077605ea066c03d019a29fc075c8bd00c50336066803d01d629fa06cc03d15dd033600180f30056033406c80ef807a281a066c0f301de00f40668a0281df00f4077841314fd03be01e80ef184503ce01e8c2881df000c167802a81b3156c05040cd8b0a0334001803d0dce00ac1ce857515d6156c255858d0baa1f7c31f87330282071a066c03d021e15d4001802b095616343ef873304ae02862ba83bb046500f606c80ef0079010e0928316807b00f406c80030056010c05080cd0aea100441a883b22a21e2c2ad858d094607c41ce812e8143198401e81a301b2000c01582fd02ae028409386551e39010e00180430cc200f41208a390efe147c81240cd878a4fe439886550bbd010e33080d90b0a1b9c450403d800600ac1ce855b01b2010c01e80cd0aea1004527883510761ccc8a8878b0f9e5a1c36a86d70b1a03040918102819b00f406c80030056100441a915125a22aca01ec063007a57c4001403d808603642ba800300560bf409d80cd01b215d4001802b05f2018c45e8b1512c20d4c646856b007a128c079413b8086000c0158a25064a000c01580d9078a15d403188bd2d120b3c51b89d7059622042c684a308c628b207bc063117a274c1a98a268087036402183f912e1010e001802b00860b3c51b84131381010e45e804313810366001802b01b204ac51e80f7027600dc6588b2b27f2205c39987df029903de51e800301ee090489b825501322f9a0a6c76f194d03de51e80d901ee22f464980c717cd03de07b8a3c827b156c0d188ab13b608349fc83690e66205c3ef8955146904ee1068b2a80f30f342b783a923864d143ea807881ef036428f80030056324c06fc35b029d036655c800300c657c4001802b01be324c1db80d9076e0e7403188bd0ae6053206cc063117a15cc2ad82fd1136276c16580d881d7000caf8806281bf037c2098ab881bf000c01583f915760b3c9688abd105e09043ca8aab103e2592066c0cd154502862ad80a11649033617c8a8c81431494154409b93de299c5b393f9025608343998b9517321f7c40b876f170d01a645e8573139227ac45f82cf04461f7c4f0931f075624ec4f1404fa2a21ccc1d1934f22e250944b9804e80b315dc10c404f8186174c3b040498aba1564597403d8746156c1e285750b1a1cbca2987df0cb2195c351873322a224540f191710962030c345833880070124001803d117a026c2ba80ef01322cda01ec03d009212ac001857301360284066804f14b2083428f84031586163c5a687df0fd245443ca88af169e0ea41e4855b073a026436b8b370c7e037ca86813b05ce5264156805907060a0c1168068819b12ac200883b0f16163c28f8a608143026c2b9803d009212ac00185850826156c07b858d009e2b0c3ef85d50e66454431f96870f9e1de48b8409b80062e3a034c24f053a0d2a01ec049000600f445e806300d203bc027831916a901a601e88bd00c6064c001889e807b01240018069007a03bc5c740698092000c034855b01ee013c1678b5480d32e541678b668093000c4f7967513be4e2c41d878b00922784003802d032622fc4f59485139222046a3840f13cd0126b3a800313be27bc9c5883522a2012445e861513b90126b3a800313be27bc9c5883b0f1620d48a888bf13d6156c1ce82a10946129409789e68007000c01e879f007a0f0c17e8193000e0eac11c802d0aee0124262814900d255ec9c58655107654943a2815f02da05ac53a813d01c652140ff96890542129404d81cb0142215c3f5409b84562742034c02d00920524262803d0786064c11c800705fa21ac2ad948513b618cc28e94a514690126003828b032600f4016857700924e2c32a8835107654943a2878b02be05b453a88bf01d6218406685e713b1012601e8193005a21ac520851700d20fe44ed40038092000c04d88bd11c62e9204dc0030956026c024804f0aee156c1ce87270b1a190c3ee821b0165) (ReplayFast.packedGroup 6 0xdcb00855d01ee4fe4399873b0fbe20bc2c6942508ca191420f40f7938626dc40b854b137d02de2ae84eb0a3e27144e184630ad6103c05b40cb81ba15d40508049073a033407b88bd006e00ac07e85250196040c294809915b9040e2ad95350d0a12ac8ea86d4819700ac06540fd8056026452340f780560dda06ec0a10092031cb0080dd01ea00dc6588817118103d62ae85730a3e14744ac8957156215ac251840f0531037602480a1018e00ac44d89c70a3e14a401b881714690286031812f0092028406e80f506c60e6c2ae80eb0a3a15cc00180f70ad603cc255858d0fba1f7c8a2821b22a2245498f8b750daa151429784d718c605fc342819681ef096407540f581d61474031802b000603d417183a72aca0b144f380f300d103d61fd802b01ee03cc51140dd81420124075851d01ba329c079c56b0aba03ac2b980d881bb012407585171961036620780b708c5028602480eb0a3a018c00180d905a603342ad802b01ba028458940dd824a12ac317835e81b303ac28e800300c600ac59182d300560e742ad80eb0ae6161437380f50b1a1f7c8a894cf0da9033601589d681530d8c50f409b87821aac255945280f300ac56540498092026c05480cd0aea01e42ae858b0fba1f7c8a2873327f203640b080dd01bf24e401b40dda63e1c5c9f789ba81b315d42ae858b0fbe1ccc9fc87e90f2a1f748a2802b029a553437783f50cee22f203cc0cd0aea012404d80a9098a00ac00180d90ab60e74036858b0c7e1f7c3f09151011a1b54342868b0d12037445e8037097254d42b591572d3a3354091928500b6054c01380e101be04ec03c80f307820d5ca2a81c10d420244add8b7e81e72b64172838881bf00ac52740dd813603342ad85750b161f748a2802b0bb103662ba80a90056000c1ce855b0b161f743ef87e9228a45443ca86d50d0a0364583816914965a5c01b8ac90972211420c969c81b300ac0a78986819b012404d80a9005603341eb80d90aba058406e80370972205c2b589150fbe163c55c885d02790366054802b14aa2c444ed8357073a03cc2ad802b11fe059c3ef87e101fa45440468b230daa528c0de40cd8092026c05480cd0aba037c45e8037020612e4431812b0ad62454554878f01b229da06fc20d0a6e2a7c2418aaa819b00ac1ce8a55163a0d6c2ad810e8153050407585730006018c13f802b015203341e582e3074e156c2c587dd228a2ffc98f9565158d033605480eb0ae600ac2ad858b0fba451498f816901422742054c0eb0ae6018c01580031622156c2c587dd0fd245143ca836105a605a204dc04901be02a42ae839b013615d42c587df0e6645443e796870182048c0b0806d22e218fc34281468137012406f80cd015215740b080dd006e12e42b593fd122a59cc04d41618006058445e40a981be012400180a90aea156c2c587dd025e069ca1c817b03261cf401b41a781be0b94001417b81be03341ce8049015204bc2ad85750b161f7c8a8813b02f613a40c9856b0daa1a143ee87c1228a15d4001802b22821684350815f09fa12c466a419380561d3c560417b80560dba09dc02b12d104be1698002815300ac4ed80a901e722f44638ae4815300ac4ed80030ae60b4c05440cd819a037e06f857501e604bc09d83bb0c0504ee2ae85750b161f7c39993f9154504be06f81250ab604ea079c14100c6037c07983bb0006156c09740f381be15d4015839d0b0a156c2c587df22a21b5437380f282db05fc3e8821e81e71a1400294cd1625037e06f816d01e605ec45e803702064fc4394809a82f715cc106844f155503ce4e38a2b01e608341d8416d81be050607585370fbe55347f140df8056276c58e814101be29520a0c02b01d615cc26787df22a213ec342839d0b0a1b9c07a8141299a2c8a0a6c9bd06c226ea095c55d138e094451040f3938e069c4f740dd8ae608344e393e514ed031e0158b2a8093000c2ad80c7009215d42c587dd0fbe1fa48a287330f2a03741cd814d27f21f3ca80931f01822a64031806d2a9a18fc2e18ceb18cd0376015855b009215d42c587df22a21f748a280c7049a4c7c45e8ced0255031e015855b000601242ba858b0fbe1fa43998795018e0e6c9fc87cf2d0e540406080dd111201b4aa694810c7e170c5398ceb0fe103762ad80490006018c06680f30ab601242ba858b0fbe1ccc0fe80c7809215d401580c7117a0374095c0cb13b103766768048818f00ac2ad8049018e04ec0ab85750b161f7c8a887dd2296000c6768a51162e27642d8839d00da1b54566863f0d0a256c06580d783ae0f3c13f83a719d60e3406e80d705ee0c543078030818f156c0018063018e03ce1dd812e818f018c015800319da0b4c58b40498056226c095804901d605b42b9844f0535012609580f300921cec41780c70e4105b6095800300c603ac0b0c2e3074e1d9429b412b80562cbc09582cf01d629520a7c35b1219053645e80eb005615742c587df0e664fe4b43950111124f94539413b87760e442ba91cc825f581c37a412580562c52087c02b16220ed43f7820081e70834079410380562c745158bd511ba4f9207ac4ab13b5012645e80eb005601249fc83a5138d03ce1a98aba819b000c1698062805703340798343005503ce079800301ea00f617288c4805700f4015823918b503d60158239007a))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1ce94df16b2478c9e48b4705d2030413c86452b3604c41878d17047902c60548b5300c602a46aa878d0f1e45148a892d12ab22e52054c0a900c60f5c1ce91e305d23f3c1dc83df0f1a452c10d83bd293901a60a18069230d02a61ce8063015202c41dc83df0f1e45449688c22816315ec69b40a9940e02a451b92d11046451403183b90af602c438f81d327160c4c4fe40b1a5a220a43b88823228a1a3425985690af60e741d7819f027e0f8c00f80210246017c0ba85190162079c16640b18e4628d2054c0030af628fc50580b11485026e38f8b9481334584188408f800603a4613406982f2060c0e4406380c62d4c0318069011e4ce409194711852308c25992d106da017a047cc1300c701a4047806326d20ea438986e5276615c433083b3084a2e3c9c58835220238e4b078b4080c7023c0318b7c811f023c03480e9013251c497280c123261b9433080fb05ce0284658868d0abe026c5f340a18caa3c0a04dc2790db1026604795771925023e04789e513be51c44f5807913dd023e034809914060ea4a388a09141a4b4437288231ce2451404740998af601a41ce809925ca030489b8a3d0e5627e204cc063145501a6001806916f62d64a388b93173601e69688579124101a60018069183251c46168c3525a2208c8a2931f2722303435083c9126a45843cd4069800601a4a388c9080d3000c03c80e90af60e7489b802d00d24b44411914b228a51ec04c938b190902661e4809880d3000c0348cba8133000c1e181d3104620bc8a591450ed207ec0af82bd0f1209e49c58bf280f3000c1ce8a29141627b4a38857b147e290c346855f269a4e2a036c003184d01a6001821117d5019e0018a3a80c744dc17480fb0cc20b040c38efa80b328f42548ca68087000c65b402d80063242015cbcf11d23052003d16d0a7647042e381cc8007010c01680eb0ae6018c01583bb0ab60e5c27b802b00c6010c01680eb00061aac9df4003808600b4075800700c600ac1dd8573019a0d9c28b85850006558c373810100b225041d582f5015100ae0318043000e00b407580032ac616142ad86e70056019c04d8043000e00b4001956300b2250463240678086001c0168003020201644a080eb0ae6558c1d58a1b263e088c17a8a268057156c0318043000e00b40018059128203acab1802b160e026c4e940638b0a010c003802d0006558c3738063018e019c2ad80eb0ae60eac255858d0fbe0b8441840678086001c016810100b22504075857314420ed41b3851712a62902031c043000e000cab18c9280b3018c0218007005a000cab1802b0b0a04041d586e700b201b403382f506c601a2033c0590086001c01680032ac6019c2ad806301d6279404d8b6880db01e402cc5850086001c01680032ac61b9c01580670ab6018c075857302020eacabd805922a20fec58383a3284a0bd432180ff0a2e02ca033c0030086001c13f9563075616143738d8d1b1e234a031c0c70086001c01680032ac6161407585730dce36346c7918100c627bc5be88a31295018e0218007005a000cab185850dce36346c79181018e156c075806311461ca41578a2080c7010c01680eb000e000cab18a2b08da31aa024c91d01ad010e05b8049014202642ba806300da156c03380430056000c255947d0b1a175453487df0fc618fc39991510e3a1ec4aca934f22e2048c06086850d86101420781e50a520244230866505ca1cb436d8df701c61a8495f8bae816f0124050809900c601b445e80fd02c10286024857500da010c015800305a60412031c06d00ce010c001806302020e9c17180a12aca02dc0b082c501e6091a05bc04300da018c1d3800305c60284ab2855b0056273c1f98ac4814303ac2b9806d0006018c17183a70ab6010c0158a190f522c12036c55b00ce010c2c286e70142032c2ba80d9074602640b980b7117a03f42c5806d0fbe18fc39991512b2a4d3c8b8812301821a14361840f0d25032e2c2802b01421b9c0218a19160a312ca3e8337117a03d481540a18196036406783a301d615cc031855b00ce010c00184ab06c650bc2c6863f0c861f743ef91450e66454498f9595269e45c4050812301821a140bc947f0d86310c20c851d016623bc5ae40cf8196036403380431422033c25184a508c6284a06cc0430056273c1a18afa819703ac2b9855b00ce010c01580030b0a28645828c4b09561754394894b0b1a18fc5b383b50fbe3104399915102f205fcaca934f22e2048c06086852b561b0c2a3814a816f0d8c5d8409980862852033c043000601242ba855b01b2019c0658a17016e026425580f7176d019e06c855b009215d4021802b0b161f7c399959500ce0584031888927ca2edc1588a6880cf0364024804300ce03741b18c4481bb03640248043019e284206cc0490aea010c01580031602041445e8517112e0b4c57d40cb8086149428b80eb117a0de42968a68816f285c1b18c46814330dc1b18a0e8093316c021c0490142037406580b701b200dc45e855d0aea010c2b588b90fbe11942c64043ac0215d4015843327f21ccc3ef804281b358042ba851f0a3a2acc06c8aac81fb147428f855d0aea000c07e80d906c612ac07b8aa081b315ac2ae80d881fb13ac2ae8575000616141b184ab07fe03de2d3858c816f032c02480a101ba58042ba80b7117a) (ReplayFast.packedGroup 6 0x20dc380918d016e523401540238136019a00ec4a1226e02cc250804302364ab41e68207003a1284001857101c6008c036401d82364ab41e682070a76470405a80a700a60ea418a801d05924d8a08dc189031e1e6a00ec3cd075207540b995b3040e046c00e838d0a824d120b9c3cd075214ec2a48679268905c62bc947482d302c407b8357005505862398051083501be812806f04d640ba037cfe900ea01340b0900b04be3f040b4843508a202b44478ffb04ca068c7a9906706563ea4037903f0c2e0c3497f803482d33fa40b0900b04be3f042fd816908d6119c80c8ffb0b9e4874b1587fb1ea6472c28992211d4d05a612f8fc11fd2223c1328f532c5a3ea20b0c5f904ca3ea42e89025088a18942e880750bf21fe491490251d7a3d4c0e1811504be1d4c7e04155866a19cc40986ad0002206c3ae809c82a740842789006829f15ec0b287da8007000cafa414d800632020a5c00314c9051e0018baa8287000c29541418006303209fc003161d04f60018c3e8277000c634413580063212098c00317dd04be0018b848257000c5dd412580062a3a087c003189104160018c608207000c54e410180062afa07fc00314a503f60018bc681ef000c55b40f580062fca079c003195503c60018a3281d7000c61040dd80062f7206bc39f03bd033e1e3857d0dc620d439f939103ee1a8429940cb81e216ca006c56922f2003205cc57f0129028600183ec80ff0e9c17395f123a6167c169837b06fa0284114965d045e0c8403f81350d824d9442740a180060b4caf882e7226e028404480ab0cc201b47e38fd50caa2e6c59a8c61195603a4aa69566814344dcaf891d305a60ecc17386610006309c0018fc71faa19545cd8b3518c203a4aa6873f03ea073203fd19524e21b0403f409980062ca202ed55911c900be0e98312803f0204076400f8c2600bc01a400da26e007c5e6805d001e007c0068b76801f001c04c8036801b001c01b805d0afe025443c801f188a319417680690afe02542b7929f09461664649857d078e0e640e9922303aa32344b08c870abe1a34968864510461b4400791450f0217d43118651272209ec35086a50ec220143d9800d09621214329405d8006324400fc007006e017400f8099a7d64fa466c95d706e24b8cabc8310803f001c01b805d0ad24a7c04c857f012a21e41cb801f16c213d43c7915125a22e2204cc4b901ad007e02e8007006e15fc04a8879114644dc1cb80a103a6017400380370afe025443c88a32446379c3c6914b228a02e4a368a752722130407186a10132007c00640b998f2316c16e8355051d028619183de8137000c0b8405d800e00dc04d8cd903da4fc402e409ba26e001c01b80690006026c5cd8b6517261a340d0409b8142000ca7e8c58813315bc1888031082e07ba034c143279220140e48185062101960018ca4801b203c018800d0a220734214842e80bb000c6138c59195e576c63b40079de6001c06593b500d2001c0328c4516c20ee462d964f2af61e3402e8c3a80d3032c00393b5019615a403480b928d633342ce8545226e035c04d80cf0131035e2b4814305764f2204dc09b192502e603480cb0ad2001c27580650172050c9e480d70d8207240e780770622130c25e8f6f09c2124430885ca81af1fb427285450922165a05cd137000e019403480990172033e0a283bb18e62f04066c55f2d1902e6034800700ca026404dcc65263e210441a40999926228c63c83550442026a038c5810ea101a60658069019a032c1809223226e33342b88007079e4d8427595dd0492458404c803123f2461c971828506e60e3ca30834b02be4b3435080b9019e235c31686bd0836035c03880d9877644ec9c9407180e22e1c26c8bde81af0014645830516e9033e133893681730b5c05c826c819b032c03480cb000e13ac911913726c215a40ea95dd22c20264018918725c612141b983cf049251841a592cd0d7e4e9c13886532c290266aee80988197001c0128078818f000c1ee4079800601e2050c003105e1e546f38be480c70eec1b24007800e018c9e08bf900c64f0400380c709421b9433080fb019628545b080e90141031e03193c1000e032c2bc80c7226e4ccc25180cd09f215e49c5944f106a191417d40cd878a2ec43228808818f031c06580632782001c06685bf16c103369e08c448197018c9e0800718b5031e03193c1000e2852031c003000e00ac152806680bf000c152402b80063162003c063000e4d84250802b00be031c0a18c15185e0514604405f8056001c03184a126c21a349688823105245143b880c702460554601931f183500ae003806326c200ac02f80c7028632c40a28c7280bf00ac031800726c24b44aed8823228a556463c402ba26e018c00384a12666128c02f80c7028632642bc802a80bf001c03184a10b0212cc063812300be146404a8c86818f15a42c09187052e0f8a003c003000e309a05bc003195d02ce0018be4800f000c00383d700f30f7403340078006018c05983dd28e2001c03c8043263e20d48a894fc80f3000c642807918f9001e0bf80068167000c5148a432ab251c441a8cf7147d02c60018c768153000c5c640638152018c1eb80b10166478c17480b716b605140348b4c816f050c8c380c123c635546ac8f0d0f1a1e3c8a282932ab22d22059c0030286)) (q (ReplayFast.packedGroup 6 0x16f412d411d8a0a04720b0c5e102c107762b18914838b15a48c3804d101506fe010892c836f11e4948413d88960012075c13d01d5068695c84b904e506667f082951fcd065e2938004801f003c6714173822a1b943178197038605cca4589012a29065e0cb84ad01b9065e372808b0d9105ce00e817b02ba066a048c091000905be0bd92e524ce124c89b8a710c8a00745308173065a00dc0cd816f0dca3e520bdc569276d05ce0ae8a96810f186c043857f23ad04be03b9569235a0662092d1f91ede07345b84025804a3f42081c103036e1692088cfd31fa219ac7e641039cfe06bc7274009801241dc243920a81e706d40db8f23259a39b2078d159040e0ccc0788513057103c6a56863d01c103be31e922481d7040c1aa812481bb11f40e2800480cb2254002403b856a023a008d17f042900160088005190d00967e686691fa9001603280dd007600140128b1f02e6245c0ee40dd81ba3134078803b004a0bcc58f40dd81ba03ac01d8025163e03bc0799463145e52045ec95632aee307a079c025163e00ec0028aaf137e517c53795632aee29f2077c005156203740128b1f0076518c65440dd804a2c7c01d8cc101ba0192075c03b00ca00140128b1f14be0bccaca946316be048c5c080dd8dca065a01dc0f100ca1b9407987312296001401280dd034200ec0328731229603740d087350f7e05cc07586e501de2cfc173822907d503be0128b1f0e7620bc8c240eb804a2c7c342869b0221037606e803700ca1b9407780eb18da1adc6fd812f0d9103be03286e501e60014012803b96be245c01d817a81d701940b980eb0e610376398914b006e03bc06e8c6c81df019437286b70d9203bc6fd812f84c20e1a077c6b700ca1b9407987312296314c58d815f0dfa03ba079c731229603cc09780f1194606862d88ca6825f01943728005025e042452f412f825e019448b86e5004a2c7c09382fd000a05ee0ab8f22825f019437280f30e7620bc3989145004a2c7c5c18ca72ab246145a883ef167d044613e8b8081e7019437280f281d7452c07540f3ad4e0192078c005155903be2bf86b70a1e4f64437855103e903ae5bf80ddaa9e329a002c0dd01d60fc400282e50ace06c4205866101f63b9c4668a2c81d71b9406ec07f01ba009458f80cba8fa019a012c0ef01960074078812f01e655dc01280ea81df032c1d4856f02ba1b9489b87d518da4c2401b8ca70d5600d415580ef083604440d0963b007a1f2435c4111819605742b786e5261200746538c6d006e1aac01a83a9226e4b9424987a502f60444205417b920640dc3228b3e81df032c0ae856f0dca4c2400e8ca718da00dc3558035000e066c972930d0a8a167424984910f4a5a7434886bd0c324e741e5840b1f8240dc7f4902f258e3d4a065cc8700230044653405d8776217c3c6914506b615f425d939103e222da009d14d163500460088b1f00260eec17f8bd680272c7c2e2878d228a1e3c8a88733002601942b38b7f269e5654a1291710182048c31f868506523134b008cc919422ab445c81bf26c201c402e803680270e541dd85dd072a032c0f9914b228a07b48a482e10026172a065c57d0e463072008ca2d07ae0194006801118da07ec3a3817b19a634cc06580ef01b62ab4626845f06fe32820fdc01118da593c3c6914522960eec5bf857d0b7e526c0fb9391275a307407189248023593c3c69145072e0f5c032800d263e00dc0088b7f13322ab2008c3d700ca00340bd821700222ab46508385189905ee89b83d705d205ea0c4c35907760e5c663818883eb1b1431586c883e3057c35086fd006d00ee0919339007507be28d81292b5e56720f6cb7f06062f5a0eec1dd0076565203fc07f00cd079e1ca954b284a1a1431f94c526de048c9a8886c83130d0440192f7031217a433986310d521ffa049c68705de024a03ac569230e0f8cac380750411077e2be828c8397017c033408f811e02a20e3c05f005506468de8190838b07140e581c703be39e20f2c2d5050e0b620aac60502a904fe0da8fde827b0d641ad813c81ff580407f8801027d078e317840f08f507868a5948914c1077e0e584411d09072e0e281c708ae10fc73d41c788b6116411841c58f8a442c22e8447221907067a99025035e3fa20dec53d0f4106ce1dc81bc835306dc7a741a5926206a40d281b31e9d06a673081a91c9106f61cb9508834f0b041688c1a834314fc9a4419f90de4a7a0cbc69b1169064e2b181d10f1a092c3c7418f872a0ee40fb873f07b6073a0c4c3bb122105761d4815c830f0d44af780308307159c94f417b8cc2102c7ea41758c8a02ca0b9c6e50845047e178831d2711029e08f838c81370b94036800585ca0b9c5d286e505ca001408480fb014e0ea42b48e711dd619841d08645077a026c82182b310fa301c2af86d71046451498f811ba61200da053ca0728fa2bba04dca090efe277c2af8dea800b1b9417283a10c8a245c2ce84a3000a1a14369809b1851001600294cd1839026e411882b228a1c0c33686710566187caea939080a7197c2a3928e807b16aca88401d8482128401b800701ee029c1e6803d006e001c00e809b295a52bc2b8815f0942014c05840a78942010a04dc037000e1284053809b01ed029e00e84a10161026e01e80370942059c33080031ea5014e3558403263e) (q (ReplayFast.packedGroup 6 0x4c240014147a73e000a098d361000504ae99b80028237464c0014115a666000a087d2a10005041e9478002820b49740014101a4ce000a07fc57f000503de2b2800281eb160400140ed895a000a06ac59d0005031e2cc80028167165c00140b18b2a000a054c593000502862b480028133159c0014097a00607ec803408f841a085c80a40798afa32d2036c91f0dbd019e372800280cb000c2a485410b32154c1c5854f0ca5017e35d800e8087003c01b403ba77e2a8a01ccfe31e9213c47ef402f80f603b2016c4f31ed900ae23d8064803b17e40244017829e0402001c00300cd005600b80150096117a00dc18126d9000e00d80f700060264a3e80b3018d000e063803b003a37041e580fb011e19840018efa8037031c015802d005e010c01b80a900be068c01c8f0d003624bc7a381670161010e04d802d038e0264015803705e651f439891452ab20b9c07a402f80be00b40e38039013200ac01b81a303e60594017809b0ac63532017cf47036e3c32016c02b03460074017802d029a066c7a3402b818e00ac00d81a300be007407f84b90072026405894f30d0a544c050402b815200ac06383c9005a026401c804301360fa41d381751305010e0f982b501d219840019166805b00bc703402b8086017c0e981a3078e15f4abb80b100f201b40b4802b02c60bb439f8741229654943ba878d0c9e0cfc42f823b005a026c1e582d704ee025a017c02f02ba041401b802f007605bc97280c101aa00740cd82e50136041c33082b30381041e074810729e104160bd802e8203392420481ac8077046c017c1f1013655dc02f801d05ce00ec15a81311db203d4017810481ab0074044816d01aa096407b80910256051c04d820b029e045423c805f021e07c40cd832d01d204020a3c0d504b20074703819b02da035412c817e825705b406a825901ee02240af81ab0359040693685131d9e021476a8ed71db9035606a816d0112007409581470296381c04d9577020104ae06a814f031a06543cd40d58752061406a8843003a061c09591e7010a05b404480f703c602420c3c16d00bd061606a816d02ff053c07b40d5a38603541d487d501120a020b6c16d02de046e372811a82db05ec0ae81a3003a066c0a7c089035a06ac0d44147a5be0962098c01d01f500ee01d809a8257470c42187d501aa045493b8031030a096208fc3ab0022047c3678242819744c49a740b78966146c2ab407f9ce20fc412f892a80f33d14058407380ee09ca024c0730461008e79982011e61006e03c801b05ce01e400d80b700ce007404c807f01ee00e44c1863f0092008cafb8661085a0d241a8816d053a1afc2f8401b80f2032c00d8022819701e400e80990196051c07a80b70e7a04c42bc8079003a02642b1938b039620d4095873326ae053c130416da7a2061a0a7c0b702fe05b49f681cd03921984001806f1fa902de05b807881b315e406c401b856a026c00d40b7803a026405b80672c02071a078c3c7029d036e2b4858101b60c442458725022a062c40a80f080b7121c02d84db2c9100e601c809884e7159405684270c7909c60c192fa84bb433c86d820121c9096e12d8e611fea0826104900484b7096c00282191fe102f686b90cb0402438a05ac0bd016a127a124c6451681088e85b90b9040242f2103d25b0f8e127a0f2c595067906fe7928fde83730214936820a827f3c4c09f900482831e34b1b41359cda40041049010824f399c80582192049040e73082171cb903f6731825d1cc103ae10380eb1fee07fc80340eb844608447f84039824e071a00dc3c9049245040f286bf0072006a050c0ff038e03ac0488127037215ac0b3803722ae137c0df805b014103ae09380ff01d60d5ca79947d1306553434280fd0c7e20d4173856b2bee04d425c9157102e33540df822b015a12bc0814135a8fa03f40758135006e55641698140814354d425780a1012221ea07fc0ff038e019a07fc0ff016d081e8018ff3040e4052136c22b1381098607b816f04c210345278a6104da29c455c89c12aee0b1453f426d81ee05bc1f2426181ee27041368a71074e1b9473883ef04c109b60b78a4f0c8a5094372816f149e032432283a310561d9c9cd8a7f05ca0fc2130c19b295a0f342c094ae847b198407d84d302263b9a11cc48709b507a611e8239040e08b4869413b9f9e13bc7e5410f83d258740ac40eb81d604ec1ab810e84bb08b472d425b9cba080472d40b380fe02ca12cc007006d095e72e84ef1cc1042e123805b0215095605a925b108a03e203ec0fb01f201f420641ad9cb23f8c0d68f48823715a4003811a80230f3c0084231904e08c2128c4ad1f91093e1d38e70849b13243584247848e401c81082011fed092e8159001045a40d2123c247042e08b47f84247a00a081c7fa4245a612090629e886f260633820ded02109e63d420cfc57f037a09140cf423da192435410090de8473431c10b90c282a7054c7a84233a136080484c4231886a1082002c453000908be22a8004845b1144002422b89520012111c44d000908862908004843f1464002421b8892001210cc4470009085e2228004842b110c002421188820012106c43f0009082621e8004840f10ec0024201887200120ffc437000907f622e800483f7115c00241f58c4200120f8c01d0151061e1e8818683db) (ReplayFast.packedGroup 6 0x402018c099016500ae01580ab01760114018802b25f6091c05d85eb00ce1b2a022c0bb00fe011435a81ca808b00c401580bb25f6091c032811b0056014420d8487013a01140eb807c808b046c05d82e50056046c07c803125f6011404d8edd1dc6085c770407d813203d40ae83cd0212155403e83e7014d01fe05d8099005600c408d817b01f2019c8d980c72742040c2a2863b02f201fc03b81c30df6476c24891a082070df41ba814e81f30b9407d40bb823609ac015404582360114172877e808b046c17281028057019c07c8045006200aa03ec0bb059201f2022c113023601140e781cd00ce05cc09a404582021244237806705ca042407d8661008a1dfc0934113822611a408041138c1a00c4b3681cc81f3073c0b981cc813b58e40a4809d2a8224fc8b781c904ca3dbc7e780b59f96085c7e8409f813e02d204ed16f04d2550201ccf49007213cc79285e3013901360d68021017203b4026840f006e3d2401c84f31e4a02763ac8034809b008404a80b901ea00dc28d8b8902ca3d22010c099044206b40d1803701fe02cc0499293009a4be4423802116e23f7c40582011d6501d603a804d111e5ad4095409781ea5ad40568205004204ba035d0630dd204aa016c09d005a429a015c6c90d964d6c035802a811f025c04780f8812f025c80241058862287202cc051013203540a68067006e06dc08280592006404c04784ef036200d202cc25900b10416056826d00ee373202cc099020a08ac02c89e9144a275c2bc83952af61c8c50e8a072292043e512806313f103a655c811305b22a8c17080d9072629c2069c0fd077a03a408e80d3021e03fc25c946d072e0502087c10f01d20ef41e3957b180e04dc269825915de36fc1ca878d01b2452c03086a1291247440af800e826f16c425d914b17f21e34a468dbf15dd047607e8067028e026e08084a30236043c03383bd023a093c04d817101d2092208ec3bd0cc2043c033904305661954abd8c06821f0a9c51c41038cc2019c82140fd90fa2e2207cd0210422404a06dcd71042e35a205ace6320420864803406f80de2caa057cb270d562c22052c4792449001607e800503fa08bc7fa4005a04200147fb409f820607f410d9004812703fc07b8426810704f406d406ba0ce073a014c009083a03fc04c8095005212e426e818d02d200cc035403f8a221afc123402983ca002420e8029048e098c27586bf0d8200d4135826902aa088a01ed6b7044d00a604c80ff029a121c019888d00a20dac004805102c24e1420d907722d602640a68491090e00cc018803d0052085c8d49574805301ac0e486a1013203fc2e491a9005200340ec4029815e002420e818b096203fc27581a31de600a48ba94d7234203ec15a8fa5205a3a8c7a8903120423f946ba902f041e0a44112803f0bfe18c456f87490e9a4aac1d186eb0fce1f341988093028501ae07f880f0a0a071201ec05100d500c604c80ff0037019c063400981fe026406380670036027c10e803d02c20024018403d821e051c25c848702e900c600d80ab10f2027c05280ff083641dc04c85ab029a12442438033111a00c4427851505d2525a004c009013e1f1c041800d0079020e04f801b043a02ac05280ff0132053406381a909720474035c16122d61b1a01ec0ff001203ec15a809f0f8e029400d821d0156068c0cf8183032a072424781a920ce00cc25c81d902c2106c17e86c723524c0c01e825f1f9500f603581f5007a43d47c3921b215901ae855911521e6592c7c2403d83ea199487b90af24363e22004c09f0036087405580a501fe06049f4867527d6060c1b884b904aa00248b5832f02b6550a00dc0ab013e02940df803d27d24fac1b88255065e01ac981801b03d101ae01e93eb01fe0294422809f01f202ac0c0819f02fe02d431f91f327d20dc412a832f28de0e0443c864b0266550c0df84a30d8e07ec342826f00d61dfc336880722a248bc512406f8caa2bba035c0e3011201bc08681a70e364544917403d813e02ac0bf81bf026e0264019808310f202940d181c726424c0c8f7842f0d8e16dc2d5803d0d3e081c17e803500d607c20e3c0ab037e091a01ec0ff01321224446803103b6071425f8503007a07242f2875f098e071a0fdc0ff0d8e4f6418f81d8826f02ac033824a810703fc25c91db026e020a00dc0ff0132031c1329543003606040ad86bb0a2107c676d8ee1045a3b8a035d57503e201ac7f2822d1fb907c67df8fbd0cca3f020dfc1bf04d6098c13484eb03ca1afc360803502ab3e647d881551fad01ae03592fe83cb02640a541cb80ce1b220e3c3d504e9071604c81db2331056e0e180ff009a211410280292bae056a09ec1c5041a04f486141c5a1a2080486240dba1a643740ff90c68007036c00141b784e2000a0d8ceb1000506a60f2800280e701cc001419f8482000a0cac24500050636b4f800283173384001418784a2000a084c109000501f603e8002810f021c001417382e6000a05cc0b9000506160e28002825f04bc001405d80ba000a0c1c19f000501d603a800280a7014c001417f8306000a067c0cf000501c60388002801b0034001417b8362000a0bac653000505be37e8002812b0254001416d8cb6000a0b4c91b0005059e699800282c72084001415da8e6000a0a7d3b30005053694f80028297)))) (q (q (ReplayFast.packedGroup 6 0x2e3c00bc025002e007c07f800104b200dc07a85712aee304c5778027072a034c8a74025802e007c000877f003a549200bc0f5003e0ef407f800104b2198407d801700de3b9a00bc01f002e03d41298571077a07e48a5802e802f03d41de866101f6005a00fc025003e0ee4649401f804a324c0128a3d005a0e5407f8001004a00dc2b88dbf229e1e343c7879101c6452c399871d28ba07dc0af803917ce0324a2f80d71962048c00f822b0fb100e62dd8c78805b03fc00082591656009607f800104b200dc0128a252af600b43c688d900722b7c8a489d080730094512802d005f1e346df402d80020f1c2b8802c804b00941e380010ae2593c3c6802da29600740fb402789660f1c0e98dbf072a15843c6878f229e25cc697914b0f661ccc07380e5275a07dca97865102d60314378402581fe000412c8b15006e55ec632947d22922f3200fc0ed0e9500760af8042802f069c7734001804a000400e808701fe151c29d8545002e4bec2f1846b08fe137c74785b5030e014c02a8237054609ba00bc01d003e03fc07a81b9002d009600e801f01fe183479291d7010a005a000c01d0002009c0128001005a007400f80ff041604945b891d723b20122016c01d003e03fc07a8ef10272166c00b802781fe4bec79285e308d61d643634001804a007400f80ff01ea000477881390b36005c03d82c28003009400e8087003e03fc01b80f5000211e40cd80850b36022c7b7920d242e475c10583710b6a189c2359551134e0994aaa81108003005c17e808701fe03d497d8f250bc611ac3ac847f006a17cc0de929300720c7ca8a923b00821744ab087fb0ff2481433182270002011c0164025803e00bc0ab9293004a007407f8085004d00be00f805f0416017c777837506e214ec0f58887004a007404380ff01ea3c94017955b05be0ba4aef405f804a007407f87f5004f475c2db885a804b007407f8027004a1fd48eb91d923f2012631386c6804b007400f853b0a8a3bbc0f58373004a0694090807b0621009600e80ff0049009e00e801f01fe055c94980258116531c7b7401d803a03fc01b8025003a03fc01b802700be0352013c049003a007c07f803700ce03540078dcd0d7e4a4c0a98151004e056408b866903821984a3087a4804f019c06a80ff006e007400786bf01ba012400f929302a23734051815305865454013811726de03840b692db0cd20702033c01d01fe00dc06a800f0d7e023a024c01d01fe00dc0248545001e035435d86bf2a26023a024c01d01fe00dc012c0a900cd0076053808101ea009407f8479003e00dc055920d041603d407f819b065a18bc09f801d00920d1c12f807c803b0cb42778035068e00740da8ed71f65007678c801d1e15029e0548023003d009605380ab01da009405380ab01fe03d4058862f08ee066c966832d08f2007c29d94c7068e203409f8495009206640da8f151e3219ac78d40499f7658bc024402581fe03d405892cd2a1a029c055862f08ee10440cd8ef10d3e07b48d582e9004902c605380ab01da48da055c0ff01ea11e4052825b2c92027a053c01f010202a4011408181ea03fc04080a5003e00dc1108e610d320854802408181ea03fc2a281e3259a5702011c0ff01ea40ac0798fee803f03fc01b8023010203fc00f80f501da02ac55c8a61078e029c01b8571001e057c0cd84ff16360b1c3a2864f10761b82055c0ff24265a2c364408181aa007e55c80ff006e2a8c1cb80b10156007c6cd80b4803f03fc01b8ab9015203d455180a7072e02c405580b501024c1400f925b0b5616d4012816d05c21932011c6a1004502d60538ab901fe00dc55183bb072e02c4055808701b20f7c35086ab0f1a24649a1823520e902c655c83bb01ea057c0f085dc8157003c35093be814f2ae407a823c8137057c35084f302de00da041cb89010631cc1cb96370f1a452cb3880370d6e451453a93ad01c6193c16380fc8107077c658407f81ea011202cc051048d012e0158260803300640258184807b00f4123826b023500f60528037001e00f41238629006e0164131826b0d421ae48d5891301d202f202cc24704c609ac0528083069d00f6052824704c609a401b8221007a0d3c02c86bf0d7a441c84790ff222642d48938047121d0166196834f1f063dfc7bd8f611ee21af402392cf19a23e4201ec0370442091c131826904d6066c7ba80370442241c7cc822321a6431c84e85db06b6011c01e404583aa1244197933b075a08e4068403ba26e275a011c03b1571006e04c801a801302ac7e7800900524bec05a4009801200a401b400980fe002402c8044801300240118161013a09a47cc8fcd1e1a3f1c247849106160ab43238bb480473f3c03f84eb2592008c86184ef219a020e35f825c804701fc10084eb2592002401182230346098c11982691f320c2c827874d23da0d7419a90db0d7e436203fc47509d64b2406a86bf00fb04ec01a40598946068c2398058808b128c0418029259100260e18008808700240e6403980723f8a004c0ab0086107400492fa808700a401b804500861afc0074043805200dc00781c9008a010c0148037016202a4019824702a6036c243855504720462021c0450346010c35f805901d5010e0c18042808b02ac022803725f6019e815901109e23d5a022c00902961074285402b8056) (ReplayFast.packedGroup 6 0x6600080070022075c00e8023039e027c12d809900b602ca007c0030002075c00e802303460244012800f1cc23964110819706b216e401b93f1005a068463f400f8002000c04881a3001e26340b380e32c3e04341ac835b0e361cccacf80191176316a00cc00100e631fa007c00103460e540ce9159040a0ecc1e8807307be1e3c399959f1961002e00180010032004c00e8023002e002ca3e8bcd01320254063801b003e2a8c0128035004e00a401b82570276003c03b80ad04d60162014c03527e205a46328c8d0252518c0cb8735011a06ea013c001002e025404c80b300224fc463280270d0a1b1c83186e90409009e2b1801729e6064409181290a0e3112012c0010132031c04a86bf004a1bb4b2f402580020264059809503ae027c123848700a21554b5a80970a0a081200fc0010006005c04a8099018e006c00e81310086001c632817d02ee00dc008931f0d5620e401a871d0d7e043408580e3109d006e001808901222a8c098800718ca00dc00886ab013e1afc01a400b80060e5411f878f0e660eec0e8878d228a00742b195950246002c00f81c9030200dc2bc93bf263e1a8c37085fd0ca200ac00d8785096631ca005c00100060e5411f878f22a250948b885d30e664d3c06180c50ac61e4438e83bb03a21e34109914527e20f4401b91590af24efc35180e30dc217f40868651005616a40058785096a1bda00fc00300024544a12863f22e21a143999595024652041dd801f00da29c404a8939025a2acc546824d2a0a015c20d401f8002332404a8003072a5674aca812329024a4c10580ef0126315400f8be08033000c0008013003a00641cb964f012a1e4438e8025149e024408680e322b2059c1e8866100de2c241ac8fe8804b04c400380af01b200da00ec001094600c200cc0171629004e00b801d162a009400e8acb0032010c1cb815f002608fa00ec003004a006400b801d16ee158c1d1947d168208fcb22878d0f1e1a148a287332b2a048c0e78029006e4efcaac931f0d422d4c5b686c7023e09a431a8b60803b0074001857d03a2005c58d95250e7e452c3a2873322a21e3441d93910d4217f43288dbf12c2158c9a7959522e2509406181230d0a174c33981cf0d8e1ee43b080290012099c4088785006e18d4259868e804b00640218b2b02be00645c7801719260ee46df81b30f1a048c8a581cf03ee00a401240198006005c0178019149e298455188910f6900660008003012a08ac0178017012200cc0138b770ac651f466483bb2c8a33fc5a08b6101961a1431f80c10031009e00180170afa55dc013803b182651f40678bcd191a58043f28197188a31946b8829e807700040018dbf072a1e343c7946d0e6612e4ace8082806700040018095005e005c5658b152aee009c0ef839715de58dc584878d079e018497791ef068a4bc2017c0011572005c04a8b8f1656324c0138dbf03661e3c09489391961009e01b8221004d00460008010805b000404c80b30066027c002850320e5008600180911fc639644478020804f000c04881f302ca39840528f4e802326bc7b78204800728f40168033004e000c0178115002201fc01cc075000a01ac12d402f805e00b41dd8027000621644eb82ff13f200e44e08cc9142a041440c81890f1e15e406f4039805e04c4099809d143a28e40a28a14805b00040838002804f000c0178027147a27a42be89d7072a1c8c503803913f2033c51c957b22922872013ca3d000600bc013948d005a0e4c4f4805d142900b689b88df13ba01744f94027938200460348258800728f40169137000628f4008802713d2275c2be802f146e27042b08029003a063a013c027147a00b601783bb146e03344fc4027804e004451e8003005a00ec3bf8661005e0d6450e89e92a4a057c0d781ab25e21054743403b800200bc1ac835b013202cc3af89e12292283a016c0b900050046008800327e200bc01383591439009e00080951fc6065c51b401180062704003c1810085000e0008095147a00bc1eb8033000628e44f48a37004e00b498f8a1d0022275c0ea8007138212ec08791811429004601783d701e2043c4e080112c022852016c9e9147220d441d883d0e661d143ca9671138209644eb950111b2517450a89f9023e2872013ca390efe4eb441d883d0e8a1e54b388dbf004e2702001ca39005e0f5c0168003115a1dfc3308a3d0af21b8441a88370e661c0451b821f21c60ba401d84b30af2567c4e08131008628740af83be800700b40018a3d00020f4c1018a390af226340af8a370082087c259813111d62872020c02f072a270451b8221016e08240f740038006009e12c89d6800700044c687d3013202cc063802d07a6080c01989d7226e01140018247004e0cbc35f88cf0c7900e64f4830313ad00be00b8a24805b000404a402b83a2013a013c0a1101900661149174802b005400c40258af601e2011c0651ad90036015800c803f158c0f3401b81ee064a00bc01b0003005c054800101fe007c011804a803f000408080a9205603fc000804b003e06bc026401f81523d5a00bc1010003005c07f800104b203d4565801701ea27a400b80f516ee03fc01b8571072a007c1dd823f01b21e343c787930d4e1a8c8a286e10ca2074400b80ff006e03d42b8853b0a8a158c02781dd0f0e12cc5c4401f81ea)) (q (ReplayFast.packedGroup 2 0xf1cb278a7114fe1e3426c80cd00c645140af8ab3152e4e4404d85c08013000405080b3001a00740118163008a00e2003c0170016324c0058b2b0002004c0058095072a003c55c80190132000400180090112001c00880430262007400b80b304d6091c0858491090e01c419d82e92cfe02fc1ef80e30e09) (q (ReplayFast.packedGroup 1 0x2c001800f000a418c12d400f801a005491240038002000c04880a10166031c0069293004216e400a8847007e00f2005c003002e2ae45308aa32aee) (ReplayFast.packedGroup 0 0x3800100120284059800d003a008c89b8095008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33787 : (runProg 6 (evenMask 217) (s33787,get4 s33787 0) p33787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z769,(R Z4814 u72 72),Z769,Z769⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5520 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6568 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z127 65),Z4074,Z7534,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4972,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5693,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2939 113),Z6857,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z357,(R (R Z4338 u39 39) u103 103),(R (R Z7729 u64 64) u92 92),Z357⟩,⟨Z1310,Z5120,Z1310,Z1310⟩,⟨Z2229,(R Z6144 u108 108),Z2229,Z2229⟩,⟨Z3333,(R Z7166 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z545,Z4567,Z545,Z545⟩,⟨(R u93 Z1492 93),Z5270,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3589,(R Z7361 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z25 65)⟩,⟨(R Z904 u20 20),(R (R Z4848 u72 72) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1788 u39 39),Z5546,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2634 56),(R Z6640 u108 108),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z176,(R Z4118 u127 127),(R (R Z7577 u24 24) u64 64),Z176⟩,⟨Z1136,Z5002,Z1136,Z1136⟩,⟨(R u102 Z1976 102),(R (R Z5761 u39 39) u103 103),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2999,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4402,(R Z7816 u64 64),Z455⟩,⟨(R Z1354 u92 92),Z5150,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2251,Z6204,Z2251,Z2251⟩,⟨Z3399,(R (R Z7200 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z564,Z4650,Z564,Z564⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5420,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2490 49),(R Z6376 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3641,(R (R Z7403 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z957 u20 20),(R (R Z4888 u72 72) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1824,(R Z5597 u127 127),Z1824,Z1824⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6708 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z247,Z4166,(R (R (R Z7642 u24 24) u64 64) u92 92),Z247⟩,⟨(R Z1171 u24 24),Z5058,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),Z5964,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),Z6957,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z497,(R Z4468 u127 127),Z497,Z497⟩,⟨Z1382,(R (R Z5214 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R Z6268 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z7291 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4743 u39 39) u72 72) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3716,(R (R Z7419 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4021 u72 72),(R Z7512 u92 92),(R u1 Z89 1)⟩,⟨(R u84 Z1022 84),(R (R Z4929 u39 39) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1844,(R Z5646 u127 127),Z1844,Z1844⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4223 u39 39) u103 103),(R (R Z7668 u24 24) u108 108),(R Z294 u72 72)⟩,⟨(R u84 Z1228 84),Z5095,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2184 u108 108),(R Z6026 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4521 u39 39) u103 103),Z513,Z513⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5239 u39 39) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2336 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3524,(R Z7313 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z694 u16 16),(R Z4771 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5481 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6496 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3760,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R (R Z7456 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z774 u80 80),(R Z4819 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u38 38),Z5525,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2600,Z6584,Z2600,Z2600⟩⟩,⟨⟨Z141,Z4079,(R Z7546 u108 108),Z141⟩,⟨Z1091,Z4980,Z1091,Z1091⟩,⟨(R u102 Z1953 102),Z5711,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u62 Z2953 62),(R (R Z6868 u64 64) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z376 u24 24),Z4348,(R Z7767 u64 64),(R Z376 u24 24)⟩,⟨Z1317,(R (R Z5130 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2235,Z6172,Z2235,Z2235⟩,⟨Z3351,(R (R Z7188 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z550,(R (R Z4622 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1497 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u16 16),(R (R Z6344 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3596,Z7366,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),(R Z4854 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1811,(R (R (R Z5565 u39 39) u103 103) u127 127),Z1811,Z1811⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6652 u64 64) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u84 Z183 84),Z4123,(R Z7596 u64 64),(R u84 Z183 84)⟩,⟨Z1142,Z5007,Z1142,Z1142⟩,⟨(R u56 Z2049 56),(R Z5773 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3017,(R (R Z6943 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z472,Z4426,(R Z7845 u64 64),Z472⟩,⟨Z1358,(R (R Z5167 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2260,Z6224,Z2260,Z2260⟩,⟨Z3427,Z7206,Z3427,Z3427⟩⟩,⟨⟨Z569,(R Z4670 u127 127),Z569,Z569⟩,⟨(R u93 Z1529 93),Z5425,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3647,(R (R Z7407 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z61,(R Z3983 u72 72),(R (R (R Z7488 u16 16) u64 64) u80 80),Z61⟩,⟨(R u84 Z967 84),Z4909,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u102 Z2770 102),(R (R Z6764 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z261,Z4194,(R Z7646 u24 24),Z261⟩,⟨Z1177,Z5062,Z1177,Z1177⟩,⟨Z2151,Z5976,Z2151,Z2151⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7021 u64 64) u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z501,Z4476,Z501,Z501⟩,⟨(R Z1407 u92 92),(R Z5221 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),Z6284,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4751 u72 72),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1580 93),(R Z5453 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z6448 u64 64),Z2522,Z2522⟩,⟨Z3724,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4032 u72 72),(R Z7517 u92 92),(R u1 Z99 1)⟩,⟨(R u84 Z1031 84),Z4953,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨(R u56 Z2846 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z308,Z4228,(R (R Z7684 u24 24) u64 64),Z308⟩,⟨(R (R Z1251 u72 72) u120 120),Z5103,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2188 u108 108),(R (R Z6044 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,(R (R Z7080 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z524,Z4526,Z524,Z524⟩,⟨(R u29 Z1474 29),Z5247,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3536,(R Z7319 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4776 u39 39) u72 72) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5488,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2555 113),(R Z6516 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3764,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3847,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4827 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1750 102),Z5532,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2612 113),(R Z6600 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z159,(R (R Z4089 u39 39) u103 103),Z7558,Z159⟩,⟨Z1114,(R Z4990 u127 127),Z1114,Z1114⟩,⟨(R u102 Z1963 102),(R (R Z5727 u39 39) u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2975 124),(R (R Z6917 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z406,Z4370,(R Z7776 u108 108),Z406⟩,⟨Z1327,(R Z5137 u127 127),Z1327,Z1327⟩,⟨(R Z2239 u108 108),Z6180,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R (R Z7192 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z556,(R (R Z4626 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1501 29),Z5292,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6350,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3617,(R Z7380 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7476 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z924 84),(R Z4862 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1815,Z5572,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4142,(R Z7604 u64 64),(R u1 Z195 1)⟩,⟨Z1146,(R Z5020 u127 127),Z1146,Z1146⟩,⟨Z2083,(R (R (R Z5822 u39 39) u103 103) u127 127),Z2083,Z2083⟩,⟨(R u124 Z3029 124),(R Z6948 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z483,(R (R Z4439 u39 39) u103 103),Z483,Z483⟩,⟨Z1366,Z5178,Z1366,Z1366⟩,⟨(R u45 Z2297 45),Z6238,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3451,(R Z7228 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z579,(R Z4706 u127 127),Z579,Z579⟩,⟨(R Z1552 u126 126),Z5432,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),(R Z6406 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u72 72),(R Z7494 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z971 84),Z4914,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1832,Z5611,Z1832,Z1832⟩,⟨(R u56 Z2789 56),(R Z6778 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z273 u38 38),Z4203,(R Z7652 u24 24),(R Z273 u38 38)⟩,⟨Z1184,Z5068,Z1184,Z1184⟩,⟨Z2158,Z5992,Z2158,Z2158⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7057 u92 92),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z505,Z4487,Z505,Z505⟩,⟨(R Z1411 u92 92),Z5225,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3496,(R (R Z7301 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4756 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),Z5458,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z6464 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,Z7522,(R u1 Z103 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4958 u39 39) u103 103),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1857,(R Z5671 u127 127),Z1857,Z1857⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6809,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z340,(R Z4250 u127 127),(R Z7697 u92 92),Z340⟩,⟨(R u93 Z1281 93),Z5108,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z3321,Z7085,Z3321,Z3321⟩⟩,⟨⟨Z535,(R Z4551 u127 127),Z535,Z535⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2382,Z2382⟩,⟨Z3566,(R Z7325 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z722,(R Z4799 u72 72),Z722,Z722⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5498 u127 127),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨Z2574,(R Z6526 u92 92),Z2574,Z2574⟩,⟨Z3771,(R (R Z7444 u16 16) u80 80),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R (R Z7464 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4837 u72 72) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1756 102),Z5537,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2616 113),(R Z6626 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4094,(R Z7568 u24 24),(R Z165 u20 20)⟩,⟨Z1122,Z4995,Z1122,Z1122⟩,⟨(R u102 Z1972 102),(R Z5737 u127 127),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2987 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4391 u39 39) u103 103),(R Z7797 u108 108),(R u65 Z441 65)⟩,⟨Z1343,Z5142,Z1343,Z1343⟩,⟨Z2244,(R Z6188 u24 24),Z2244,Z2244⟩,⟨Z3392,(R (R Z7196 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z560,(R (R Z4632 u39 39) u103 103),Z560,Z560⟩,⟨(R u29 Z1505 29),(R Z5302 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6360 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3632,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R (R Z7480 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z934,(R (R (R Z4877 u39 39) u72 72) u103 103),Z934,Z934⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R Z6697 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4159 u39 39) u103 103),(R (R Z7634 u24 24) u92 92),(R u65 Z227 65)⟩,⟨Z1161,(R (R (R Z5035 u39 39) u103 103) u127 127),Z1161,Z1161⟩,⟨(R u109 Z2110 109),(R Z5842 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u127 127),Z6953,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z491,Z4450,Z491,Z491⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6250 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3456,(R Z7246 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z586 u16 16),(R Z4738 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1556 29),Z5437,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6420,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3703,(R (R Z7415 u16 16) u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4017 u39 39) u72 72) u103 103),Z7499,(R u65 Z69 65)⟩,⟨(R u84 Z1016 84),Z4923,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1836,(R (R Z5627 u39 39) u103 103),Z1836,Z1836⟩,⟨Z2805,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2805,Z2805⟩⟩,⟨⟨Z290,Z4211,(R Z7658 u24 24),Z290⟩,⟨Z1197,Z5090,Z1197,Z1197⟩,⟨Z2179,Z6012,Z2179,Z2179⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z509,(R Z4511 u127 127),Z509,Z509⟩,⟨Z1419,Z5230,Z1419,Z1419⟩,⟨(R u45 Z2330 45),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3503,Z7307,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4761 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5466,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2531 49),(R Z6480 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3741,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,Z7529,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4966,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),(R (R (R Z5686 u39 39) u103 103) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6849 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4316,(R (R Z7705 u92 92) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5115,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,(R Z6100 u64 64),Z2210,Z2210⟩,⟨Z3327,(R (R Z7107 u24 24) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z541,Z4562,Z541,Z541⟩,⟨(R u93 Z1488 93),Z5261,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3579,(R (R Z7342 u24 24) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5513 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6544 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3793,(R (R Z7448 u16 16) u80 80),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z7453 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R Z4815 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6572,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z128 65),Z4075,Z7536,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4973,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5697 u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2942,(R Z6862 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z360,(R (R Z4339 u39 39) u103 103),(R Z7740 u64 64),Z360⟩,⟨Z1311,Z5122,Z1311,Z1311⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨Z3335,(R Z7169 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z546,Z4568,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5271,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3591,(R Z7363 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z26 65)⟩,⟨(R Z905 u20 20),(R Z4849 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1789,(R (R Z5559 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u56 Z2640 56),(R Z6644 u108 108),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4119 u127 127),(R Z7585 u92 92),(R u84 Z177 84)⟩,⟨Z1137,(R (R Z5004 u39 39) u103 103),Z1137,Z1137⟩,⟨Z2030,(R (R Z5762 u39 39) u103 103),Z2030,Z2030⟩,⟨Z3011,(R (R Z6940 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z459,(R Z4418 u127 127),(R (R Z7822 u64 64) u108 108),Z459⟩,⟨(R Z1355 u92 92),(R Z5156 u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2253,(R Z6208 u108 108),Z2253,Z2253⟩,⟨Z3413,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z565,Z4651,Z565,Z565⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5421,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2492 49),Z6384,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3642,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3973 u72 72),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z958 u20 20),(R (R Z4897 u72 72) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6716 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z249,Z4167,(R Z7643 u24 24),Z249⟩,⟨(R Z1172 u24 24),Z5059,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6958 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z498,Z4470,Z498,Z498⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6272,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R (R Z7293 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z593,(R Z4744 u72 72),Z593,Z593⟩,⟨(R u29 Z1567 29),Z5447,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3718,(R (R Z7421 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4023 u72 72),(R Z7513 u92 92),(R u1 Z90 1)⟩,⟨(R u84 Z1025 84),Z4930,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6787 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z300,(R (R Z4224 u39 39) u103 103),(R (R Z7669 u24 24) u108 108),Z300⟩,⟨Z1229,Z5096,Z1229,Z1229⟩,⟨(R Z2185 u108 108),(R Z6028 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3237 u61 61),(R (R Z7076 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z518,(R (R Z4522 u39 39) u103 103),Z518,Z518⟩,⟨(R u29 Z1468 29),Z5241,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6310 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3527,Z7314,Z3527,Z3527⟩⟩,⟨⟨(R Z695 u16 16),(R Z4772 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5482 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6500 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3761,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R (R Z7457 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z776,(R Z4821 u72 72),Z776,Z776⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6588,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z146,Z4082,(R Z7547 u108 108),Z146⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨(R u102 Z1954 102),(R Z5716 u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 Z2964 62),(R Z6882 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4350,(R Z7769 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1321,Z5131,Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R (R Z6173 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3352,(R (R Z7189 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R Z4623 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3613,(R Z7369 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z921 84),(R (R Z4858 u72 72) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1812 u103 103),Z5566,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2668 124),Z6660,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u84 Z187 84),Z4130,Z7599,(R u84 Z187 84)⟩,⟨Z1143,(R Z5011 u127 127),Z1143,Z1143⟩,⟨(R u56 Z2050 56),(R Z5782 u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,(R (R Z6944 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z475,Z4430,Z475,Z475⟩,⟨(R Z1359 u92 92),(R (R (R Z5171 u39 39) u103 103) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2265 u60 60),Z6228,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3430,Z7209,Z3430,Z3430⟩⟩,⟨⟨Z573,(R Z4672 u127 127),Z573,Z573⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z6398 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3649,(R (R Z7408 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u72 72),(R Z7490 u92 92),(R u65 Z62 65)⟩,⟨(R u84 Z968 84),Z4910,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1829,(R Z5607 u127 127),Z1829,Z1829⟩,⟨(R u102 Z2779 102),Z6766,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z264,Z4196,(R Z7648 u24 24),Z264⟩,⟨Z1180,(R (R Z5065 u39 39) u103 103),Z1180,Z1180⟩,⟨Z2152,Z5980,Z2152,Z2152⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7035 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z502,(R (R Z4482 u39 39) u103 103),Z502,Z502⟩,⟨(R Z1408 u92 92),Z5222,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z6288,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R (R Z7298 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4753 u72 72),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1581 93),Z5454,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z6452 u24 24) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3726,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4045 u72 72) u127 127),(R Z7519 u92 92),(R u1 Z100 1)⟩,⟨(R u84 Z1034 84),Z4954,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1851,(R Z5662 u127 127),Z1851,Z1851⟩,⟨(R u56 Z2852 56),(R (R Z6791 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z314,Z4230,(R (R Z7686 u24 24) u64 64),Z314⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3318,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z525,Z4527,Z525,Z525⟩,⟨(R u29 Z1475 29),Z5248,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3540,(R Z7320 u24 24),Z3540,Z3540⟩⟩,⟨⟨(R Z719 u80 80),(R Z4777 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u92 92),Z5489,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2556 113),(R Z6520 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3765,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3850,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1751 102),(R (R Z5534 u39 39) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2613 113),(R Z6604 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4090 u39 39) u103 103),Z7559,(R Z162 u20 20)⟩,⟨(R Z1116 u24 24),Z4991,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1966 102),(R (R (R Z5731 u39 39) u103 103) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2976 124),(R Z6931 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R (R Z7781 u64 64) u108 108),(R u1 Z408 1)⟩,⟨Z1329,Z5138,Z1329,Z1329⟩,⟨(R Z2240 u108 108),Z6182,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,(R (R Z7193 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z557,(R (R Z4627 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1502 29),Z5293,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,Z6352,Z2469,Z2469⟩,⟨Z3618,(R (R Z7382 u64 64) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7477 u16 16) u80 80),Z35⟩,⟨Z926,(R Z4863 u72 72),Z926,Z926⟩,⟨(R Z1817 u103 103),(R Z5576 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2687 49),Z6680,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4146,(R Z7611 u64 64),(R u1 Z207 1)⟩,⟨Z1147,(R (R Z5029 u39 39) u103 103),Z1147,Z1147⟩,⟨(R u45 Z2084 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),Z6949,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z486,Z4442,Z486,Z486⟩,⟨Z1368,(R Z5182 u127 127),Z1368,Z1368⟩,⟨(R u45 Z2298 45),Z6240,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3452,(R Z7229 u24 24),Z3452,Z3452⟩⟩,⟨⟨Z580,(R Z4733 u72 72),Z580,Z580⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6408 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3665,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u72 72),Z7495,(R u65 Z66 65)⟩,⟨Z979,Z4916,Z979,Z979⟩,⟨Z1833,(R Z5616 u127 127),Z1833,Z1833⟩,⟨(R u56 Z2792 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z281,Z4206,(R (R Z7653 u24 24) u108 108),Z281⟩,⟨Z1193,(R Z5072 u127 127),Z1193,Z1193⟩,⟨Z2159,Z5996,Z2159,Z2159⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z506,Z4490,Z506,Z506⟩,⟨Z1412,(R (R Z5227 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3498,(R (R Z7303 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4757 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z5459,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3735,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R Z7524 u108 108),(R u1 Z104 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4959,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1860,(R (R Z5680 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u49 Z2895 49),(R Z6817 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,(R Z4252 u127 127),(R Z7699 u92 92),Z343⟩,⟨(R u93 Z1286 93),Z5109,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨Z536,(R Z4552 u127 127),Z536,Z536⟩,⟨(R u93 Z1485 93),(R Z5257 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3572,(R (R Z7332 u24 24) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z724,(R Z4800 u72 72),Z724,Z724⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5502 u127 127),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2575,(R Z6528 u92 92),Z2575,Z2575⟩,⟨Z3773,(R (R Z7445 u16 16) u80 80),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R (R Z7465 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R Z5541 u127 127),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R Z6628 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4095,(R Z7569 u24 24),(R Z166 u20 20)⟩,⟨Z1132,Z4996,Z1132,Z1132⟩,⟨(R u102 Z1973 102),Z5738,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2988 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4392 u39 39) u103 103),(R Z7799 u108 108),(R u65 Z446 65)⟩,⟨Z1350,Z5143,Z1350,Z1350⟩,⟨Z2246,(R Z6190 u92 92),Z2246,Z2246⟩,⟨Z3393,(R (R Z7197 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z561,(R (R (R Z4646 u39 39) u103 103) u127 127),Z561,Z561⟩,⟨(R u29 Z1506 29),(R Z5306 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),Z6364,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3633,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R Z7481 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z936,(R (R (R Z4878 u39 39) u72 72) u103 103),Z936,Z936⟩,⟨Z1821,(R (R Z5590 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z6700 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4160 u39 39) u103 103),(R (R Z7635 u24 24) u92 92),(R u65 Z232 65)⟩,⟨Z1167,(R Z5041 u127 127),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z5846 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),Z6954,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z492,Z4452,Z492,Z492⟩,⟨Z1375,Z5210,Z1375,Z1375⟩,⟨(R u109 Z2313 109),(R Z6252 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,(R Z7265 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z587 u16 16),(R Z4739 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1557 29),Z5438,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6424 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3707,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7500 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),Z4925,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,(R (R (R Z5631 u39 39) u103 103) u127 127),Z1837,Z1837⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6783 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4214,(R (R Z7659 u24 24) u64 64),(R u102 Z291 102)⟩,⟨Z1198,Z5091,Z1198,Z1198⟩,⟨Z2180,Z6016,Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7072 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z510,(R Z4512 u127 127),Z510,Z510⟩,⟨Z1425,(R Z5234 u127 127),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3505,(R Z7309 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4767 u72 72) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5467,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6484 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3756,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R Z7530 u64 64),(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),Z4968,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1868 u108 108),Z5687,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2928 113),Z6850,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4318,(R Z7710 u92 92),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z5116,Z1304,Z1304⟩,⟨Z2211,(R (R Z6110 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3328,(R Z7114 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z542,Z4563,Z542,Z542⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3581,(R (R Z7346 u92 92) u108 108),Z3581,Z3581⟩⟩,⟨⟨Z750,(R Z4806 u72 72),Z750,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6548,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3794,(R (R Z7449 u16 16) u80 80),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z4816 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z6576 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z129 65),Z4077,Z7537,(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z4974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5701 u127 127),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2946,(R Z6863 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z366,Z4341,(R Z7747 u64 64),Z366⟩,⟨Z1315,(R Z5126 u127 127),Z1315,Z1315⟩,⟨Z2231,(R Z6168 u64 64),Z2231,Z2231⟩,⟨Z3337,(R (R Z7173 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z547,(R Z4586 u127 127),Z547,Z547⟩,⟨(R u93 Z1495 93),Z5272,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z6341 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3594,Z7364,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),(R (R (R Z4851 u39 39) u72 72) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1799,(R (R Z5560 u39 39) u103 103),Z1799,Z1799⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6648 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4120 u127 127),(R Z7586 u92 92),(R u84 Z181 84)⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨(R u56 Z2047 56),(R (R Z5763 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3012,(R (R Z6941 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z466,(R Z4420 u127 127),(R (R Z7829 u64 64) u108 108),Z466⟩,⟨(R Z1356 u92 92),(R (R Z5165 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2255,Z6212,Z2255,Z2255⟩,⟨Z3417,Z7202,Z3417,Z3417⟩⟩,⟨⟨Z567,Z4654,Z567,Z567⟩,⟨(R u93 Z1527 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),Z6388,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3644,(R (R Z7405 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u72 72),(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z959 u20 20),Z4904,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,(R (R Z5600 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6749 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z258,(R Z4186 u127 127),(R Z7644 u24 24),Z258⟩,⟨(R Z1173 u24 24),Z5060,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,(R (R Z5969 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6970 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z499,Z4474,Z499,Z499⟩,⟨Z1400,Z5216,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6276,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R (R Z7294 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4745 u72 72),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1568 29),Z5448,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6444,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u72 72),(R (R Z7515 u92 92) u108 108),(R u1 Z91 1)⟩,⟨(R u84 Z1027 84),Z4932,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1847,(R (R Z5655 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u56 Z2841 56),(R (R Z6788 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z302,Z4226,(R (R (R Z7672 u24 24) u64 64) u108 108),Z302⟩,⟨(R u84 Z1232 84),(R Z5101 u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2186 u108 108),Z6036,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3309 124),(R (R Z7077 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z519,(R (R Z4523 u39 39) u103 103),Z519,Z519⟩,⟨(R u29 Z1471 29),Z5242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3528,Z7317,Z3528,Z3528⟩⟩,⟨⟨Z696,(R Z4773 u72 72),Z696,Z696⟩,⟨Z1641,(R (R Z5483 u39 39) u103 103),Z1641,Z1641⟩,⟨(R u113 Z2553 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3762,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R (R Z7458 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z830,(R (R Z4825 u72 72) u127 127),Z830,Z830⟩,⟨(R Z1737 u38 38),Z5527,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z148,Z4083,(R Z7550 u108 108),Z148⟩,⟨Z1101,(R (R Z4983 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u102 Z1961 102),(R (R Z5725 u39 39) u103 103),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u62 Z2965 62),(R (R Z6902 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4366 u127 127),Z7770,(R (R Z378 u16 16) u24 24)⟩,⟨Z1322,Z5132,Z1322,Z1322⟩,⟨(R Z2237 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z554,(R (R Z4624 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1499 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3614,(R Z7370 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R (R Z7474 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1813 u103 103),Z5567,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6664,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z189 u72 72),Z4134,Z7600,(R Z189 u72 72)⟩,⟨Z1144,(R (R Z5013 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u102 Z2067 102),(R (R Z5817 u39 39) u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z3023 u60 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z478,Z4431,Z478,Z478⟩,⟨Z1360,Z5173,Z1360,Z1360⟩,⟨(R Z2266 u60 60),(R (R Z6234 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3433,Z7213,Z3433,Z3433⟩⟩,⟨⟨Z574,(R Z4690 u127 127),Z574,Z574⟩,⟨(R u93 Z1532 93),(R Z5430 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6400 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3651,(R (R Z7409 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3992 u72 72),Z7491,(R u65 Z63 65)⟩,⟨(R u84 Z969 84),Z4911,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,(R (R Z5609 u39 39) u103 103),Z1830,Z1830⟩,⟨(R (R Z2782 u120 120) u126 126),Z6770,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4198,(R Z7650 u24 24),(R Z270 u38 38)⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨Z2156,(R Z5984 u24 24),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7038 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z503,(R (R Z4483 u39 39) u103 103),Z503,Z503⟩,⟨(R Z1409 u92 92),Z5223,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6290 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3493,(R (R Z7299 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4754 u72 72),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1582 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R Z6456 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3729,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4046 u72 72) u127 127),(R Z7520 u92 92),(R u1 Z101 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4955,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1854,(R (R Z5664 u39 39) u103 103),Z1854,Z1854⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z4231,(R (R Z7687 u24 24) u64 64),(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),Z5105,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2193,Z6068,Z2193,Z2193⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩,⟨⟨Z530,Z4531,Z530,Z530⟩,⟨(R u29 Z1477 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3542,Z7322,Z3542,Z3542⟩⟩,⟨⟨(R Z720 u80 80),(R Z4779 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5493 u127 127),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2557 113),(R Z6522 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3767,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3852,(R (R Z7462 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1753,Z5535,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z163,(R (R Z4091 u39 39) u103 103),(R Z7560 u64 64),Z163⟩,⟨(R Z1117 u24 24),Z4992,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1969 102),Z5732,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2982,(R (R Z6932 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z4378,Z7783,(R u65 Z434 65)⟩,⟨Z1330,(R (R Z5140 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨Z3380,(R (R Z7194 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z558,(R (R Z4628 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1503 29),(R Z5297 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2475,(R Z6356 u24 24),Z2475,Z2475⟩,⟨Z3619,(R Z7391 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z927,(R (R Z4867 u72 72) u127 127),Z927,Z927⟩,⟨Z1818,(R Z5580 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2688 49),(R Z6688 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R (R Z7617 u64 64) u108 108),(R u65 Z221 65)⟩,⟨Z1148,(R (R Z5030 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u45 Z2096 45),(R (R (R Z5827 u39 39) u103 103) u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3034 124),Z6950,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z488,Z4443,Z488,Z488⟩,⟨Z1369,(R Z5186 u127 127),Z1369,Z1369⟩,⟨(R u45 Z2302 45),Z6244,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3454,(R Z7230 u24 24),Z3454,Z3454⟩⟩,⟨⟨Z581,(R Z4734 u72 72),Z581,Z581⟩,⟨(R u29 Z1554 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6412,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3668,(R (R Z7413 u16 16) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u72 72),Z7496,(R u65 Z67 65)⟩,⟨Z980,(R Z4920 u127 127),Z980,Z980⟩,⟨Z1834,(R (R Z5625 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u56 Z2796 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u102 Z282 102),Z4207,(R Z7654 u24 24),(R u102 Z282 102)⟩,⟨Z1195,Z5088,Z1195,Z1195⟩,⟨Z2170,(R Z6004 u108 108),Z2170,Z2170⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z507,Z4494,Z507,Z507⟩,⟨Z1414,Z5228,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,(R (R Z7305 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4758 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u127 127),(R Z5463 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2529 49),(R Z6472 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3737,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,Z7525,(R u65 Z115 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4961,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1863,(R (R Z5681 u39 39) u103 103),Z1863,Z1863⟩,⟨(R Z2916 u61 61),(R Z6847 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z347 u72 72),Z4313,(R Z7700 u92 92),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z6096,Z2205,Z2205⟩,⟨Z3324,(R Z7088 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z537,(R (R Z4559 u39 39) u103 103),Z537,Z537⟩,⟨(R u93 Z1486 93),Z5258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R (R Z6325 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3575,(R (R Z7336 u24 24) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z745 u16 16),(R Z4801 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3774,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7466 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R Z5543 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2626,(R Z6632 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z167 u20 20),Z4098,(R (R Z7571 u24 24) u108 108),(R Z167 u20 20)⟩,⟨Z1133,Z4997,Z1133,Z1133⟩,⟨(R u102 Z1974 102),(R Z5742 u127 127),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2992,(R (R Z6936 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4396,(R Z7800 u108 108),(R u65 Z447 65)⟩,⟨Z1352,(R Z5147 u127 127),Z1352,Z1352⟩,⟨Z2247,(R Z6192 u92 92),Z2247,Z2247⟩,⟨Z3395,(R (R Z7198 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z562,(R (R (R Z4647 u39 39) u103 103) u127 127),Z562,Z562⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5418,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6366,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3635,(R (R Z7401 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z953,(R (R (R (R Z4882 u39 39) u72 72) u103 103) u127 127),Z953,Z953⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨Z2731,Z6704,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4162,(R (R (R Z7636 u24 24) u92 92) u108 108),(R u65 Z233 65)⟩,⟨(R Z1169 u24 24),(R Z5046 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2116 109),(R Z5856 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),Z6955,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z495,(R Z4466 u127 127),Z495,Z495⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6256,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R Z7271 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z588 u16 16),(R Z4740 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5442 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R (R Z7417 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7505 u24 24) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),Z4926,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1838,Z5632,Z1838,Z1838⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4215,(R (R Z7660 u24 24) u108 108),(R u102 Z292 102)⟩,⟨Z1199,Z5092,Z1199,Z1199⟩,⟨Z2182,Z6020,Z2182,Z2182⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7073 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z511,Z4514,Z511,Z511⟩,⟨(R (R Z1437 u20 20) u60 60),Z5236,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,Z7310,Z3506,Z3506⟩⟩,⟨⟨Z671,(R Z4769 u72 72),Z671,Z671⟩,⟨(R (R Z1629 u16 16) u64 64),Z5468,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6488 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3758,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R Z7532 u108 108),(R u65 Z125 65)⟩,⟨Z1065,Z4969,Z1065,Z1065⟩,⟨(R Z1869 u108 108),Z5688,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2933 113),(R Z6855 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4322,(R (R Z7711 u64 64) u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,Z5117,Z1307,Z1307⟩,⟨Z2212,(R (R Z6112 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3329,(R Z7124 u92 92),Z3329,Z3329⟩⟩,⟨⟨Z543,Z4564,Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z5267 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R (R Z6333 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3582,(R Z7349 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z767,(R (R Z4812 u72 72) u127 127),Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6552,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3797,(R (R Z7450 u16 16) u80 80),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R (R Z7455 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4818 u39 39) u72 72) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1733 u38 38),(R (R Z5524 u39 39) u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2591 49),Z6580,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4078,(R Z7538 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R Z4978 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1951 102),(R (R Z5709 u39 39) u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 Z2952 62),(R Z6865 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4342,(R (R Z7753 u64 64) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1316,Z5127,Z1316,Z1316⟩,⟨Z2232,Z6170,Z2232,Z2232⟩,⟨Z3339,(R Z7177 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z548,(R Z4588 u127 127),Z548,Z548⟩,⟨(R u93 Z1496 93),(R Z5276 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),(R (R Z6342 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3595,Z7365,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R Z907 u20 20),(R Z4852 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1800,(R (R Z5561 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u124 Z2662 124),(R (R Z6650 u64 64) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z182,Z4122,(R Z7590 u108 108),Z182⟩,⟨Z1141,Z5006,Z1141,Z1141⟩,⟨Z2048,(R (R (R Z5767 u39 39) u103 103) u127 127),Z2048,Z2048⟩,⟨Z3016,(R (R Z6942 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z471,Z4422,(R (R Z7831 u64 64) u108 108),Z471⟩,⟨(R Z1357 u92 92),(R (R Z5166 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2257,Z6220,Z2257,Z2257⟩,⟨Z3422,(R Z7204 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z568,Z4656,Z568,Z568⟩,⟨(R u93 Z1528 93),Z5424,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3645,(R (R Z7406 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3975 u72 72),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R Z960 u20 20),Z4906,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1827,Z5601,Z1827,Z1827⟩,⟨(R u62 Z2752 62),(R Z6763 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z259,(R Z4188 u127 127),(R (R Z7645 u24 24) u108 108),Z259⟩,⟨Z1175,Z5061,Z1175,Z1175⟩,⟨Z2150,(R (R Z5972 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6975 u24 24) u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z500,Z4475,Z500,Z500⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6280,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4750 u72 72) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1569 29),Z5449,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R Z6446 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3722,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4026 u72 72),(R Z7516 u92 92),(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),(R Z4936 u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1848,Z5656,Z1848,Z1848⟩,⟨(R u56 Z2843 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z305,Z4227,(R Z7678 u24 24),Z305⟩,⟨(R u84 Z1238 84),Z5102,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2187,(R (R Z6042 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7078 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z522,(R (R Z4524 u39 39) u103 103),Z522,Z522⟩,⟨(R u29 Z1473 29),(R Z5246 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6313 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3531,Z7318,Z3531,Z3531⟩⟩,⟨⟨Z714,(R Z4774 u72 72),Z714,Z714⟩,⟨Z1647,(R (R (R Z5487 u39 39) u103 103) u127 127),Z1647,Z1647⟩,⟨(R u113 Z2554 113),(R Z6512 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3763,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3843,(R (R Z7459 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4826 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1749 102),(R Z5531 u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2605 113),Z6596,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z152,Z4084,(R (R Z7551 u64 64) u108 108),Z152⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨(R u102 Z1962 102),(R (R Z5726 u39 39) u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2970 u60 60),Z6903,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4368 u127 127),(R Z7775 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1323,Z5133,Z1323,Z1323⟩,⟨(R Z2238 u108 108),(R (R Z6176 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z555,(R (R Z4625 u39 39) u103 103),Z555,Z555⟩,⟨Z1500,(R (R (R Z5291 u39 39) u103 103) u127 127),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3615,(R Z7376 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R (R Z7475 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z923 84),(R Z4861 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1814 u103 103),(R Z5571 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6668,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z194,Z4138,Z7601,Z194⟩,⟨Z1145,Z5014,Z1145,Z1145⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5818 u39 39) u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3028 124),Z6946,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z481,(R (R Z4438 u39 39) u103 103),Z481,Z481⟩,⟨Z1362,(R Z5177 u127 127),Z1362,Z1362⟩,⟨(R Z2268 u60 60),(R (R Z6236 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3434,(R Z7216 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z575,(R Z4692 u127 127),Z575,Z575⟩,⟨(R u93 Z1534 93),Z5431,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R Z6404 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3652,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3994 u72 72),Z7492,(R u65 Z64 65)⟩,⟨(R u84 Z970 84),(R (R Z4913 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨Z2787,Z6771,Z2787,Z2787⟩⟩,⟨⟨(R Z271 u38 38),Z4202,(R (R Z7651 u24 24) u64 64),(R Z271 u38 38)⟩,⟨Z1183,Z5067,Z1183,Z1183⟩,⟨Z2157,(R Z5988 u92 92),Z2157,Z2157⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z504,Z4486,Z504,Z504⟩,⟨(R Z1410 u92 92),Z5224,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6292 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3495,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4755 u72 72),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1590 93),Z5457,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z6460 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3732,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R (R Z7521 u64 64) u92 92),(R u1 Z102 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4956,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6805 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4234,(R (R Z7696 u64 64) u92 92),(R Z323 u39 39)⟩,⟨(R u29 Z1267 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨Z3320,(R Z7084 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z531,(R Z4550 u127 127),Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),Z5252,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3564,Z7323,Z3564,Z3564⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4783 u72 72) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1656 u80 80),Z5494,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6524 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3769,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R (R Z7463 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1755 102),Z5536,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2615 113),Z6624,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4092 u39 39) u103 103),(R (R Z7567 u24 24) u92 92),(R Z164 u20 20)⟩,⟨(R Z1119 u24 24),(R (R Z4994 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1971 102),Z5733,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u124 Z2986 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4390 u39 39) u103 103),(R Z7795 u64 64),(R u65 Z440 65)⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨Z2243,(R Z6185 u24 24),Z2243,Z2243⟩,⟨Z3385,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z559,(R (R Z4631 u39 39) u103 103),Z559,Z559⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5298,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6358 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3620,(R (R Z7398 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z7479 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z929,(R (R (R Z4876 u39 39) u72 72) u103 103),Z929,Z929⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6696,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4158 u39 39) u103 103),(R (R Z7633 u24 24) u92 92),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z5031 u39 39) u103 103),Z1160,Z1160⟩,⟨Z2107,(R (R (R Z5831 u39 39) u103 103) u127 127),Z2107,Z2107⟩,⟨(R u124 Z3035 124),(R Z6952 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z489,Z4446,Z489,Z489⟩,⟨Z1370,Z5208,Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R Z6248 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3455,(R Z7240 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z585,(R Z4736 u72 72),Z585,Z585⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3670,(R (R Z7414 u16 16) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4009 u72 72),Z7498,(R u65 Z68 65)⟩,⟨Z988,Z4922,Z988,Z988⟩,⟨Z1835,(R (R Z5626 u39 39) u103 103),Z1835,Z1835⟩,⟨Z2802,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u102 Z283 102),Z4210,(R Z7656 u24 24),(R u102 Z283 102)⟩,⟨Z1196,Z5089,Z1196,Z1196⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,(R Z4510 u127 127),Z508,Z508⟩,⟨Z1416,Z5229,Z1416,Z1416⟩,⟨Z2329,(R (R Z6300 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3501,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4760 u39 39) u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R (R Z5465 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6476 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3739,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,Z7528,(R u65 Z116 65)⟩,⟨Z1042,(R Z4965 u127 127),Z1042,Z1042⟩,⟨(R Z1865 u108 108),(R (R Z5682 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2921 113),Z6848,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4314,(R Z7701 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5114 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z6098 u64 64),Z2209,Z2209⟩,⟨Z3325,(R Z7096 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z539,(R (R Z4560 u39 39) u103 103),Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3578,(R Z7341 u24 24),Z3578,Z3578⟩⟩,⟨⟨(R Z747 u16 16),(R Z4802 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5511,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6536,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3787,(R (R Z7447 u16 16) u80 80),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z883,(R Z4842 u72 72),Z883,Z883⟩,⟨(R Z1786 u39 39),Z5544,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,(R Z6636 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z175 84),Z4099,(R Z7576 u24 24),(R u84 Z175 84)⟩,⟨Z1134,(R Z5001 u127 127),Z1134,Z1134⟩,⟨(R u102 Z1975 102),(R Z5746 u127 127),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2997 u126 126),(R (R Z6937 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4398,(R (R Z7802 u64 64) u108 108),(R u65 Z452 65)⟩,⟨Z1353,(R (R Z5149 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2249,Z6200,Z2249,Z2249⟩,⟨Z3397,(R (R Z7199 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z563,(R (R (R Z4648 u39 39) u103 103) u127 127),Z563,Z563⟩,⟨(R u29 Z1508 29),Z5419,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6368,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3639,(R (R Z7402 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3919,(R (R Z7483 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z954,(R Z4884 u72 72),Z954,Z954⟩,⟨Z1823,Z5593,Z1823,Z1823⟩,⟨Z2734,(R Z6706 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z244,Z4163,(R (R Z7641 u24 24) u92 92),Z244⟩,⟨(R Z1170 u24 24),(R Z5050 u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),Z5960,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),Z6956,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z496,(R Z4467 u127 127),Z496,Z496⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R (R Z7277 u64 64) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z590 u16 16),(R Z4741 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1565 29),Z5443,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R (R Z7418 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7511 u24 24) u64 64),Z88⟩,⟨(R u84 Z1021 84),Z4927,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1840,(R Z5642 u127 127),Z1840,Z1840⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6785 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4222 u39 39) u103 103),(R (R Z7667 u24 24) u108 108),(R u102 Z293 102)⟩,⟨Z1200,(R (R Z5094 u39 39) u103 103),Z1200,Z1200⟩,⟨(R Z2183 u108 108),Z6024,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7074 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z512,Z4515,Z512,Z512⟩,⟨(R (R Z1438 u20 20) u60 60),Z5237,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3517,Z7311,Z3517,Z3517⟩⟩,⟨⟨(R Z692 u16 16),(R Z4770 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5472 u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3759,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,Z7533,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),(R Z5692 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6856 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,Z4326,(R (R (R Z7717 u64 64) u92 92) u108 108),Z354⟩,⟨Z1309,(R (R Z5119 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2215,Z6116,Z2215,Z2215⟩,⟨Z3331,(R (R Z7157 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z544,Z4566,Z544,Z544⟩,⟨(R u93 Z1491 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3585,(R Z7355 u108 108),Z3585,Z3585⟩⟩,⟨⟨Z768,(R Z4813 u72 72),Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6564,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3799,(R (R Z7451 u16 16) u80 80),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33787 ok33787)
