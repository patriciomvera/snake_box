import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 7084360467899201519662) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407054918) (lf 138002668650576) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9224480056519836713138) (lf 8560181053094384680996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9740205152083120300036) (lf 1144001175226662928) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1515577) (lf 9298167919530025418806) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 7231763265011608305676) (lf 53332287348821) (lf 53332287348821)) (node (lf 1157564759124213952) (lf 134155988795496) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12147925125) (lf 6715371534432717832222) (lf 12147925125) (lf 12147925125)) (node (lf 8523341879) (lf 936833943771676680) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 134149948997646) (lf 1843297) (lf 1843297)) (node (lf 3326265) (lf 1153055660595642472) (lf 3326265) (lf 3326265))) (node (node (lf 88859811120685952352403462) (lf 98967321215016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 11141341222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1044925280483049494) (lf 16577781959) (lf 16577781959)) (lf 3539325))) (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (node (lf 16308920467) (lf 109962840309806) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 630578720528236552) (lf 14027432137) (lf 14027432137)) (node (lf 1135041811574325428) (lf 7305739406784581795878) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3020005387) (lf 918828887084204048) (lf 3020005387) (lf 3020005387)) (node (lf 864792845495992488) (lf 9298167925027583557696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 7674593209172499939340) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 9076689898154307928120) (lf 3260681) (lf 3260681))) (node (node (lf 156134677839884) (lf 8264925058224903012382) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 1130511268005314572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1044913185855569934) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 57727112241189) (lf 112161460944936) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 13288824902) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925323) (lf 2097174) (lf 1925323) (lf 1925323)) (lf 107215269134352))) (node (node (node (lf 11074084997) (lf 1144026463994478659) (lf 11074084997) (lf 11074084997)) (node (lf 101716973625493) (lf 7822239241346715402292) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 9002758780282980319240) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372058511608756486326) (lf 140748629147686) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154255887) (lf 1144013269854748688) (lf 3154255887) (lf 3154255887)) (node (lf 1466539) (lf 8265096220299510841420) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 7674737324360576057356) (lf 8389402717) (lf 8389402717)) (node (lf 3473693) (lf 9002947964452679057476) (lf 3473693) (lf 3473693))) (node (node (lf 15033958558) (lf 9371810767442782191646) (lf 15033958558) (lf 15033958558)) (node (lf 1663171) (lf 747682760227078164) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8560027921910960783380) (lf 7047258181) (lf 7047258181)) (lf 3211609)) (node (node (lf 128104447385737) (lf 7084360466799689891884) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747652) (lf 882806692436803640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369609389) (lf 140751447654422) (lf 15369609389) (lf 15369609389)) (lf 878297595452440606))) (node (node (node (lf 4764917767) (lf 1144037463741677664) (lf 4764917767) (lf 4764917767)) (node (lf 30239992635415) (lf 9371954894725486215220) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 8560172030501967134728) (lf 52232775720983) (lf 52232775720983)) (node (lf 115457101795695841518534718) (lf 134153572876356) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10035389073414974177288) (lf 1144024264971190288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389107757) (lf 9298167937122211463254) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 9002677718788222386190) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 9003056051943247773766) (lf 3309863) (lf 3309863))) (node (node (lf 95119098552453) (lf 138549069316126) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 101165472088086) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 1153029266679037972) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 7896125292435443646508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 1044942876092203076) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958097) (lf 107763145932836) (lf 1958097) (lf 1958097)) (lf 900812295390167080)))) (node (node (node (node (lf 548871) (lf 1008913530995081268) (lf 548871) (lf 548871)) (node (lf 1071961176664260774) (lf 7527091332868290822190) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879004368910) (lf 1130537660848177232) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104664576213) (lf 1107975676206186532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13490004101) (lf 864783491727163408) (lf 13490004101) (lf 13490004101)) (node (lf 35737953542185) (lf 9372080996614564446262) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438565960) (lf 81373255860236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260675) (lf 17181868148) (lf 3260675) (lf 3260675))) (node (node (lf 954862087049461892) (lf 92369580261406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575607) (lf 1044920334828765192) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 828740402667782158) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 127005875314855) (lf 7379562412976084877352) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 882796796832153638) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 882796790993436694) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3441023))) (node (node (node (lf 872488965) (lf 1135014321366990912) (lf 872488965) (lf 872488965)) (node (lf 29140480991253) (lf 112161863598126) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 8559928836122088685576) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 9002839861568947552294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5167751181) (lf 819750793317302288) (lf 5167751181) (lf 5167751181)) (node (lf 516139) (lf 9372081002112122585152) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 114358605185036) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 1044936275599753272) (lf 3408145) (lf 3408145))) (node (node (lf 1279072875734794252) (lf 6715425577628246376478) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 175926223011896) (lf 85221547114508) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 1153055654555844622) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 31338833158153) (lf 9298113868637915480104) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 1269848) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925325) (lf 1044936275599491094) (lf 1925325) (lf 1925325)) (lf 116561319460880))) (node (node (node (lf 13221601413) (lf 1008922877850550356) (lf 13221601413) (lf 13221601413)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 108860778528776) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072827) (lf 108863999754296) (lf 2072827) (lf 2072827))) (node (node (lf 96217938911367) (lf 963870381587218448) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 9371909871923351961676) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 936825694213242892) (lf 761941) (lf 761941)) (node (lf 3408159) (lf 140750642413636) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 112160789856286) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 1130504671472320532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 8560036929110215540756) (lf 6778560549) (lf 6778560549)) (lf 3391835)) (node (node (lf 8560118005452542083208) (lf 9297969755648862617644) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249731208) (lf 936849887965347896) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 17180590102) (lf 69826438324271) (lf 69826438324271)) (lf 918841536971112478))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 8560181037701221892104) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099733975230) (lf 127556637229126) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1204243) (lf 1144026463994478608) (lf 1204243) (lf 1204243)) (node (lf 16980123837) (lf 139653010145376) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 90169483231246) (lf 778327) (lf 778327)) (node (lf 3391789) (lf 1044949469739286608) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 7084324435803647606824) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 10402594838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 9002947938064399990804) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 1351104630041640972) (lf 8265096202707324796972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432077) (lf 140754334285892) (lf 14027432077) (lf 14027432077)) (node (lf 2105577) (lf 127554355527716) (lf 2105577) (lf 2105577)) (lf 963877533915988008)))) (node (node (node (node (lf 1335429) (lf 1008913531129298998) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 7527136368864564609070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 138004279394392) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461493) (lf 101166210285606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1006739467) (lf 11274616848) (lf 1006739467) (lf 1006739467)) (node (lf 101717107974313) (lf 8265060184905422045248) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 891789696731103244) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 882806687940509752) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 7895981169550786134046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 1130484879725854732) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 8560172033800502018062) (lf 17248821471) (lf 17248821471)) (lf 3440961)) (node (node (lf 6715398561535624495238) (lf 7822320299542938452008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 137999850078246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353596925313064) (lf 13153894422) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 92369916026920))) (node (node (node (lf 1409392645) (lf 13422362691) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 738665111585325064) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 891803991590617126) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 918828891447050372) (lf 1144009971319816208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548467) (lf 116561655005256) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 134149814779916) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 1153049060304551992) (lf 3277077) (lf 3277077))) (node (node (lf 1288081174635470870) (lf 7896026205547059920926) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17248559289) (lf 1130537656284774412) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 882786895388655636) (lf 1990891) (lf 1990891)) (lf 3457357)) (node (node (lf 10920940896786378440712) (lf 9298167911833444024360) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 15973179502) (lf 110514274869385) (lf 110514274869385)) (node (lf 2072805) (lf 140750642249750) (lf 2072805) (lf 2072805)) (lf 1597456))) (node (node (node (lf 7231862348606289805445) (lf 1144030866671910996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002839869819446395028) (lf 9298059832039456702516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 134149546344456) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 130854232637496) (lf 2072701) (lf 2072701))) (node (node (lf 95668115988618) (lf 918839882200645648) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362575925) (lf 139651667968076) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1153035863212032012) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 936857580050448454) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1130531059751780372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445)) (lf 3375457)) (node (node (lf 3154485291) (lf 100067101294636) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 1130531062167699512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718439) (lf 6789149506826970382372) (lf 17114718439) (lf 17114718439)) (lf 10603749406))) (node (node (node (lf 891803995215036551) (lf 756691601501437968) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 135801968418983) (lf 8265060179407863906358) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 9076734907762302648328) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304359002337) (lf 127557308317776) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1220629) (lf 14362001424) (lf 1220629) (lf 1220629)) (node (lf 1135012671898681516) (lf 747682759421771784) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778271) (lf 747675609374965774) (lf 778271) (lf 778271)) (node (lf 3457327) (lf 9003056057440805912656) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855906) (lf 9297933724652820332584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 138005219033110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 140747421188116) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 11611234469) (lf 117659287601196) (lf 11611234469) (lf 11611234469)) (node (lf 8117504253868195217548) (lf 138001997561926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753462165712) (lf 7231952429390097743908) (lf 140753462165712) (lf 140753462165712)) (lf 878297596391964716)))) (node (node (node (node (lf 1335431) (lf 918839882200670272) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 105564793733166) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1130537662458789992) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980596) (lf 134151559610406) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624270987) (lf 810742494416699408) (lf 13624270987) (lf 13624270987)) (node (lf 12416639145) (lf 116561118134336) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 7231862344203410636812) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 7674737348549831868472) (lf 3547567) (lf 3547567))) (node (node (lf 12349243528) (lf 9371720695450234617886) (lf 12349243528) (lf 12349243528)) (node (lf 17114325167) (lf 16845471756) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 8560181040999756775438) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 9298059825442386935848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 12349300792) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 15570108438) (lf 15638241449) (lf 15638241449)) (lf 107213926793232))) (node (node (node (lf 4630683653) (lf 954875284275494988) (lf 4630683653) (lf 4630683653)) (node (lf 99517816152213) (lf 9371954891426951331886) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 91268592222216) (lf 1744981) (lf 1744981)) (node (lf 1144050111280365750) (lf 936839987864404006) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1140973579) (lf 918833285130780688) (lf 1140973579) (lf 1140973579)) (node (lf 1564851) (lf 123158724870216) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1153022669072302092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293463) (lf 9002902928456405270596) (lf 3293463) (lf 3293463))) (node (node (lf 999903581552459918) (lf 7896071241543333707806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 16845488142) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1098959680723664916) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 101716168335497) (lf 8264925065921484406828) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 16510050422) (lf 128107132035269) (lf 128107132035269)) (node (lf 2072749) (lf 1098987168514752534) (lf 2072749) (lf 2072749)) (lf 139651063988240))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 8265096207105371308084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 1153022668803866632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345000124) (lf 108864805060676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 44531361898509) (lf 1144019866924613648) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074925) (lf 138552693194836) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1153049057351761932) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 1153035867104346182) (lf 3326245) (lf 3326245))) (node (node (lf 88253503491431971867082756) (lf 9371909846634584522782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 137999715434518) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 828743701202665492) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 936856485035114564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 8560036937906308562980) (lf 140203773452463) (lf 140203773452463)) (lf 774711505823563816))) (node (node (node (lf 40134926016521) (lf 918821190502694928) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107989974287311026) (lf 116560447045686) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135254830145746) (lf 9003056017858387312648) (lf 135254830145746) (lf 135254830145746)) (node (lf 17249050849) (lf 15972810840) (lf 17249050849) (lf 17249050849))) (node (node (lf 5704687637) (lf 17046683664) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 108861181181966) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 1099005860212703320) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 891802896575283236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 11006148630) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 1130538759688732742) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 9002839860469435924516) (lf 16443662515) (lf 16443662515)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 155653) (lf 13087653934) (lf 155653) (lf 155653)) (node (lf 105015105872015) (lf 8264952088618760306734) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588385046542) (lf 1044949473161969744) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007157) (lf 9076689887159191650340) (lf 2007157) (lf 2007157))) (node (node (lf 11342520455) (lf 783718697226534928) (lf 11342520455) (lf 11342520455)) (node (lf 35737953558581) (lf 9371954895824997842998) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 639588118806249484) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 17181769832) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 7084306415907579953182) (lf 14295408773) (lf 14295408773)) (node (lf 4228243487) (lf 1130517864806744072) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 135249460641806) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 1153056760912593012) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 7379517376979811090472) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 16845684774) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1098968476816801814) (lf 16577781927) (lf 16577781927)) (lf 3359103))) (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (node (lf 8929043885775664726162) (lf 7822338317239982850094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 6051171642093026263048) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 7674674288259443916838) (lf 2023543) (lf 2023543))) (node (node (lf 3020038157) (lf 11543085072) (lf 3020038157) (lf 3020038157)) (node (lf 516157) (lf 9371954901322555981888) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 101164465455116) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 1153030368606601272) (lf 3293449) (lf 3293449))) (node (node (lf 156136825323532) (lf 95668115193886) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047702584) (lf 891797947766325260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1098956382189322254) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 31338833174537) (lf 9298077839840896450600) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 16845946950) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925291) (lf 882806686598234134) (lf 1925291) (lf 1925291)) (lf 109964249595920))) (node (node (node (lf 13221568645) (lf 1144026468625399884) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025317) (lf 8264961099116549947444) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 1153012773199069192) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056315) (lf 9003056034351061729318) (lf 2056315) (lf 2056315))) (node (node (lf 2080497675) (lf 864791188308672528) (lf 2080497675) (lf 2080497675)) (node (lf 1466523) (lf 116561923440716) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 891789697939456012) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 1153035866970128452) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 109961766567966) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 10403086356) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 7231871355800711905300) (lf 7047258149) (lf 7047258149)) (lf 3277145)) (node (node (lf 828755251310133384) (lf 7896017206044386557996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 936859236700815496) (lf 1130511270958104632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980222125) (lf 127550328864790) (lf 16980222125) (lf 16980222125)) (lf 810737553727979550))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1153029265873731592) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304358953199) (lf 17181474884) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1225023080250851340) (lf 1008918473160097808) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1024061) (lf 138552827412566) (lf 1024061) (lf 1024061)) (node (lf 794719) (lf 9529638926) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 1153049061244076102) (lf 3326247) (lf 3326247))) (node (node (lf 125905692598437) (lf 139648580960286) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 138001057775638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 891794095985967124) (lf 7986815079) (lf 7986815079)) (lf 3260777)) (node (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1130531062973005892) (lf 13758980237) (lf 13758980237)) (node (lf 17248936169) (lf 108862657576996) (lf 17248936169) (lf 17248936169)) (lf 900812289283219496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071952929991475342) (lf 7896026214343152943150) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1130538760359821392) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 140748494929956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490266249) (lf 900812289282998288) (lf 13490266249) (lf 13490266249)) (node (lf 1405154423445291048) (lf 8265042170506912530496) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549287205854937160) (lf 7674512144379207122956) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3285391) (lf 17181884534) (lf 3285391) (lf 3285391))) (node (node (lf 30238650327047) (lf 6641602572536254922782) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953575599) (lf 1130531058946473992) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 1153022669206519822) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 100617059360903) (lf 8265006128515753967656) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 891803996086911014) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 891803990382395414) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 1144019866924638272) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 9298077843139431333934) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 6125057697579801018376) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421687) (lf 8560172046994641551398) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 94567463469188) (lf 864786790262095888) (lf 94567463469188) (lf 94567463469188)) (node (lf 1007679) (lf 112163608428616) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 9395961868) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 1107986671322464312) (lf 3457297) (lf 3457297))) (node (node (lf 1302559) (lf 8264952079822667284510) (lf 1302559) (lf 1302559)) (node (lf 12953575609) (lf 137998105247756) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 738671705165316116) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 57728185999397) (lf 8265105207707556298792) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 2056280) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925293) (lf 1107986671322202134) (lf 1925293) (lf 1925293)) (lf 123158389325840))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (node (lf 6936804533563976614036) (lf 9298023803242437673012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 114358336749576) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089211) (lf 114361557975096) (lf 2089211) (lf 2089211))) (node (node (lf 783713206178758790) (lf 1008906378532012048) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 123158993305676) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 8560226075896518934540) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 9003056050843736145988) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 9298077834343338311710) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 1130512368053829652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908965) (lf 108861583835156) (lf 1908965) (lf 1908965)) (lf 3473755)) (node (node (lf 1044936279962468488) (lf 9371756731943835041836) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 630859) (lf 101165472350264) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 1099005860212703254) (lf 8523735087) (lf 8523735087)) (lf 1008895937332641822))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 1153030365385375752) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099197104318) (lf 134153707094086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1543675923) (lf 14227767312) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 9372081019704308629600) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 7231862345302922264590) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 1098992666073038928) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 7379472340983537303592) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 16845045782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1153035863748902932) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 1351112876580225036) (lf 116559775957036) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14832738501) (lf 936857584546742342) (lf 14832738501) (lf 14832738501)) (node (lf 1908945) (lf 130852890460196) (lf 1908945) (lf 1908945)) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 138005219033176) (lf 6510223433) (lf 6510223433)) (node (lf 139104664330421) (lf 114360350015526) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9597722763) (lf 1134999473395925008) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 112163071557696) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 936825693675896844) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 8781532985775163473976) (lf 3416479) (lf 3416479))) (node (node (lf 1220745) (lf 8264916051025648255006) (lf 1220745) (lf 1220745)) (node (lf 12819292319) (lf 738675560435449868) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 9002893891570336563214) (lf 15101305041) (lf 15101305041)) (lf 3473729)) (node (node (lf 8486322024707362447522) (lf 7896107275837910876200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 1044926383417786406) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 13288128534) (lf 15638257865) (lf 15638257865)) (lf 107212987154448))) (node (node (node (lf 2483134469) (lf 13423370312) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337364) (lf 9371909855430677545006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 8560027915313891016712) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 8560181054193896308774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112161729912964) (lf 819754091852234768) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548459) (lf 117661166649416) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 135249326424076) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391))) (node (node (lf 1288081174635470862) (lf 8264961087021922041886) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1153027620231151800) (lf 1130538755796418572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 891794094777614356) (lf 1925315) (lf 1925315)) (lf 3539277)) (node (node (lf 101716168335525) (lf 9371954888128416448552) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 16846274670) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876173) (lf 936857579513495574) (lf 1876173) (lf 1876173)) (lf 138546787147792))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 17180983304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050675216444) (lf 134152767569976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95668115988614) (lf 954868679756480528) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362575917) (lf 9372081008709192351820) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1044912086343942156) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 8560226107782356140102) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 9298113863140357341214) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1130534358286712852) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007269) (lf 17181081620) (lf 2007269) (lf 2007269)) (lf 3408225)) (node (node (lf 7181033515) (lf 7527136367765052981292) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 1130538758749208632) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7231871364596804927524) (lf 16040911023) (lf 16040911023)) (lf 13087522846))) (node (node (node (lf 1122313) (lf 774706000279355408) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 112162400469046) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1153035862943596552) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304359002305) (lf 134154378182736) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3556941843) (lf 15033171984) (lf 3556941843) (lf 3556941843)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 8560036925811680657422) (lf 8523603999) (lf 8523603999)) (node (lf 3506479) (lf 9076843033735778336848) (lf 3506479) (lf 3506479))) (node (node (lf 8412490009117514285188) (lf 7084333443002902364200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 1130494776941264932) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 9003056024455457079316) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 12684992677) (lf 9371909854331165917228) (lf 12684992677) (lf 12684992677)) (node (lf 7449747531) (lf 1044943975603830854) (lf 7449747531) (lf 7449747531)) (node (lf 7986913395) (lf 7305739405685070168100) (lf 7986913395) (lf 7986913395)) (lf 900827139401121836)))) (node (node (node (node (lf 1597575) (lf 918841539252813888) (lf 1597575) (lf 1597575)) (node (lf 16308936883) (lf 9298023799943902789678) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 76974940848136) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513849524) (lf 135251071254566) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7453250302387237781643) (lf 819749693805658128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 12765696389844770111562) (lf 1153011673955860492) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3383707) (lf 891813887195267128) (lf 3383707) (lf 3383707))) (node (node (lf 1302683) (lf 6641611579735509680158) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 828747552983023628) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 936826793724870670) (lf 843877) (lf 843877)) (lf 3195205)) (node (node (lf 1384489) (lf 9371846801737359360040) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 16845832248) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 15972810774) (lf 15638012073) (lf 15638012073)) (lf 95662008287248))) (node (node (node (lf 4630814725) (lf 13691543628) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573477) (lf 138550143057966) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369429) (lf 6789149491433807593480) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144050111280234678) (lf 8560226090190170095654) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 17043571204103) (lf 954862082686615568) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564843) (lf 9371954905720602493000) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7305793435686459179020) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 1153030369411907652) (lf 3326231) (lf 3326231))) (node (node (lf 1581215) (lf 8265006123018195828766) (lf 1581215) (lf 1581215)) (node (lf 680003) (lf 828747553117241358) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 90169885884436) (lf 1597603) (lf 1597603)) (lf 3539279)) (node (node (lf 128104447402121) (lf 95669054717996) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 16846340214) (lf 114912455598217) (lf 114912455598217)) (node (lf 1679533) (lf 140750776483862) (lf 1679533) (lf 1679533)) (lf 878294296917508126))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (node (lf 31339772698647) (lf 116560312827956) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 7305793433487435923464) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 114362363281476) (lf 2089087) (lf 2089087))) (node (node (lf 44531361898505) (lf 918844280247222288) (lf 44531361898505) (lf 44531361898505)) (node (lf 499765) (lf 139652204838996) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 7305577264003856629774) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 1044943972181147718) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 123155906297886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 137999849668630) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 8560117993903508357140) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 11745452171) (lf 9298023798844391161900) (lf 11745452171) (lf 11745452171)) (node (lf 12249052440094493458444) (lf 1130517868833275972) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1144045712696983726) (lf 9002758795676143108132) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878296496611885096))) (node (node (node (lf 79791760605864921497911300) (lf 1008893184392282128) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107986675685277862) (lf 9298113876334496874550) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135254360342726) (lf 9076842994153359736840) (lf 135254360342726) (lf 135254360342726)) (node (lf 17249050817) (lf 16375513176) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981059645083369476) (lf 1144052852273938448) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523358271) (lf 1130504670667014152) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 114358739402766) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 140753058463832) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 7379508369780556333096) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 1130512369127571492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 882795691481792534) (lf 16577847527) (lf 16577847527)) (lf 3441021)) (node (node (lf 61026049777679) (lf 138550008840236) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 140750777180230) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 8781532974780047196196) (lf 16577880275) (lf 16577880275)) (lf 1144008874291871788))))) (node (node (node (node (node (lf 155655) (lf 1135014320159031342) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 1130531063778312272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329169461) (lf 1153030367264423972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490004103) (lf 810740295393411088) (lf 13490004103) (lf 13490004103)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 8559928838321111941132) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 134156391448686) (lf 3195139) (lf 3195139))) (node (node (lf 14295670933) (lf 7379454321087469649950) (lf 14295670933) (lf 14295670933)) (node (lf 8523341871) (lf 85221278679048) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 17181032462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)) (node (node (lf 96218610196615) (lf 8264961092519480180776) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 828753601303609382) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1107975676205760534) (lf 15503777959) (lf 15503777959)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 13087801408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 7896125293534955274286) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 6124958618387998687240) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260727) (lf 828753596807315494) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5167521805) (lf 1135001672419213328) (lf 5167521805) (lf 5167521805)) (node (lf 499755) (lf 138551351017536) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 107761535320076) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 936849883469054008) (lf 3326217) (lf 3326217))) (node (node (lf 156136825651220) (lf 9297942726354516951070) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223028284) (lf 936833944040112140) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 9003056021156922195982) (lf 1876163) (lf 1876163)) (lf 3211591)) (node (node (lf 57728185999399) (lf 7896161319033439420456) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 13959913552) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 891813885987192854) (lf 16040943819) (lf 16040943819)) (lf 112155286855696))) (node (node (node (lf 10000375941) (lf 963886879429279828) (lf 10000375941) (lf 10000375941)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 101164197019656) (lf 64327135043605) (lf 64327135043605)) (node (lf 1024123) (lf 1153049059096592422) (lf 1024123) (lf 1024123))) (node (node (lf 3154370575) (lf 900819985864507408) (lf 3154370575) (lf 3154370575)) (node (lf 2056371) (lf 9298113888429124780108) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 8560181039900245147660) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1044942872669519940) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 7896125284738862252062) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 16845537300) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 7305658332095684329492) (lf 7852564549) (lf 7852564549)) (lf 3342681)) (node (node (lf 1044936279962468516) (lf 8264952087519248678956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044945627757707400) (lf 891813891691561016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135035764260307116) (lf 134148203937814) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 878301993499017246))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 139650057355316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 7674737322161552801800) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106334) (lf 114362497499206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1225023080250851336) (lf 13690830864) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953559221) (lf 139652339056726) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 936826793187524622) (lf 8523620447) (lf 8523620447)) (node (lf 3457321) (lf 9076897071433748742214) (lf 3457321) (lf 3457321))) (node (node (lf 99517145063557) (lf 9372080983420424912926) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 138001863180310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 8560181044298291658772) (lf 7047274567) (lf 7047274567)) (lf 3309929)) (node (node (lf 11068316684945203691532) (lf 112161729380396) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027432133) (lf 1130537660042870852) (lf 14027432133) (lf 14027432133)) (node (lf 16040927441) (lf 114360215797796) (lf 16040927441) (lf 16040927441)) (lf 900827139132686376)))) (node (node (node (node (lf 1106053) (lf 963870386754863158) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 8264961095818015064110) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448841) (lf 140754334384208) (lf 5436448841) (lf 5436448841)) (node (lf 134706483601589) (lf 9003056033251550101540) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 900812293645844612) (lf 918826688060915728) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1405158271937331240) (lf 109964048269376) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1549291054346977352) (lf 9395421196) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 7527046288075924013086) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575583) (lf 1130537656016338952) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 7305793436785970806798) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 127005875364007) (lf 9371810772940340330536) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 1130512369261789222) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 91265370996758) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 954873085252239432) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 8265096203806836424750) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 9002893904764476096550) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 112159649513604) (lf 918829986595848208) (lf 112159649513604) (lf 112159649513604)) (node (lf 11585104751533025017898) (lf 9298077857433082495048) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 127552744914956) (lf 1826971) (lf 1826971)) (node (lf 3490065) (lf 140749837107256) (lf 3490065) (lf 3490065))) (node (node (lf 1288063580368977934) (lf 98966650126366) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559295) (lf 1044920335097200652) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 747678904554274836) (lf 1892547) (lf 1892547)) (lf 3375437)) (node (node (lf 57727112224777) (lf 117659019165736) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 15570526312) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980467917) (lf 936856480001851414) (lf 16980467917) (lf 16980467917)) (lf 1335312))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 7896107282434980642868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 9127526408) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056435) (lf 12348751928) (lf 2056435) (lf 2056435))) (node (node (lf 86871016292486) (lf 12214255632) (lf 86871016292486) (lf 86871016292486)) (node (lf 9224227824150015983770) (lf 9371954907919625748556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 9002947933666353479692) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 1153049061109858372) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 9371864810638310735902) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1130517865612050452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 114359142055956) (lf 16443580645) (lf 16443580645)) (lf 3539291)) (node (node (lf 1044936279962452104) (lf 7527091331768779194412) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 138001058037816) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 1108019656671526934) (lf 17114718443) (lf 17114718443)) (lf 1008913529518686238))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 105015777091751) (lf 9298023804341949300790) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 936823495189987336) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 135253218738246) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013707411) (lf 1135023662652096528) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 139654889193596) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 8560027918612425900046) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 1107999865461997648) (lf 3359023) (lf 3359023))) (node (node (lf 125906229436549) (lf 8264916056523206393896) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 138004279394326) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1044916484390453268) (lf 7986798663) (lf 7986798663)) (lf 3195253)) (node (node (lf 1351112876580175884) (lf 9371900847131911159852) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 121509793800333) (lf 1130517868967493702) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105553) (lf 135250937036836) (lf 2105553) (lf 2105553)) (lf 1134999476013858856)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 7896071250339426730030) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 17181139032) (lf 5436416017) (lf 5436416017)) (node (lf 134705544077493) (lf 11140792358) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13624254603) (lf 1144006672784883728) (lf 13624254603) (lf 13624254603)) (node (lf 106115288719529) (lf 9298077853035035983936) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 76971719704588) (lf 1007709) (lf 1007709)) (node (lf 3482023) (lf 9076680890955053170744) (lf 3482023) (lf 3482023))) (node (node (lf 1515669) (lf 94568603549726) (lf 1515669) (lf 1515669)) (node (lf 17114325175) (lf 1130494775330652172) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 7674737325460087685134) (lf 17248821469) (lf 17248821469)) (lf 3506497)) (node (node (lf 8486285992611741450374) (lf 8265042157312772997160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 13959299094) (lf 15638257833) (lf 15638257833)) (lf 107213658325008))) (node (node (node (lf 4630618117) (lf 1135017070347386952) (lf 4630618117) (lf 4630618117)) (node (lf 101716973740197) (lf 123156980039726) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9002749773083725561864) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 9002902911963730853926) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171471) (lf 864790088797028368) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 9298122893429356281928) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 17181016076) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 891820484265033796) (lf 3211543) (lf 3211543))) (node (node (lf 12819095695) (lf 100066161770526) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 140747891376140) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 81369766215700) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 16375832692) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876141) (lf 108857557303318) (lf 1876141) (lf 1876141)) (lf 138551552344080))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424645268) (lf 8265060178308352278580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 828737104132898824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711436586065559612) (lf 135252279214136) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 783713206178758790) (lf 12885426192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532541) (lf 123159530176596) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 1107962482066653196) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 9002947965552190685254) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1130537656821645332) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876165) (lf 7231952420594004721684) (lf 1876165) (lf 1876165)) (lf 3473761)) (node (node (lf 11745468587) (lf 7822284272944942678060) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 891820488761327684) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 7305658340891777351716) (lf 17114718383) (lf 17114718383)) (lf 1135014319085289502))) (node (node (node (lf 22541129293831) (lf 810734797835190288) (lf 22541129293831) (lf 22541129293831)) (node (lf 855785096552530086) (lf 9371864823832450269238) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1108007568553951430) (lf 1044909887320686600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067233) (lf 17181573200) (lf 17249067233) (lf 17249067233))) (node (node (lf 5704425491) (lf 1144037459110920208) (lf 5704425491) (lf 5704425491)) (node (lf 4362592311) (lf 10402988040) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 101164599672846) (lf 15101321431) (lf 15101321431)) (node (lf 3522863) (lf 1153055658985029712) (lf 3522863) (lf 3522863))) (node (node (lf 8412526037914533249156) (lf 7379481348182792060968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 11007123492) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1153049057888632852) (lf 16577798375) (lf 16577798375)) (lf 3375485)) (node (node (lf 11611185293) (lf 123156845821996) (lf 11611185293) (lf 11611185293)) (node (lf 7449747527) (lf 1130531063107223622) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 828752497295687716) (lf 16577896691) (lf 16577896691)) (lf 954857684640227372)))) (node (node (node (node (lf 1204363) (lf 954868679756505152) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 7896107279136445759534) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 7305541231908302716936) (lf 53331750363153) (lf 53331750363153)) (node (lf 1103514964915290292) (lf 17181229094) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1155085) (lf 864785690750451728) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 9371909865326282195008) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 91268860657676) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 8560181064089500958776) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 6715398556030482104350) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1130504670935449612) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 9076734911060837531662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)) (node (node (lf 31338833174565) (lf 7822338313941447966760) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 13154607172) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 16375513110) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 107214061027344))) (node (node (node (lf 9463472261) (lf 13690830915) (lf 9463472261) (lf 9463472261)) (node (lf 103916265447589) (lf 139649654702126) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 747672310840082440) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 1153035864956862502) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 25840603766799) (lf 12080021520) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564827) (lf 138551887888456) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 882782498684698636) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 936856480538820676) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 105563719991326) (lf 1843359) (lf 1843359)) (node (lf 1614019) (lf 140747891392526) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 7231862348601457147924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 101716168319113) (lf 9297942734051098345516) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 2097307) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980418765) (lf 114355115524118) (lf 16980418765) (lf 16980418765)) (lf 774708756708950046))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (node (lf 65424767508519) (lf 123157382692916) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902398014) (lf 13154058308) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 44531361882121) (lf 963880277192015888) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107765) (lf 9372081013107238862932) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471756) (lf 666610816082149390) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211559) (lf 1098987168514900038) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414891845003001860) (lf 9298167906335885885470) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 1269782) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1153022669609173012) (lf 15369543845) (lf 15369543845)) (lf 3195235)) (node (node (lf 15772016811) (lf 109962706092076) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 107762542116932) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958121) (lf 1153012775078117412) (lf 1958121) (lf 1958121)) (lf 878297596123529256))) (node (node (node (lf 9740205152082650513412) (lf 10603446288) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974287311014) (lf 117659958689846) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135254830145734) (lf 1153049057083326472) (lf 135254830145734) (lf 135254830145734)) (node (lf 141304224555201) (lf 16509747288) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12147925139) (lf 6420223629252828135454) (lf 12147925139) (lf 12147925139)) (node (lf 4228309039) (lf 1130511267736879112) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9530179598) (lf 14967038111) (lf 14967038111)) (node (lf 3178809) (lf 1108019656671527000) (lf 3178809) (lf 3178809))) (node (node (lf 88859811084653856798556166) (lf 7822230227550390878248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1130534359360454692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 891802890870751254) (lf 16040911047) (lf 16040911047)) (lf 3473789)) (node (node (lf 11142112669538808283150) (lf 139649520484396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449698319) (lf 140754334302278) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 1153029267752779812) (lf 16577880243) (lf 16577880243)) (lf 1144021519279570988))))) (node (node (node (node (node (lf 286727) (lf 900827139937992756) (lf 286727) (lf 286727)) (node (lf 855780147877691534) (lf 7084369475098456277038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879407022094) (lf 1130534362313244752) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13724904574675183108148) (lf 1044925280483475492) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11342520453) (lf 819747494782369808) (lf 11342520453) (lf 11342520453)) (node (lf 35737953558569) (lf 139650191573046) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 1152999579327774732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 135256305746036) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 8264898036627138740254) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341855) (lf 137997836812296) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 7231952417295469838350) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506491)) (node (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 1130504672680280102) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 11140382742) (lf 1908841) (lf 1908841)) (lf 3408255))) (node (node (node (lf 1089541) (lf 1135012667535679552) (lf 1089541) (lf 1089541)) (node (lf 31339638579237) (lf 8265060175009817395246) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 78074452492296) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975031351) (lf 8560118003799113007142) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42334217707533) (lf 1144008871808172048) (lf 42334217707533) (lf 42334217707533)) (node (lf 1007677) (lf 139650862661696) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 108861046964236) (lf 1827027) (lf 1827027)) (node (lf 3375377) (lf 8560226100085774745656) (lf 3375377) (lf 3375377))) (node (node (lf 156136825651212) (lf 9371729702649489375262) (lf 156136825651212) (lf 156136825651212)) (node (lf 175926223028280) (lf 1130517865075179532) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 1153052356020912142) (lf 1876131) (lf 1876131)) (lf 3260743)) (node (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 16846028880) (lf 48933703852041) (lf 48933703852041)) (node (lf 2072811) (lf 101160975794198) (lf 2072811) (lf 2072811)) (lf 112163272884240))) (node (node (node (lf 11074117765) (lf 963886881576763476) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460757) (lf 8265006135112823734324) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 107761266884616) (lf 134704470319301) (lf 134704470319301)) (node (lf 1040507) (lf 107764488110136) (lf 1040507) (lf 1040507))) (node (node (lf 96217938911371) (lf 918834384642424848) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400987) (lf 117661435084876) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 9076689873965052117004) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 1098986069003272260) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 8265060166213724373022) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 828747553519894548) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 747678907909849108) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 1044928033423917192) (lf 98967589650476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249747592) (lf 1130512370469748792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 135247849783318) (lf 1957999) (lf 1957999)) (lf 900827138461597726))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 7527136373262611120182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 891787498916200456) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099734106302) (lf 13288276038) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1225023080250834952) (lf 1135019264605519888) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953559213) (lf 138553498501216) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 6125057700878335901710) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 1153055658313941062) (lf 3375405) (lf 3375405))) (node (node (lf 125906229469349) (lf 6715389554328785485864) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 138001997414422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1153030366190682132) (lf 7047274535) (lf 7047274535)) (lf 3342697)) (node (node (lf 1351112876580225060) (lf 9371864818334892130348) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 114912724033677) (lf 140750642962500) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936145) (lf 11006574628) (lf 17248936145) (lf 17248936145)) (lf 918841537642201128)))) (node (node (node (node (lf 1138821) (lf 963877534855512118) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 100067235512366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 127553751547992) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461525) (lf 1153049058962374692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1138699) (lf 1008898681950502928) (lf 1138699) (lf 1138699)) (node (lf 106115288719541) (lf 7896125303430559924288) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346960968) (lf 882782497342144524) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326211) (lf 7674728341350577111096) (lf 3326211) (lf 3326211))) (node (node (lf 10256632915856606773254) (lf 7822194193255813709854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114341567) (lf 1130538755527983112) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 882783598196326414) (lf 15101321425) (lf 15101321425)) (lf 3408193)) (node (node (lf 127005338427527) (lf 7527172394363048755240) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 91269867700262) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059530792) (lf 12348489750) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 963880284506996808) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 6789140484234552836104) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 1153029267886997542) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 112161729912970) (lf 11677319184) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564861) (lf 7896161336625625464904) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 130851279847436) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 9003056044246666379320) (lf 3195157) (lf 3195157))) (node (node (lf 1288081172555022350) (lf 9371756724247253647390) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559225) (lf 1130531059214909452) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 9932292116) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 57728185999369) (lf 123156577386536) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 16846225512) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772262573) (lf 1107993268392067094) (lf 15772262573) (lf 15772262573)) (lf 548880))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 109963242962996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 127552476479496) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056427) (lf 127555697705016) (lf 2056427) (lf 2056427))) (node (node (lf 95667109314694) (lf 1144014369366392848) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548349) (lf 138552156323916) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 9076734909961325903884) (lf 1024093) (lf 1024093)) (node (lf 3522847) (lf 1153055658179723332) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 8265096195010743402526) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 137998642118676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 9932832788) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 1400875) (lf 8264961094718503436332) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1044936279022436408) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 91270471270436) (lf 16040943791) (lf 16040943791)) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 1144052856904466556) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 8560226073697495678984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249067261) (lf 13959364688) (lf 17249067261) (lf 17249067261))) (node (node (lf 945853788618653843) (lf 1144030862041055248) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16980091053) (lf 1130484879457419272) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 91268994875406) (lf 1040479) (lf 1040479)) (node (lf 3408175) (lf 140751447720016) (lf 3408175) (lf 3408175))) (node (node (lf 6641602578041397330052) (lf 94569274638376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5839069255) (lf 138005084798998) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 1098959680724205588) (lf 7986798631) (lf 7986798631)) (lf 3449251)) (node (node (lf 95119232770189) (lf 8265105209906579554348) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 108862053744710) (lf 13758931085) (lf 13758931085)) (node (lf 17248886993) (lf 17181212708) (lf 17248886993) (lf 17248886993)) (lf 783720904101576748)))) (node (node (node (node (lf 1204359) (lf 900827140743299136) (lf 1204359) (lf 1204359)) (node (lf 12282405043) (lf 8265006131814288850990) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 17181925464) (lf 6510223377) (lf 6510223377)) (node (lf 1135041812513980628) (lf 127554489745446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11476787339) (lf 783720896249823248) (lf 11476787339) (lf 11476787339)) (node (lf 12953526455) (lf 9371864829330008408128) (lf 12953526455) (lf 12953526455)) (node (lf 1007711) (lf 90169349013516) (lf 1007711) (lf 1007711)) (node (lf 3514795) (lf 1153029269094957112) (lf 3514795) (lf 3514795))) (node (node (lf 1515657) (lf 9297933719155262193694) (lf 1515657) (lf 1515657)) (node (lf 12819226783) (lf 10403020812) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 891790797451083790) (lf 17248821457) (lf 17248821457)) (lf 3522881)) (node (node (lf 8486322021408760414342) (lf 109962437656616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 1130538757541249062) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 720918) (lf 15638241481) (lf 15638241481)) (lf 94562496643088))) (node (node (node (lf 2483200005) (lf 1144024269602144328) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025331) (lf 9298167915131978907694) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 1153011673687425032) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280365782) (lf 1153030367398641702) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 17043571204107) (lf 900818886352863248) (lf 17043571204107) (lf 17043571204107)) (node (lf 2056381) (lf 9371909869724328706120) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 7231952416195958210572) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 8560181070686570725444) (lf 3277079) (lf 3277079))) (node (node (lf 14966579343) (lf 9297978755151535980574) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 10403037198) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1044916484389912596) (lf 1990851) (lf 1990851)) (lf 3408207)) (node (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 16846323828) (lf 128106595147913) (lf 128106595147913)) (node (lf 2072781) (lf 1044943972181000214) (lf 2072781) (lf 2072781)) (lf 139646432993296))) (node (node (node (lf 1543577607) (lf 1144031966183538774) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 8560117987306438590472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249050869) (lf 17181376568) (lf 17249050869) (lf 17249050869))) (node (node (lf 9346855575561) (lf 1135012667535654928) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389140541) (lf 9371954912317672259668) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 140746884317196) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 9076734941847163109446) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 9298122870339612098590) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 1130538756333289492) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876133) (lf 7305739396888977145876) (lf 1876133) (lf 1876133)) (lf 3490145)) (node (node (lf 11611234443) (lf 8265006130714777223212) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458500) (lf 1130512371275055172) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203773485231) (lf 747687704002871332) (lf 140203773485231) (lf 140203773485231)) (lf 1144021518340046878))) (node (node (node (lf 40133315338247) (lf 819741997224149008) (lf 40133315338247) (lf 40133315338247)) (node (lf 9076653869361651925158) (lf 8265096208204882935862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060220809414) (lf 140746615881736) (lf 122060220809414) (lf 122060220809414)) (node (lf 17249067201) (lf 15570108504) (lf 17249067201) (lf 17249067201))) (node (node (lf 3556941829) (lf 16912449552) (lf 3556941829) (lf 3556941829)) (node (lf 4362592303) (lf 16845438984) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 107761669537806) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 1153056758496673872) (lf 3424565) (lf 3424565))) (node (node (lf 8412526040113556504708) (lf 8264925063722461151272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 16845668388) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 1153055654958497812) (lf 15638257863) (lf 15638257863)) (lf 3391869)) (node (node (lf 846771849111306380) (lf 9298167914032467279916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436399631) (lf 1130537660177088582) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 8560118002699601379364) (lf 16443662547) (lf 16443662547)) (lf 11544059948)))) (node (node (node (node (lf 1335435) (lf 963875879145463872) (lf 1335435) (lf 1335435)) (node (lf 16308953267) (lf 8265042160611307880494) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 7674476113383164837896) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298262528114529304756) (lf 7231952430489609371686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1140957195) (lf 900814488306286608) (lf 1140957195) (lf 1140957195)) (node (lf 12953526441) (lf 123158187999296) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 7231871351402665394188) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 9002902921859335503928) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 7895990176750040891422) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 882790748511567884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1153035863346249742) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 22542605918217) (lf 8265060171711282511912) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 16845930564) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958123) (lf 16509747222) (lf 1958123) (lf 1958123)) (lf 105557613084688))) (node (node (node (lf 10000343173) (lf 13691805772) (lf 10000343173) (lf 10000343173)) (node (lf 134702859493557) (lf 7379517383576880857140) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 8560036922513145774088) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050110474928310) (lf 1044926379995103270) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2080514063) (lf 1135006070465789968) (lf 2080514063) (lf 2080514063)) (node (lf 2056383) (lf 139651399532616) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1153029266142167052) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 1843393) (lf 9298023791147809767454) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 140754333843470) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 738671708655091732) (lf 7852597349) (lf 7852597349)) (lf 3178841)) (node (node (lf 128105521160357) (lf 9371729710346070769708) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 2097403) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980418733) (lf 1107999865461932054) (lf 16980418733) (lf 16980418733)) (lf 878296495940796446))) (node (node (node (lf 2617434119) (lf 1144037461594194016) (lf 2617434119) (lf 2617434119)) (node (lf 65424767508503) (lf 9298167918430513791028) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254355) (lf 882780299661443080) (lf 65426915254355) (lf 65426915254355)) (node (lf 14093884496544365527102) (lf 127556503011396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1224988445433233416) (lf 13422362640) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499757) (lf 123159664394326) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 8559955861018387841038) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 140750776631366) (lf 3260711) (lf 3260711))) (node (node (lf 99517413531813) (lf 9371954882630858309662) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 2056214) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7674728321559367811092) (lf 1892455) (lf 1892455)) (lf 3178857)) (node (node (lf 15771984011) (lf 9298059827641410191404) (lf 15771984011) (lf 15771984011)) (node (lf 13758980293) (lf 138001863344196) (lf 13758980293) (lf 13758980293)) (node (lf 2105583) (lf 101166076067876) (lf 2105583) (lf 2105583)) (lf 810740302842593320))) (node (node (node (lf 9740205152083120300038) (lf 1134993975837704208) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951430) (lf 78074720927756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248821441) (lf 2097240) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295408787) (lf 6641584558137745408030) (lf 14295408787) (lf 14295408787)) (node (lf 4228309023) (lf 1130512367248523272) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 127552879132686) (lf 17114587295) (lf 17114587295)) (node (lf 3211577) (lf 140753863868504) (lf 3211577) (lf 3211577))) (node (node (lf 88859811120682653817520134) (lf 8264952085320225423400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1130538757407031332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 90165859352598) (lf 16040911015) (lf 16040911015)) (lf 3506557)) (node (node (lf 11142328850567594852366) (lf 9372080991117006307372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449665551) (lf 114359611883600) (lf 7449665551) (lf 7449665551)) (node (lf 16309182643) (lf 891802892078989348) (lf 16309182643) (lf 16309182643)) (lf 810743601377476654))))))
set_option maxRecDepth 524288 in
private def p27526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d942c4500d84b608bc36d900ca0471d3c37050218a62176a7e4c3350a8a10fc1a7447d867e0ec47e4447b88f6129c23e4f8580de3e1280fc42d08f140762fa85590a79406e220834ea02f405c0884f2b867a3caa80cc2632019405e35b8726a02b15b42368370a0273fec02d86a38eca01f413ec74f0d4509ee13d82b904f940462a6859c9f7b05147de500f8c2e086c30d500d828e402a7e6c14704ba06940bf8fcd0b1d402e2b3805f02fd40262fa863c86f30cfc1bc4769828e03ac12d817f02221b7e36f86b78ed21ada803c06d06f909560b2810704a309541588250a00b3c540984f6b80de3daa801c4fd08f140068008a4b05c22702800c2d705a20b4c4e44fff8946127418a866891fb0be42738f988c4302fc06088fc8c371884291861a9ffb191426580a71f5e07ac3be86eb8ed61baa7fdc5650b193fe62ae81769fef112425c4ff5812602aa7f9c5f50c313fc62fa85590c313fbe18882749fdb14e40124feb8c961924340463f8bea187231dc63b0a5618fa0ccc14f0b0606623c4c30b1f011dbe19e84d109a60daa384c78f055a1c64384426784ce1e2437dc76f0df53fa62bd86630c713f9e23b86369fcb024c0564fe3823e02b27f0c42f0c011db639287730ed93f7e04980cc9fbb05440eb80249fb709740bf4fd9803214f27ebc33700c60dc27eac21705993f4e0a7857f0a793f46069869c8da71b4c7e7c7730d3d3f36069875e8e471c8c3b8869c9f37005c7cd4fcb83aa081a7e4c04306d13f1e29e864d0bf612e23bbc2f706411a4e3bb86930ea614127e2c2d506450d3619a834c9f871dc43914fc184ba260a0adc14502b517de32685f69f7f0cd42a0839b069917de2fb84b89f7b08ac2a1803702b91bf62a0839f0b191b6e14586db0ee21bf27ddc6130cb13ee61e584bf07b13ede27e8138816713fc18d866a815f02bc00780b29f333e642824fb589ae0d4c1f84fb38c9613ec31986689f630c0c06281328e870bdc3a1460f8c1e182429e4faf85c219527d6c5071f330c947c5c7570eb21c526cdc30f0cd5366628284430249364632486590bea154c29e4687829a01042ad8243037a05d2342c04d06c917e600e801709fa0332225c00b0d0e1a121c0c5070cbe0d2e3c1875081db153c1b140778a86056a003c057000e016c6c94075862a199a003c0dd00ae365402c800700ae361a003c00700ae17846cd400984f211e410b842d0211001e2c2833f00ae016402d805500a6338c7c583b307020eb46cc845d1b2e364407680cf001e007402b807700ea36647cc8d2f0ac200240038439087e35e46ce8249021103b602b805519c601d403b8201040615845af8b5d029e0024003834b087e35e46978d9d009609242a9817502ee060c0f982cd01da17e2223c447089612e27d5c50102813e6e00e80cc801300240008f9a9f53087c166474385ae0c9237fc7670dfd1a2e3458743091519b6325866c9f4f0c740a04fa5867a053402780249f4710b425c4fa18aaa0fac1b14f5d8aaa0fac1b54005800a00047ae46af8ee61aba7cfc2e502813e763b387609ebf157402783669ebb03ec7af848a8ecf1dcc36943b387661b662bb8f8c800f15842a0800700023d742c680a70ece056c348c6910db1026e08f809a9f33110400480010a8215847cc4f9b8a823e662c68f5b069d0d2e22080a506953e5e3b18f958ed21d0a2fcc5f904453e4e04c80cc86f70cfc1bd4f8d867e0df27c5cd93067e3e327c2c33f1f151b1e7c286c69f23171c1064f8f88061e2e34a86ca8d371a6c36347398f161ce27c6cd931b0e3e2e2c2837c9f13053c0cc4f878cee0cca7c2c7850ea13e0e07f810300493e060ea820c9eff135c22a473589c6130c201869b0e693df619f83809ef73d942834f79867e16141c04f77829e16140cc4f75853e0b9c1994f5d8ac23d727b9c7850e691c7638e86b18ed21ac27b8c5f50c2d3dbe26983f09ebf3d7c3574f6d8ee61c6a7b5c585032d1cf63c2873c9ed3171c2034f679e861d4a34ac6950e711ba63bc86e88d371a6c3a885069ecb3c843a9471f8e3e1d3c36b434b801200041a58f6389163d8638d8f5f8ee61d0235fc6930d7e0492333c64b0ccd3d7600480010a820d342c68f5b8e361dcc3b0477b8236047c06646f78dee1dbc3bd4f5983aa08227abc51f0c713d56361877e9ea715ec31c4f51820e0d7c22d4f4f84fe0b041084f4d82a2054c1664f4b85660822796c6451e593d26032808d001e03327a3c6950d56038a7a2c70f1e871de435f46ad9e5e0c8234bc71501c61a5c3564f4182be0bac0fb4f3f86820d0c25c4f3d85c2133c7854f3b846a3cca79cc0f10c06115a79bc2171e653cd605f84f11e3d3cce0ea82eb05993cc626781249e5f3c843874f2d899e194a795c55906d1034e3b886da81a3034400a80d29e531c341904f278f1e1c5e19086998d321c5a37ac6990de91e2e3b5878a8de31dac37846ed8f0a1bb2792c42d08ad3c8e0b281c89e431de43bb4f1f85f20c9478ec1331e371c3478cc7850d8d3c5e0998f158f1a1b363ac86cc8f071e143c14f13864a3c463c187850e193c3e17b8f0d85aa0c940518715024e1b0e34b86c29e17028c0938f0981c63c1e35f87790d513c1678289e5014a228a782c0a301522392194c4e30a0d0c9e19482a3064d142e26182d50249142628584910a11) (q (ReplayFast.packedGroup 6 0x44061d4858aa1e7157487950c98aba013c86450ff8096156c1248174a1fb01241b250fb8aba013c1b550f9805a01f287bc5310a42187282dc02900aa416a87ac00700fd43ce02783688d631ac40ae50f183f642e2877c3ad07cd4206026908087cf01241f350ed87b61cc43a350cb836e432a86fc54f21bd43ae22e8f7ca1d309040ba50e7845a439a7e8c56b0052035c7e850e78a8e0572872c105049d438e10b82788dff1bfc14546b18d6203ea870c56b00b2036c7e8c1fb00f63f440be50df875e0d9a86ec5850329436e01c822b02b943662ad81749f3b00ec1c4815d1f3a3fea86bc217062209e286ac49d08f1434e0828f24a1a315440b9469180761524867822b0e421a440ae50cf88820d3a866c465071a0dc2865c5790aa243260cb819502ea3cdc0b950c78aba05d2862c55d02e542762a0909c86fb01a41be50c3a0a61194345c68b0e4d43060758091006241a619b906920a542fe3b0858aa17b01040b746d580d21b62358c6b10da942ee2a1858ca173159c0d3817ca16f01640d39054a16b23c447990b3890223aa7ddc2050afe3e22704c2051f7536166c284651c1142c61898278a15f10dc2fe80eea0a7018482950ad8ea21412855c5050e0a1d4a854c4651af1429e10b824aa14b160c0ca50a3843e3f82850c1dd0a79427e14488bc9c07380c6be509d8e32426e7ad8588891711042455099862a0b3284bcf950e4d42562be8f7c8e83017c3a050938e0e1af238dc71b0e3142462688454a02714fc2c64035806a404a847c333056209d2846c545069d37b66f384671bd9422e02190898a9e0d9a843c5750b3938262368e089b0b35fc2318d84a10b06ec033808c9f9b3f346ef508388aa12bc1f84e0388ca119c70145918d9e126a2c7c5910a36163a840c4511e5541fe034837aa0fb104c447507b8c7a18dc189907389fe04e282bc3cf01352de65bc8b7b09713d3e1888f4ea08f036464b501da02a150401c87611eda0d3a80ac5410b15404e1ea8fbe9ffb15541b34fe7894e115a7e6cde9034a373a7ddc57f03293ee6358800a86ff16141bf4d99898636627d7c5831fcd3d462b38fcc9e170e5c809478585be3c2a3bcc063208d1dc61708ffc87cf0cf41f3476b8726415a3acc33d20391d5e19b901480ef051403b474f8c8a3eba3a6c6491f751d2e2078fb88e93135c7a84159828a05620aec14502b90d2619a834886a30cd41a84181828e06021b8c33706e105f60a3817c8cc3191c330465d8c8e1972329c6450ca5195632286548cbf191c32f4719873e41ca367c7190d9d1b1638c86c48e171d643ab468f8e161a3a380c70b0e011a9638586a48d1b1d3c34646b98e9e1ae2398c76b0e611b963b586e48d571dac35547058ef21c12344c7790d111cbe3bc872e8e0f1e1438346f98f0a1be2341c7710d05126e3a6849a8e8f1d2c24d47078e8e126a382c74909350ab638382ac8d131c14156400b8d12002a341c68300151a36346800a8d1f1a3c005502980c640a281ac3952069401e19f90069ff305347fc4fe18c9a3f827dbc11b1f6d3ec62788fb09f7b06ac7de4685867a1a126cdc64b1b353e8619e8fa09ebb0cf47ae40ed867a03b2077c11d01dd1806326860083c305440f046658c961992334c64b0cd119ae325866a832b053c0ca4193829e064a1e8c34107a105de0a6817682eb05340ba4171829a05c20b9c14d02e506460a7819086cb0cf41b2436b867a0daa32cc6490cb10dfe19f837e8447054c111416f829a05ba09cc11b02713cb61718f2c86cf0cf41b34363867a0d8a7d9c3151f6502ce32580b29eef01bc7bb4f5f867a3d7a1f3c3e706cd41e616082bb04ed41de2168474a0170ec47c646df80be051c81186df2015406e1cf901aa0eb01a47c650738072406a838c06920df15f47c643ed8aaa0fb279bc3111e6d41b603381b920651b8e38586e28e8306943a0426984d20b3282ec57b20b941ae2cf853ca01b0694806506988961c9235dc6bb022140ce0a79032a0631564818865708723fc411280faa0370cd42a0901aa0cf00bc03e506582560502831cf45063d414e19b9052a0c300740844ff7889a3fda1a7c335069d05fe0a3817e8e83051c2b38740a0bf0bb4166505d8cc618da82dc0d700f541662a99030a0af14fc7fd5055805601f2829c46506e13dae0a7826f1ed541460368f7ca067160c8194f7980de3de281ec47320791da602f8768a09f135c22b438189ca0e02826c44d02311c0e3c287030559412e0758441007203ea824c5f50c6d411e2328337034615c4823825b20510df619f8577076e0df222dc14f1ed5116622c849f08b5020603180808d771aec385874486d30cf41b450478e520dc2822c2c1040d410e2918636a08315e40dd8773877a15ba359c7710d651d0612d817e87db0cf402483ec810315b4394814701011c6e38d84410ee61d04247503f8bfa0b32811c0eb02211ca6811872887db0fbc1b343e187da0f8425c503d88e212e281dc045015940e63b9871b1f9140de09b80cca06b016c2b6475d84e209cc166451d8ee61d7428e4197829e065a7edc577075e15be2a7859c810315bc7ed407f80fe0004040503384de065a818c5f50cae185a817cf430d9140b60ee82cc9f9f3f3c38d502b805e3f22814c1470ae205fa2b6c3370ada118c1b85027809a0462812c7290e9e) (ReplayFast.packedGroup 6 0x5027d2c5df0bc212b4252811b0a3205027b0cb81034e2eb2794c6c50f0219525f9cf191e512f8614d833281f73ee407d472388ca1c8a589c5710ed11de601982c7095a0af42598b170ef22cdc06b8af500ce01a45ae820717422ea423b8465022e24c2505c0c1123d24c65c08b5d057a0b0c08d8b9904ea096c49880bd14151de6029806500da01ac57a8ba117022d7401481470ae22ea41ca87791732027c08a906901d62d0a44bc47920fd1e4644b879107120e7c5f7489797aa2f841c98bdc8f231e445f9482f8aaa010c1dd91d88f230e1c60746fd823a047c19e804300491abe14e81c28c7f00b40148b128b1702a444b448b8a621712050c02921e900fe2cf8fd280672c5c5de8bad175202845cc803315ea00a40d783ab21ea1a7c13e8f6d0ece1d9401f833d067e2e745d085650df900fe01f8b9d0a823f2488286fd23c22ed45c0855f0ac22ee42a985f5029e41ac5d8403f823a047c7d291db16ea00942a1814f0b1a159c5c04033977a2eb45d480a117322c5c16382b5091600fc0a6814f03ee2dd45c081c50066150c0d585670fc216343ec87610ebe02a47b691d5069a2e841d88b9c807f2ef45d68ba901422e64245803f023a047c012833d067e2e745d0854102262d0c5ae8465222100fe0218041007e2e745ba8b4303561a42245c39f206247920a1c33d067e0f12050c58b177a2eb45d4848b23ca2d7408e811f022e045457a8b4300ae03ac0508025067a0cfc5d083c508ca20ba050cb1715ea00a45d682c7056a05340a1814f03ee2dd45c081c7034242dc3ec87910141162e58b8bbd175a2ea424591e516ba0b1c08e82b5095a047c8db8025029a050c0a781f716ea2e0401981a100be045c08a8af5038e2d0c87a87d90f2203ac050c69f0142112a245cba9177a2eb458b84ad0966162c5c0863f17722d7423c848b07060e4c1bf8ba08917119c357848b022e2bd2245d1dd023a047c0d68b751f4a012c5ce8b43219e3d8424546afa3ba477c8f0463fa3ba009c836858315ea0eac31f8b9d0d5e2d728f2c383073e0e945ce8ba523c715548ec458b8b160eac1cf8af52063010c5ce458ba062159c8ee8b170b16477e01387610eca3db413e91df21ea2bd2818c1a1034e2dd40208af48c7f40cc0cd81b321ea2dd434f8f6d0ece3f241a7815d176a10e411285530c7d1abe02b83ab23ba009c00884ad057a013c0268b75168606b407590550d3e09f435787670eca05741188bb523c22ee42fa826f20621d6431c859f0cd547862b1858ca3bf010c01f8b9d0e322d0a8eec5410a862e740278b74a3b7013c0268b751f7a2d0a7f6c11d023e14dc7f651d987ca0d9a8ebc1a900f947560a78b810ae23f0c8298b5ca3a714a42e251d187fe2cda5dec5e9177901fe1c1807ea39f0334106518f89ce463a8e6c0572045472e17c8322a3930ec41d781c68e9b1364176874c8d17118c345856ca38f161403790c8a38b02a409351c38306470614c81caa37f04148dec29d023146ee24388dea37316a42d9853ca36f0d0c19f8476a257103c25f80a9024e44ac8d451b58aaa154c22947118982455a37dc6fb0e2146ce0a8814f040d46c62108357079146be272864709861c128d6c42d08a946ae0ed820ca35312fc1ed51a78b62169c29e46118c16184429e51a5869614128d1c52b0a3e18728d0c3c9078615dc7be519f898646328cec4c3231a3d9c282519b882e138c8ccc4c3232f46348cacf670a0d464e2c983730781464625784a908f1463e09981ed8d8e14120f4c1ed054a07a28c6c2df0146049a8c5cebf18de0e2c76951898b420f42107c55b02ed082e10782bb0415461e33a91858baa45fa8c1c63304f14606527828314dd41e60c19079041145fe18c866aa2fb172c0ff432186423c4432e517b8b06064a8bcc43501dd45de24f8478a2eb01ac0c85173860e13cc32f517189f6366a37ac1ff0dea101289ec0f122793e4605a8f908de71b34379516f82f607f28b6c183041145ae37681fea2d3155c0b8474f89961d3a119c60504650f6e1e583daa2cf062c7f751658c5618c48b1c5b50b5614f28b0c6031e59457e17d865c8eef0a243bb515d85ba1814329515b8aaa0da28acc6ad0ca5455e1908f2f0ca90f5e1e583d684670b741198652a2ab15641b351538afe064a8a8c5d506320824035820ca29f1e0c32f514d886203ba8a5c19f1c2d45260fb91478aae05d28a2c2e32287133c32a514182be093289fc42d08ed44f6301824ea27705ec132513980d600923c5c78b08093c5e1838f170cb944de2c083788def172c32f42338dee08ca39cc65f0e72101289ac42d08a544ce185820ca263189c32e512fa2560f62896c2d9098a02a4094c0f902511bd637a873aa2571cc436051298b0241d2893c6230cb944962ad8170a2470f4425c51218e620f6a88fc45708a601347fe511d8c4609e288dc183040d446634a8402a22f15440b851158d561b2a889c31104d20842391c059072a15c403e872306e1444622080391ec60d3a887c04102e54436873822d0dfd442e01d90e70e3e3f2282fc61d0c2e085c82f4fbb80d63eea87ad0f500f944262b38059217205fc10a82fd0d121bbc0ff501b80da41ba7e7c02b20aa3f3c80d51078bca0f0a846c445211938260358e08a20b159c37e50cf80560e8486751038e1a0c920acc22b02b1))) (q (q (ReplayFast.packedGroup 6 0x13b48d451e78306022c0e543db88220f6a8f2c42f08a5478e14091e185ae438419346ad85ea1ab28efd139064d477604e8b88a3b713b409951d98646474638791c59e862e128d4c0bf1e3d1dc616b874f0ee21e0415491838d320c928aec3130599455e2cd90c8a2870a041935141821a13b4098513d85ea0c9489cc70f22633d0c88d512b93f2446e267918ca1e30d4c22c50e18e1e436e790914283d305540f450cd83fe1bb438650b1842e42c2864c08b218b057c0e650c18b9e174c29e43818c8e0e025d2c30b17492c5e1d58b1691bb06d446e471185ae1c427cec2df225515262a48f9c8e370e7c38d50b98a7e478285bc3152305426e20791a89e2f13cc78b508d85d64502845c3ab216d056601b8158a0b70184866502b80b243c280cc2df1e952f762798bdc978b0c045e24b8985c62e22809c4c722b93fe61d0902a9fb300e4846475780c21d5a5aec55716b93f4619f91569f9f013c8624fbf877a422a1bfc06f06fd3dee0278ff89e9713348e24f0b899a0c8c7a291c497df3d7c1f681f697d71e0434c874297bb0c1c32e4bd585c6133c7a18f21024a44f47964bcf85da0414309824e9793060c7f74bc589d644c25e0c4f7062a19a25dec4d3084614625dcc2d3063d2ed6264918c970b13345c24bb189ca14125d6c1870ba63d625d4c6771b352cae27084c30a092ca65958b29097103ee099911501c900c6048803101f52e967a58332974314141a5c34b0cb92e76188911a973313fc18d866897270f2c262849a971f0c4c13a4b8b8412083404991389713133c0934b85814a049a5c0c3190baa199a5bac4f10cd2199417985c70f1604ca5b0c31b20e5096612c81fc96bb011c0fa8176968f0f7c1f584b89687154c01f4b41805e1504785412f89e23e3c0974b3b80b242e258bc541213640aa578c55703e605ca36ac3bd0da925d612b825b04be33bc6818583032d2376033858321911e4613e87650b1d1c7e6138cff034e33ba34fcce919de067c613417d823a047c0be463f801a3e320adc7a3017e1f1a029c05302b62bd21f4c3e917de2fac1cc8bd487d30fa45ee838d17b10fa61c3838517fd056e8ec83e9070618fc0198fe30d3e0fbc0ad463f810a0fa625684b307d200cc3bc806908ee18fc5d68ba116ba2ea438f846511b91c7e3c8882f174a0e3c1d28bee8c7f0fa401985dd00d218fa1f4d1d907d11a7e08f81f50155056e5ba8b9d0076056a31fcba1176201948e843e9823e02ac2dd80ac869b006c7ec415b894a047c05680ab07a6078c0fa8b750a920d3438f815a80a72ef402940b18a92436a029c05301620e0c1f68974816302c45d6417d829a011c01240b180a602c40068049008a12945ce8b4302fa2cdc02a8fcf175105f608d8fde8163014c058863f023e02ac0be871f07d118fe7f18052816302c402943e987a60fa41f78ba51f7e2e720bec4a503c607d403b8b748163047c013802f005a2e745ba83ef03ea02c2029c0330c7e01ac5c0805302fa12945d08b5d0e462ea231fc05315e105f60148b1680a71a7c019806f167601b400684a50bc205f40298b8082fb0eb48f14053976218fc01980530ef205f4370827d00f625d64ba8bac82fb15ac0be81fb166d2cee019806d00de014c252869f0bc22c6c5d88b9d17022cdc5d68b1707463f4258dc3ad155d1a7e019806d00de00642528b81166e2eb458b8b5d174a159c01483a921c2416c5d8869f0d3a09f42cf857d1eda034c3b2803520322e745dc875920262ed257ccf7b0ca92abe1f28f5e894b066c5de84a51ec22abc358803300de2ef42528f6103362abc358803300d62bc65d08b3707fe0fdc5d885e117492abe5d681ad16e912962528af492632eb40d78b9891932e040d18b988d63011c358484797022dd40cf8af4908b21145848af1034a2be2422c845179e069c5c24845835e068c5c946b18aae07d40b944a582261294358480d8aea1dca252d1d9022e066c25684b3155e23241de83b708ee20345d08b5d0966129422a8ba9023e0474033814f004a11944238b4308822e72406c4ad096611dc08b82bd058609d45ae884504b62ea45d08465010a047408f880d101e0092422c4b3094a115408e811f16822e3c5c58845171123260cd811723b22abc842808d00ca01a45c08b5d095a12cc23b811705860af413a82c704b6081c5d48ba1166e119449888c8955f2c6c8428aaf17092c6e5e58b4716c2047425684a50966047c1de83b708aa2f0423b8bc5108b11042328847108a02140124aaf96c2017c0a38bcb168e12b4259808d00ca01a459d8477178a11942b88aaf105e0fb45e48b1b071a4302557cbcb168e12942598455178211041c38aae8d631ac48ecc00d007a00ca358cbad022e066c3588b81034a2e62358c11d023e053c03386fd004a00cc19f86b123ab0f0404646b187d23f8a2a3c54704621ac28abc11d023e053c0378024a20b090422b50f589e604ca86ec06b01a9433e2c48f5b00693e96032877a920b24147d282c7057a046c019806b041203427e4c2e30ca924167e48033001a3e942f5811b02821094211811715ea3ff45d682c7057a083459b897502362414867906d1ec125d61d183ab17b924164ba80c51209433e5d883ff174141b603790dca0d71bac3895069899e455a818d03308f13f267d28b37174a0fe45d84fb98236) (ReplayFast.packedGroup 6 0x27a60788105024a048426480a313d107a60f48250a0e7184c8785063a3a20c9a56bd063052644f48a88ad695c349043864ad7a27a418c10b907315c219241768bcf15ae050418a811b01660b345b085cd23ed2b8683980e520c6085c16a8ae0a0e716e417580e520c6085c8398aeaa2df060c5c74ad7947227e456b84c91e1d2b865758a3713ee42dc17b81d115c20c943868f190dda43244ae8b8f16c205e405a81fca0c7418c89e9151a3fe2ba2785c2d51e1544f60728ae90cde2b9a893c2d5240e2e145da89e2a0c7483c0728ae915ce0b5433783250e9a1c3c56a8f43176a2aec2e189f493df0b545c246f789de1bda072c9ef01ca0a0416b82fb20d13cee18b814095772e1456549ef81ca27bc140922093df0394149829d13de418c2ea8abb1e76483255dc31703aa17548a891ef20663d624f7c0e505260a7416b8abb13de050255dd20f150649844d949ef8636046c149829d16c202d432582eb05ae0a04907831f0e1e3d0c4f782cd039e1c34376916e93df0bac160823523ba07da408c2f923e903964f782d701ca0bec408821715760c9288ed11d17b92aee38687830622449a072c9ef01ca204410b8183171e05024cac10504324532408c811227907fe0aa825081cb08940ff881101ca2aec4d9912b13f201e436080a30d56105407340e585ae039490e8f430e1e0c9417c895a81cb2d8405a8995157201e490e86c10d561054072499592da499c4ca526d96c20502921c1532451418e16b89b315060a1c92182f520c549562ea80b290232044928c2fb24a53e468b98f9121e9449e13c84ef224d48be04e90e18caa3d545c44811844a07fc4f7881115760bac92982f305f20bd44af8a830236085c5c781831e6e2f544d984ab082a1aa403c922f0271287e2dd8fe4902327bc2ea83191eb2053c325925305f20bd450f89331022046c8f78f330b06086c8b14a1f8c963ee479b49ef93de287c16b925105f60c943878f4321c24972928ca390e861c3c7a1912a943f27bc16b8a1f14720bec9284a1fa4aa0bdc1758217143d04b678c86ed025a1c0a935d20321e948262799208a4d302f44af5261850e0c7c3878f4324872e142dd8acc8ddf16ec3774a7180ca023250fc2d724c20c924f7c2250cb607fc92a8a71042e42dc50f924305ae0c9438789ef1e8649724f7c70d0e1e3c647a189ee943f2d8405a90e11372287c933c4cf24cb10543c250e185ae43843a152639e421952538d25514e20502930cbd50e1d29c6175821714e13d1e7a386ca93df497c864911b13dd497e88d8912a4bb446c4dc525ba236273a92cc41506de100a92bc15f038926ae48390c913554956907925385ae49468708324a49f0c0c099523f823a08647995239899e0b8c1308124a43f032491c513b99ea45d47085131817a0c0c27691310265432605e830323b541ce0a08a71862a192c08d8b8f059a2d840eb806b019d1dc60ff8a9e84c33d5479641ff84c229745748771219207fc0a046f98dd61b020ffc1ff241e0b5c90f832483ff455c0ff85df0df226bc1438a7e8df347bc311920f05ae0c94387870d0df20bac51a8bd5042626bc89d8a7e8ddf2e14538434d970a289a0ffc0b3063617442e685c71732455c08d864b05d63d349078e57247e0304839859703fe18f41a68fb683ff0b5c10d85f5059a093c0e780f103fe1bbc7a18f30a0e702cc2e885cd17320c6c08d864b05d63d3468285bb0b6a41cc1a645e18bc202ca839c2eb0636046c325821b0bea0b34127824d03ae041487d9073019d493604583c6a497104407150c9a192050289ccbd50d91432610b8b8f062a09e43188b6100d606542cd90c9146a44e44fa52498c2e093a3b8c77115d2098452e81410baa0c648f79249227b27d416b913d14fd49260ea8f590b06455c90a477195d21dc452e52459e8a0c928f3c59b23cd1dc63b88140a2073c6488147718ee24912911c70f064d1dc63b885d523de18ac31892231595491692289f4a48f09447e78458a48b085c2ea83190c960754799920d22a21dea8ffc5d523fd490e17b82f91241486617582c1047207da839c085243241ca920cf191f6148fe4bb8287141948f616082b3058e428291dc2c10566093291cc0c7004948de04581cca26344c4364523584361802919c21b24630934127804b02e548be05a80e4a45b1954915d1830f0148a610c8024a3c70bac7998f4d043614f2130d1e3153d04b60fe826102591df6265877c9e530b842678f2922351df6053874f0efa489e39883da9e970b8426586550efe1b0c7a552258132024c1f8522390b221748dc51ed8c6247b290ac209242a0832910d21f064d42867a690a10599487e3878f43243b446c4fa4ff5808e3fd2907c2f7241d486e17a91d8a43301b41e2521780d640ca90ac06b032d484e8db853ca4233d14193520f85ea28321a6c34d0a7a0084067520d86323e0279dc64b01a20c640ea8f3b22a23f7a905c21b0599482605e8132a40f2e1456052058a46147c31e5203818202fc4905201970a267a8b7ca35135e29fc17b916ea3ff02cc0a051fd80920daa2fdc5fb0a7947ee0328b60a3f30f241e080691ef9064603381909e77075417580531e7607da8fbc09703c147d605f84f1026547ce11a82cca3e3171c8f7c4ff063619b289cd1390e8547b6315853ca3d7030420880e4a3d3)) (q (ReplayFast.packedGroup 6 0x1af4376908d0ee22a2c0609264a11b275c50b81d1060a03048be494f8b0218e2379c13b0de5251e17e830515051bce379861312ba42342db920322ea253c4a384c908221e128bad13922c3490435e412d9e3204b49048a82a2730b7c5da9206a11b25743098a2d01462ed436086ab0b6e480c9258a2692bb05ac4fa49318b0618e2379c13b05ca180c8468c3f1f0e480c4988217061244e40e8826115d6257465c920902f21bca130c261223524c6846860302d63e1c49889f515ce4584130925ea2c30b840e8812d0eea458237cc6f903c9096636486cb0d121bc412c513982d627dc4fc913903d14236301816b2119452e0d58e16a1b71b149384f0781463c1a846ca3704c249727c3c303060a257a61fc30f1f0d30ee8fb82cc8de71bcc0fe4c2b987630ac0d58c3e9e770bfc8a84a81893a11524bac4b109461152422ca3912420c1c42249319502496c541893310c31af41828f192411211651b8a391242211492e47cd8ae64a5a3c0c4110182038a2ecc5d91bd2452c62745d98bb2069c0d68dce8e7313bc39c46ef98a638740cf8dee8bb330b40d08c3883230c2c33d833282d716e40b54123814a048a0b5c16b03220c2c79d45cf85c62e120c8c16b03220c3c18d8140832349e40c88a9e869b0d34362878122c10d36078832b85c63cc20c9c17b018233ba0c8c16b065605ac18485cf05760ae4175819102be3d0412585bb207600547c481130af207320c8c16b0612173c0bc8ae7032645d40c8857906120c34179834d24064a7c48389b324c217622e7c16b05720bac3e6816b061a0c241798ae70b9e28344998a8324121b247a182e30ddd0d3651c8921069a211635e8f1924d50d3617185bb0699176617185bb2401173e0b5830d065a0bcc15c8ae705d621142e78d050bb249a451c45d982d60cb470e816b061a0bcc15c8ae705d605ec49084f3251a2f54131917a8b9f05ac1968309016a173c2ec8a388b9f02d40b5832d061a0c241798ae7250a02d40bd85ce908b25dc48389b3227248223e6c15f2502070a2ecc17b2509173e422892082d726ac14d8ae7211a04ec1758975066605ac0a78ae70b9e06342da86770bb21f34430885f860e13cc42f45d9a5161934327853c8b9f04ec175833315ce173c33b895f0bb22a0a42fc0bf251e1b2409945cf95ce25d409d82eb0666217c0b5814f03aa436c00d806b00ce08342f189310b9d436e0cb85d30f1202d44ad8307108b211487a4fa5896612b423b48459e324a620b5c29b02d51f2e1c48c6482d70bac199929b05d625d4199813b03aa081c7ac87cb02d6006c00c80650cee178c2e788451365217e48389850bb30bfc17191f521b61b220b5c16b0ef6217a0b5c1d505d6192c066877b1fbe00840fb816b0bb11f2e0ea82071eb249dc3e587cd120e178c2e78fa5108949de1839276a51f0b8c86d485f90c2217c2e74975a4f225d414d8a9ea513027494750e185c6133c87052718f02194a671d27118a525d64ba89aba4f22a7a4bacae7211a25d4573813b1355309e6138c7f01ba33ea4d5c2eb06664a44671821704f226ac2c1819500d64a742f792a124064a246138cf519f60b340d480dd19d207bc63f529da406309c94e8cf49357188c10b89ab0c42241c3198f17136524c64988af4a2f71b240984d0395ee2e6c0d78bae99c705e40c9917b22ea15e495389850c42338c89d825f1a054a9e901929ea5230644033821725214a966138c1b01b2312a951c61704994a8657b8b3901b62e9a94fcc2722764a760d78cfe92eb0bac19989752537057c917c5e9038942360af82eb05c648bc846824b0c0603c47968f551e6148be26782e3058248bc7a0497592ea32e610b8274935744e44d5497592ea32e451a5299899e0b8c94ac7750ca932e609d82eb06664a544c28933017a034465c52978aea19b294ad203135e05ec708895b1b0e097c78b867715d132e66778c27034633d24bac13b12ea01949018cf519c633bc12d8a7e92eb04ec621920319ea338c4ba8a7e988704ec0684c37986e310a62ccc5919714a4e032808d001e032a783cb891e0e037a802c4ed060e2f140869004847308e41665291832a160c13c528f8d862e22946c65d17aa1e1a945c0531e6d4a2608f90dd166d49de0ea82071eb202d42e3927721e94a1e90a857904114a1670e91751a09454e8a9917b0ccd429603390a4a5070834103857f24ff019c0cb45cf8b6a173c2e9927f21814a06089824aa4ff19348f1527d9956313406b8cfca4f70e0c2c65279863a039293bcf1522e5176618c85d8a4eb0c5c7995273862e17548939214a4df0c9438687830ded30de61b81a118f9499e904895c9f8b03c49334ad785ae194a55dc6330cd907a648992091371039616a8ad705f607a41408fc50e1e3d0c55d85b701c907a69378ad701ca16dc16a82fb064a1c3c7a182d513d207a2938ccb501ae3412937c5b901c9499e04e8120a4c340bc90451d985aa4762910c10504a1316606b8c5881cb039457345d98bb2175c8f1521d83a2028c16a83250e1e1ba40f54497a3ea02fc7a3412d9e3202f409684970265483e188811b171e0b341008b60a41b0b5417b91ffa48a2e128eed02f170926ae4d58976a3a33cfc6c85151a05e47d289ec16504a1449e18c85d90412160c8f741e99e860b545c286e9224e278c30980a303d1) (ReplayFast.packedGroup 6 0x18a423c5319952640644ec5317829e070a98acf4320314c4e7688ee9072e31b297ec55506c547f62aa91fca3e724f497e8908a1330c5431592c89ba301a4020808c83db139c0f6813098af01045384c33847a47ca617c64b042e4262615cc3318ae30bc0d081ad1855315e61981af034a30aa617cc2f034e3742619cc3318ae06740d48c2a98af389c0cf8c56986737dc6ec81a318654c469889313034206b461e53139862069c6eb53119c0e31d40cf8e3ea61f156430b530d85820acc1294e17a61a384470b81af18714c369868c4f034a3112986c1a70346393a97bd2f71535497692e8ca2a617130425f894aa6133d7c1218458a4533d3491482cca4af0a7492b51bb8e16141a797cf2f064d39e68dd88ea83f707ec73c53078a56147c30b52a3829a054c951530580ca0462915c2d724562b5a357c15f0d5d4a8e29c852725454c0e27382f92603141c3638132a5ff2a642438a8ca5fb0a1c49a52fb8606463a97cc2f70e861bb448b4ac5898212fc25e8ac4a5ef120454c52f5849e17d4924c2ad24914bce270846ea5e314dc296863ca5df005c0068108a5db40647a2cf450dd94bae29b85250c394ba62ad86189e3f155c0bb4d0b85a23c7a534ca69130a25fc141898a98b33164685529d801e4a72973c1170bb14b96007800d019917ee79f85fb09714b8e1448a9ea5c3088c1664cad845a08ac6a84c1b993a306c0d38caca2ff13ec8bf52df852e0cca96ec5fd044504a616d84c9025141861158dee81ef043407b503ba0c240ea904c30524114b6e16882d313894b6616b86549f8f10cc25c4aa18b023f1a37dc2ff060e2a0a378c1d105b21a22109c52b204107f636486cb0d121bc41098aa103f9099610a82f5244e1bec13251dda3ba47d28b7c01f003245ba96bc18305322e3a96ac16303894b4e2ac905ea5a302641e852cf803a005c0674f3b9e762e12966cff108ad4b2e319901e8bff17fc21a8222a5030c2c94052af953e4abc53f52c9843e09da963c18306223d62793c2fb1e4d4b166298cb501ba39d2961c117038d4b06326822105993e4678c87831f211c2616a83248def1c2437b44db89b6046c27e842d203e18d425c83cd0c1d47fe16a91fea57f0b5493752bd8c4611ea95dcf4324e13d569388f5520254ade17192b6a573058404381cca56f1e1c3c787179e621c5a95ac14d029e0712959c0cf02714ac601e80aca55f0a0c52e52ad89fa407a955c2f505f62a0a954c08b02311a5e34b8326a2f70acc8bd420f838a083c0e552a78bea18e2952c30b053e0cca1edc4cd07b54a8614f8c3e95770c5455d529f8aee14f294ec00d019d08a61898fb683cb08a40f25297a52e2e7294dc6c923e94a661048299252f0b045e44f3185c63cc2948c21d17911a3e17b8bb884cf0bd45dc420f8082083a07bc3010c4e099c5e240f381e603dc347528d860e47d2942c55102e94a060ea928f0f0e1b247c85279a40612bc7da527185b6132407c81248467133c07c8232a4d713f4216926a9f230c1c7c8526b8c4611e28a0c2ff228149a628f8618a18f013c8634f319e863c84798822f1e59499e2a686188ee30b5c3b8831e94d3499c521828914d1499e1428287148d49961858332a4c3027486dc4cf05c6436c5c4525f8cde495288ecae90c4e2b7a0f4c1e90e19079e16981e693570a7488e40e581ca26aa92ecc9d04b6323292dc1371e7e487a925c021002602aa87ac4f3060e04c25f0c11322b9257618390f481cb0394185895d05da19ec5f0524186be041c7bf515da2ba0104125523186e60f1a913c2f5063d48762e380b50415482e29885290c79481e216920386a63dfa900c16d04a146ce2c1863c9e4f3c9c32f517d82a2053c104517b841a08240358fdea2eb06b4622516f819a46ca8aec24b055a05ca89ec0651fbd44e60c3820aa05b193c8164f29885a135c1a9845292bb2b9c794895ca25724c4105511d842e45ba846c2ff23e93e8e326920a9f0f0834103857f032d3d5e26b8fa2984f4a9461380d701b632a2545cf432319251e2fa8f570c2d0396072829b13551bce21a84b88ddb0b4c19246eb8bee185a25dc78322390ab6125855b049d07fe10b915c83d7482436682ac82d709342ab9230825b02f478b40dfa22a037a072c12d0dd605ac07281eb05da19bc37682df014607440ff86f30426085c4a3921d0e06191c55141eb81ca05ac09682ed0dd61d3432c84db151503960b580e483d31e0c5ee416b825a0bb433d874d0b6e3e1c0f58c3f1f0e1bac09682ed0cf6196425d85b702d627e4182908d0d9204ec0f4508d82d6278c052872f07b53e1e375812d05da19ec32c84bb0b6e1d340b589b9144e028c89c92270d812a860bc827693d3040489e495f8116166c0e5412da4f204b2373c2fb064907fe16f86bd0dce04840ff81e48de70b7c126824f02aa03c43794845860a1bda379c6f9024107fe07881fe825b2a7c1728c3f05ca1bcc09d86eb02d63e1c4ae82df03a221141098217025a074416f86470e061a2435e86c92236499a422c0a305be05ac126824f02aa1be44f4412d95d644ac4af812d0d791bce0b5813b10891bae37586130de616dc0728a8b8dda07ae16f80a303a207ac89c40e581ca285a376c16b01ca275a375c6f30dd907ae36086eb03d51dc67978f2c8ddb05ac11280e51542285c4eb84cf2236)))) (q (q (q (ReplayFast.packedGroup 6 0x203e36e8b828ed72f7c58d8ba6837f1d5c57e81bd161606fc58d8b028eaf1d5c1cf8baa8eaf02840de880f16160e0c6e841bd829a154494f40a1814206f41c18f850ed506f60de8ba30eae4ea405081b70336053436e855b175e00bc5db858f175640e43b04757973e06f4050814d0ead1dae0de8ba28eaf15745d186dd8c9e193419f9358837b06f457b80a1036e2ebc0cd83970b1e028436e939d0b060e5c3af8fc317761d5c5af46dda02a2e7a23fc64d0c96160c31b40a1970606f40508af688a31934325894e84832c0c0dfc3a5160d02860df80a101a61d7c36e819b08fe09041cb8b9f0ed61142120c1bf0dba0284069875f0dc209f423f819b048211462288bb68dbb0284069875f0dc209f436e8f6d037e159c23f819b102a3fe41208f5ba06a3d6a40ac8151ff340ac5cf8bab1ff22eda815c64d0c9240aa40ac40b20aa090440a50558ace49ec55750358a7e2eda7add101174d02860df80a107562eaa40ac53f18122c6c5fb476b805e1daa050c19b037e02842b38059102a2e7a3b5c5410c9a1924121855b0c3e10e41a78f5b272d02860df847f0336193c25a864d059612ac2518649029a0cf42ae80a10ed62a845dd90b9176e40ae12192e88ed702845d18451176e1e4412044518ed62eaa120c55d0c9a1924121861f08a22d148458baa81434e743af8fc301422ecc2be857b17462eec81a8baa81432cec0fc902b167202841208ba681431d9413e875f0ace41540508b18a0ab3f0c2ae90ef17562e8c5aed05316bd09063b2827d00b2090482a807b00522d7458c505581ba2c6404983f5174601b40674241848241545a241bf88fe06fc5d753ad853a3dea8c0d18115194eae28b8c00a75306f457b529f8c9e193419f929ea7470cfc55053a1805200ac58850678aee072a80ac19b1681205680a876504fa20525cbc393160d20561d19066901f0e84608472387562fc2320cc11072e2c1a23fc1bd039616540a682c5057e09d40de81cb0aa21904327864d273a14f419f82c5057e09d40cd847f15f62e1c5b18bcd178e1c8c5e1447f895612c419f847f102a2d6c5c68b91172e118c12f880e902b0cfc53e881516e22dac0408b66902b096c40a4723805e1c8a909c62717a62e5c12d8b7094fb29f45838bf107162f7a53eca7d15fa0e545eb4a7d870e0e8457f46418c9e1934255864b0aea484c32041bda7420e0c9d181bd22524ea45d14897979a0e4c5e341bda7464e840de81b5112e12ac258847f058a0afc13a93a917e22f1c5c68b6717f2096c2338a7c912f4e841c184ab0962225a9d4c39317554e9e9d3838907262f7a9d3cbf1073e2f5a9d1c1c1175d4e860e08baf274206f40da93a2a74b2f1c0318b86a7472e0c0698b9b0e822d7a9d0c1c103361d7c2c78baea73f15f45d9539d8c9e19340a6833d0aba14f25f2c5410a7e2f9233ec2e90cf94e6e0338041036a02322f3c423015e179c65a53998ab23c929cbc5670b194e5617c84e71f594e4e05f841726054e46387871527173d0c790870b2713366479650e7a7124e2c63546d38da6439a161c2c3057a09d236dc6db20514e3e9c793911dbe0e447775391872a0e9c76c538f98ee31cc1c68c6aa7074e0c76c8ebb07323b7a9c6c22d12fb110c4be538b9d760e8476f5389a71231dc1c58ec8a7130e1c1ca8c62a7074e0c76483851ddd4e0e1b6838d27054e1e12d86fea70b067470e4fd78ae23f5a751cea3070e3a5a9c1cec3070e3b62723ce53087e391a9c0d2450a1546ee2408b2aa2bf13948dd915e9c6f13442294e2f9c6e0e1c717537f895e1284229537d89ea44fa9bdc4a70a310c06180834b89ca0d2a9bcc4d708a54dde7568e0b035231da6fece05070e37f233ec67d0cb13c962688f24a6eb085c14990e4a6e715dc1bc432185f60c823c5c0c50f154dc616d8124a6af4d5c1d183971cb105c60b78171001a147c0cb536f8d320c9a091c4cd024541ce0829072a3cf0a648f3534185aa4d02948c299252127a614e89e8a29b03fc8a65109834e44225c5d17d17154db61ac899500494b0608e92c097d72fac3a7514f89ca453c282536b98be0e6c63a46eb89ba1baa9b4ccfd03f707ec70a536785c2194a9b2c2df024d09e61578278a6830b7c9a0532781fa4c9a9b1cc4b033e384a9b0c4e509ce13844ac52fb817a4bea9afc4e509ce2202927c0bd249d4d763a98506a6b7005400680aaa6b3161429e51fd87de47f29abce5f071639a29aac2d51f594cee62f933b18e94d4e6278c47071231229a8c4af0942115a9a7c2df024946ee8dd878c86970d2c283514fa29e1d429a6c4e522bd4d2e02c8f50a693139417d8faca68f17646198baf15ee4d160d38b82a6870bec1c049a3898212fc4d1534185c6276a7f0c21b1fc14cfe1d18ebc83ff046c0ff478589861e1299ec2d5024d4cee1c48c668dcf0b5c3735327886a4c9a99ccc4b0346384a995d32b11bd4cde2a78368a66b3c6c3765333952e029446c522b85f648aa998cda71d56098c712532f92a212044aa4ae595ca120456d4ba189ca2e82245c52309154cb69968872a62f053498b532da03221e2995c41911c914d629385350b894ca62ab910ea64f086407751d38a3e474a992c2f906494c8e021836688d311a4383530984824c22990c61504993f863068fe0a63f0ae47f0531d898212fc473531b8866) (ReplayFast.packedGroup 6 0x9dc5e993a521e610e434547238d62028401a90c70692090c9ce855f037e0eec6e890f3178e10e48618b628d0f028401a90c70692090c2ae81bf029a2bec3438bc70dba0eb45c381a7132d1a1e0508349006a431c1218afb0d6206fc02d872317a61a2c21c86868e4702841a490ff006a431c1218b490d624e740df87228ed700d421184251ebd1c8e2c18b872116069c3c846b18bda305a1a4c0a1006a157425184b10692253c22b8686869300d41a48687a1e6156e21090fa8a37414c5b14349814200d486382b7058a4392040c349006a4e7404085830b021c8a040c035273a02840df84ab0962146c04089ad132e0dcc23a40818a36020401a855b06924e740df84ab096215042c2847515660d4c563841111e1181e17190688a832bf45c1451b975611743038540869302041a480350aba028425184b10d0e146a303c349006a17ce1d8907e8a831504232846316e115065fc846716cd020601a855d0102193c19e864d1fa62ecc01a855d069211f41fa4081806a15741a4847d0a822eac01a855d069211f49ce857b0ab602840df85f30d622d144a780808be700d42ae834908fa4e742bd855b0142431c11281bf0c0e17ca358c0350aba0d2423e855b037e110c5db86078d0e02065d18b9b170602045dd45f3976e14fc5d18b831776018c2f9856d0eda181a2adc349006a203c1de8bae86931fa43b587e91746053401a855d0dba2e0c01a939d0142431c57b814d0aba1b742c383490d6212ac19e84a30c9e12d41658aa1131e090c205855f037e01642ad807b04fa1d947ad498f95ee1fa401a939d131e16145d1498f8fd2263c3b5c76b1745263e3f48ba3006a157419e81bf0c9e12d416584ab094605345508b9b170601647a88bba8fd30db42058035273a1fa42bc83c7101f028401a8fcf0b763d7a3f4c035273a1fa45d78573160d1fa657b8587006a028486381bf00b60d243c886b100f600a44c846b1814203744c8455b8b0e028435880350aba06fc05080292742253c2ad472389560afc32582c5096209d436dc4770c7502060d280808c83105c472455b965e2c54599934b163915065d983f587ea2e8a28dc94f08ad0d2603982c905960afc9a38d02806b00d42ad80a10d6226645cf4035806a01cc3f481bd0ab6102c1e4855b08161c8c0df80a1131e1fa40de8035029a2ebc0d38557101d00d628d8035037a2e8a01ac7e9175e2bdc01a833f0c9e19340a68557273e14f201acb9f0ac2156c0df80a10a8216243b08f6d006a1b6c38c8349160643fc32046db814212d425584a3096226721a4c1bf0ac2156c2a085890ec23db47ec843f0692044c36d4277978e0afc16285750af22fe413b8b8c8ab7156c5d347e98a362e8a2adc5ed177d146e3f48b070a36178c5df451b975e2c1c588851b07ee2ce228dc0a11c122c645c180470ab6146c1b680a1034e2bdc03291d496232e7c0df8baf0aca15048674b0787ea2eca4ccc3d51631156e2ad8b9e8fd3146c5d3455b8ab6146c0df87e9133230142b2901d088230024cec6b11651156e05084a30962156c87f845313392c0e05086b1166126763f4855b0a36028487f8c09180210fc4d349998bd230323f4c7e907aa02844c8c6b116311fa6050851b0e4626822adc51b0e460db40df80a1169a1b6c4c789750ab626745a783c3087e1a1c5aa46db81420f54320c6b11621156e5a7851b06da06fc05082b70c920b140a689750c82156c2a882ad16aa0f044c8464186da12ac258864108ea2d5c23189ac8c8319041b6864f0c9a12ac25884770fd2264c29e85750781190622e8b4d0c9a192c1fa8b530af618da28dc6db0a3615944cc8bab037e2f9432089a58b1a1d7c7e1905316c91906581851b93322eac320836d014212ac25184b117c6146c2298c19087e11dc5b684651349146e3208bab037e028487f851a93330284326864913322c1c2ad90ff12ea187c1218118960f19045838be313322eac1b683c5037e128c2588453183210fc55846db8ab61b6a583cb9f0c822664050864d0c92340c581855b21fe090c4ba861e96072eac4cc8565176e2c5c57b49998142266487f8b9f168a02840df86411756266487f851b0aca427228dcbe316a211045b684652186146c888400588c600143454999975619040df899917c630645b6854508ca44440898b5095fb06945cd4a7d96b606945b1499997ca15945d581bf16ba15940df9024932326644c8860512f509de13b81a31f81253e02590e88db70284326864921fe25d430b46418bde2efa0dfc383037e1b6c3208f5f14f91c8e05084b509461ac41f846418c82028435880a1096a128c2dd8fcf0bd60fc2320c7230db606fc5858bf5072a1902391c6db037e253c1cb8722929f2e5c57f46db837e028402086db250a431c4a793a717e9253e0df80a10db6431c0209285129e0e2457e494fa74e2f8a36dc1bf0db62e8a44bc887017e240236dc94f044a019c5818393112e2e445b5825b034a1b6a44bc1bf0706128c25893a7112e43cc34391049607253c0328b03175e15cc5d983ff16712c0e4a7801b0c9e19340a6939d0a7a15445f18afd870e30424a7c0a100820e0c04647578eae253c5f883851801253e1cc838717d91d5e5eb8bdb071a2f7a0dfc3830eae06fc0508dd0902b0e945d547578eae1dae0de8bae8eaf1d5c1d483ab0ed5)) (q (ReplayFast.packedGroup 6 0x149400992a105ce0b940bb8223052a11142cd9236888b4a8417282e9016211143b6883484474a8417382e5002614940bb852d003607842ea8f89053e17740e241e18cee0c3c5d4866709f64bc2011c7a10d0e1ed417492a10d0e1ed433b852d0036219c0118197230a175441c820a80470c3c1748c3f0f2a1294325829b0a66008c29b802104460b342dc81e090cf0ba414b8c3e9093203c3b5c5b70d0e1daa3eac6870fa9200e147868a86870cfc1a188068fe7175410647e78cf61d323e9c2d722b11f1e2368dc48f630cf41a187a989b211523d1c15f04a11dae20b87b481f702f418180fa8dcb1d4c79090128a770a24193450d850e489a1a0c41b0a0d056e311934c81ab035409f882481ab056c19f833d084a0f0c03980d50cea13dc2878bbd230a200c433883f05ae0d045c287b086831b0435591eb0f6106c63628b9281ab03541a081b109aa1d5a0d8c68710ce056c21282fb067e0cf41e1850d0b36161c296801b0b7219e428c85b70bba14ec41c820b02f2065c188820d05820acc32c92eb0226457414081b10fb63c2c3f341b185aa0bec039915d05020c8c38986e5036114ee0ad833f067a109429d83c286831a1c43785b906821ff43eb82f925da16dc42140d58a6614b43ab86790682176c436801b004203543e988030b96031469347578d0e219a1a0c4d50c920d041a187a88a77044c3b5450f89aa13dc33885188a1b1d5c0adc0b10a1a14ec0ad850f0c9226620adc11b02b514ee058850d0a76145c59e853b0a2e2cfc287453b8a2614ec011801b00260084067877b019a496c32487ca8a1b02c4424850d106a16e433c851909f21f1c3f9801b00421e8c066924b017e028c64349998a1a20d2424c4d50f971a1c41a47a9823621223abc33f067a10941e0426d84da399a2b1c4f508ed0fa61858fca81631d5c2b1838d07d202c419e8e5a81631d5c2b1839307d20cf472f85ef0161158e1f4833f067a39621f4c757070e0e643d480b10eae0e7c1c3833f0bde39a2058c5630706006c009808d0ac6045c3ab83e90f96066c3ab8563067e0cf44cc8ebb073e044c7718dbb1ace07040dd8dfd1c5e08ac9c380b09333066c19f833d070e0e4c7668113037636c46b08b131c5d1f2e19f833d1d451dae19e834321210fa63ab848507d221723abc33d0f961dac3ab498f89aa253e27a8518909313e425c48398036008481b483399aa11b464a476b8bd617b477d833d0f960e2476447579cde0e1472e4563867a0cfc3ab93570ac617bc87347578ac620cc2f787570ed520ce19e833f21cd1fa627d84b88eaf0cfc19e8757070e0e4c630468b85ca30fa2b1c5630d151dae19f833d26751d5e62d839f18d1143e1a083430a1d1a2e19f833d0d16317c633838518d91a2e19f833d0ed60cfc19e8ebd07163b42343c687133a0fa6345833f067a1d5c3f483e90816145c53e838717f51d5e345833f067a1d5c205851713460e1c5fe47e9867e0d0419e8343131e4e0c287c5130a1e12e2345c33f06820cf41a1868b08164e0c28a85110eae0fa425c47a9867e39922b1c563067e0cf43d447cb867e399a3d5c3a30f951ea63d48c5b071a31723d4c399070e31923b5c39d07223ad22b1c3a10ac51ac61498cb88d1305240a586888d0f26643b6850d10923d543d5443d887a1c1a286c8330ed61db43f4868700260084056850d129e1ac441c87a9014a109428a8cd0929f144c28a8eee8a1b14344a74a7d97fe145c60a49a3a756305a4a7c013004220cc3b580ad0eda1a1c41c87a9014a10945928cd1164e144479f450d80260084419876b015a1fa434386b10a1a253c41f450d86820d0c5948cc90a1a335a3b6c76d133b21744ccc82d0d0e133c1944991814a44ba3f4c6870d16217426787e8929f02943d847e9a28a1dfc38583288d171fa428b85130d151fa619e8ec317b62f644c7476b883e1daa343c7e90d0d202617d83228fd31ec4009802108161dac056883f067a02943f48cbf163e14444a746878d0e21723b5c4d30ed51eae3d580e51011253e19e8cbf1642253a4c7c511129f145479f46878d0e20b694787528d0f20b4205894f109e1a1c407494fa3762152416c40b101e1dac24e91b6901f105c20787a6900f13f423b47e987aa43823b6c33d068613443b6834d08a91db619e83431c6d1dae1a0833d07e21c8e04e90e08d6310fc22092388d170cf45f38be90a1e3cfa343c341067a0d0c26b845307e2180c9304563867e0cf41d383951d65111641a882d1eaa201a1a8c44506a109b673e846d1b2d09a62b1839f213901ee136826880ab015406d83a900f519f602b802d23ad195e883859c8ab710b4540913e869f4d5c9a943498c264dd213bc5530cae3fca0dfc45522aa115a0dece710356392a01dc03b069d028626a867c810316043ac4035809e00147e891c6800b02045d3803504ee0eb413b868b0d0e06f43b586b1014200d48638349048643fc040939d037e156c11282b70c92192c162843906a600144d789b7136a268c272850717aa1d4a002c1af034a2bbc57f8af3000a160c587468b8d0e028401a90c70692090c0df84ab057e0b141dd8c57273637448798997227e09d453e8139156629bc08689428d0f00d413b83b9175d09de5578034837b1ac40508035218e0d24121939d037e1c8c57d868717a206f42ba85790772) (ReplayFast.packedGroup 6 0x189602a86dd027600142c381c50a8212ac15f864b058a12c413a845108f226b44db8909200a261a228c4ab0c9612c422886da8b93192c4cd82bf058a09d44c184ab096211e490989928ac3193425186490962186430d855908a9147630d8ff108a909065fb822d178d06e60028b7f04562d5a02ac05503722efa0e9cf85174506e619885171fd501660028b7680ab001436e80550a862dda02ac7910372090436e93450ac22e0c02c8257000a01549cb875f0eca3f0c13e81d321f22dfa0e9c059000a192c228863b08ba3f5c87c8b7a80ab1b740dc82410f224d145c18567217e17240e986dd03722e0c2b381470ece015428e45c983721ec412086dd0f224d1408b8005038e1f8a1fac7831089074e0dc82410dba1e449a285610c96189455f4055977e06e43d883f504821b743c893451706045c002864b00aa071c4cd40558ace0014321858d0ebe1d94069827d167617240e98c0716fa00b40ae807700aa0b6488445618f221b741208bbf0f6206e41fa80050ac22df45ca856700b21ed22b0c7910dba090400287bb0dba1e4412081b90ac2015c5ad4561800a2dcc01685610d4642ea3ddc05916ee15843dac17f01a61d7c85d4791822e2bda36ec7b1175d09063d8824087eb2ebc5d38815175e00145bb8543170606842b3864b132e2afc2c681c70ebe034c7e183f520e22e8a1fac64d00c60dc4814845d0c4e41745dd42418482301460883a7022e2c2a120c11704820ea41d58c0083731ec41fa8baf0f6a2e9c5d58b3903721eec1fb8ba283730e940028b77033606e457b802d0f2201521fac7b1174e2ecc1fa8bb3175e15840a786dd0f7606e457b87bf0aaa2e7a3dfc553176e2c5c5d547bb80de0dfc25584b120611ed6327864b0afe08142ed47b18bd22efa3d3c5750c6d1e7628f86368f33105c194479385f20b542618785a48a049a3abc2c10566092a34fc0130aae00fa0bec01302fa00ca29bc4c305aa3e6206ac8451e2a3ec200dc29321ad004e06a801300360502292c3fd0e0d004e29b87570d3e004c280852510da0bec16a87b101e24e021a1c2d509860c3620b8fac802704f442e8343061a04f43c2834300262174261869f17621d6c34c870985f61c22009c85d0986215c428848110ba004c7b38b2a8027217434f82d50026049a3c2c13d0a491c7e189829321c51a7e00d88248027004c38f85b70d3d1db62618bb11f161062292c01310b9129627b866488330b54404428f862a19aa058c309051d00861858f588037006c3b6813f10ba004c09d87d5094a1c7c29292090d9a1e34422401b8162106400d80210f761e223b6c5b901610d0627283408d0f19cc6cd428f851e438a296cc37033e06b4722433f866237a462781a91c9d05d619881cc816304fc42e84c302761f04205813f10ba02c43c9868709ce1ed43cc85b70f0a1e9a058c0b1027e217409d919b0f7d02c609d87c1081604fc42e80b100260cfa058c7c1081604fc42e84e70a0e1d4c7a187511e3202c4904817506163c644ae80b5083214b400d8f9104160b040cb829709750cfe3fe87d709ce465a19ecfcd0eda06748a5430d909e120442a41758f3a46343f840b1867a02c4186813f10ba1f0420581748163006c29680b1067a0c247c4813f053e1f042db895f084d0cf614f87c1081604fc42e813b067a0ccc1748174867b1f04205813f10ba19ec0bac7d509ce05d20f5c647060e07aa0bac4c30d0e46540ba40b181621f042f7801b053e0c2c20c8021067902c614f830b0832006c01080b1067b4994159813b239d02c633d833d011602c219ec33f067a0f14058c0b10f951f1618786668f831f042db87568f831d5c33d8e75027e203c42e4739860a172c06087388f7704ec06646938d2619523dcd3631bc91e8600281f68edb38440d08e4e8d3f210c05287b88833106429bc0d510b910662e384190f82130c9a185c70d3e10643e085370f42130c40d84e50702141c151876c8f431e9c3dd87a08a6f1f0420c869f0b8e14da3e0c69f101d10663e080130d3e210c3e285e300260cfc19e8419078220da20cc33f067a10647388e5b071239923e2c0130d3e210c2078e750f83004c43685c70d3e102c3e08537827614da3e0c69f0816004c2e3883f104a21b43ddc4bf26851dae0ab8c968d3f16dc009876b0b8e1c7c261868707021a7c183813b0fa91e5617c86ec8f0b465480c476da38a1d4a38fc68710dd1a7e414934310dd195e7a381328a6f130c27283810a0e0a8c18387530f2647143e4453389860b549ca45258d0e2012252c6870f6911161cb8c5c84470c643f941959f160c8a0bac7b5233e1fe20a1c2f70649008e207850680271d5c009831d0a0211140a04013909214b4292801b002600840118223094a033429981430f76195c0ca87c1018233ec677817b0f8a200c0ba8ce90d3e068404683bf19fd078606087848287006c01080cd017e006c32b833f067a02c429b87dd0fca3ec43648f43233e1f6c1738c3f022e0a5c0a183c30bca078232bc677061e17545c087f3041640cc1598c3e8a6f14b4292833f00360cf40ca8537187e045c14b81e10cae1c7a29bc52d00360654292801305ce0cbc0b98ce919ea067467745339f56129609d8824852b1b247a1919e8447088c14a859b0116050a222c01b004213fc18d925f25650a5605888168447))) (q (q (ReplayFast.packedGroup 6 0x2f4674822719e912d625a87ac8a6b17bc75644b59026053c3de87f924b90cbe0a8882084bf1c3437641e983d210620a8c4b5065e0544184830f0a5e14e431c814f053614d412f87b11b1d097e131825f1c2114d672a825f1b3d12d625a81508a4f053c0a68def270a395a25ac30910250cbe3fb832f02a20c3c184830b05e6202c434881310020b64323821503a21c0c35e90190b6e20ea197c1510fee0c3c1848863102621a4170830b101620040e8864505e6085437b415182a20cbc3fb87ad0076149c29c86490c3212d4008801f0156028c29a8b3108423ed430f432f82a20adc3248153029a0a6c1258105254505460a88153065e0ba43dc47bd8022007c05547b980660b3230fc8630c3e202a197c32f0f59187e302884a865f014c7a6852f0022006429a832f0bd60f942108f8d0c3e023414f92b48c3f053c0a681c70bb20d3c3f0432f8022007c05582e5029e053430f832f262e1ee464b8c9d194606743ef87ed045a436a3dcd317029e05343ec87b901ba3114616819d1871187e19785350f7a004400c808d003e02ac17285270a72044c09d92790c3e004400f80ab00320534066916f0f851ef62938011003e02ac17280190a7205343de86190276044c06587c390861f0c4248de5195a392a424d04701b232b465148438022007c05587f918fd00ce0088019003e02ac019483985060c9a119c21504651fee27887fa906f107c28c47ff9b0a380c6ff47fb879643b23f7c52f029e14e40a9827504f60c5431b46ff84561bfc7de47c38f8602f43ff47bd829e054495a85dd041104b6311814f02a62e3c3de90b70ff63fbc09687ee90530abc13a47d981461f623fcc0a30fed01d62e480748d3f18bc3e44161810e05840e1466d8baa19b2312c61321a50f5e2bb9050808b014c18582e5066601141eb81f504a207547d18553007e177c41b813b1fbd00fe106803f040d0f5e4148f37061607541728fa31e9a3d040fb85570d3e1fe41eb81690aae0c2c86580210b3e15cc31247f98ebe116c01043d786160b940ea81f71e8205a44148f330d3e3cdc7c38839027e02347a6923f0c8602d42ab8fa3066630fc2a185bb0bda152401083c10b060d1423d83d70ff2105c4248843109f103c43c4843908623e2424c40f118d210e80288f08ff3039443d88f51196447478b43d78ada130c9b085070ea21d4c39787f907ae25223fccf190ff204cc41fc2ff150d20e602281188d3f0b940ea830b1f46011441b93050d3d20de3c4806b004101160ea882905ca0c2c022921900a60b322b6c0e511e50cfe19f856d035645d22b6cc2d035e377a022c30b105207541728045247e15b42ef8332906b08348be864290530b941628005049609343268649020a154c30b4825800a0b240fb85df0ad9206e00a800d0159205e10b8293049d205632284c70e09203e17b92ec90130be4881924e900b13a420a836f080d200e6a78d2f08ca352a3fec2f905aa3c4a3fcc2b905823e423f9c485083a14223f8c54d1ee11f9694687e38d8e1e623b3c7670cd11f76317862903711f6e2618bb08faf034463f47d589ce493a3e5c2d724591a7e0ea82070d3e07da3e4c4fb0cc91f067a18f2106563ce432947bf85da19623ddc4f709aa19a43b3866a8f171e2c7d847b583e207cc166425f84be096c70d47b19b3e09746c34791811202140124769a42246323b3c57b0b3e074a2afc55f0b3e18242e2476180da0dea3afc59f0afa06e236ec2d726491b6e25e850480630cac0188b888d4718f46178636812b168404a83d08027004c9b646938026490a348c0132451136e00984da8c87004c90f46258026478a308c0132141183e009923c8b93004c8f6458d802645922b6c013171500fe009803e8abf004c5a145498026458a2a1c013218115060098f828a7b004c8d3451b802646e2251c0130c210fd60098fdc8483004c30741d3802636420dcc0130a790096009802482bb3e3429483d080ef01a4805405989821394349405580860d9201dc03b0dba01545cd800503562dda01dc5411f0a2eac01d84b1096a001425584a316f201640e980770c4611d455940778a8200ec2588005095619343258faf16fd0166002846516b100ee00980550dba150401d81d3029e0014327864d056e12ac32582c50962150c02c8559210214f4125855f0b06163423a87610ece01dc4bd8a53149a05740c48037147e189c5ab407780261b742a180550a82074c326864f029e00ec02c85590a7a157c2c687631f2a1d7c7e187610ece192400282c5056e4204125861f087212c4255858308ea180c5d5864b037209042b684630002264c55b8ab5091201dc0c384c126ce28741fa877484832f1c1158b4a837306e45e9405980aa1b742a18bab03a6016412085651ff61d7c7e1905316c608b45b74059800a0b1415b8055049a074c527403b9756074c36e80550b9201642a1803b17862f5c0d58565134900ee2a1803b178e15942c485650ebe3f0c28d403b8356442c312803b16822e8a01dc5430c922bfc58685491ff608943b08f6d007610e430d462583561a440898b448b933e142a041d38dba15045d5839303a5150631280550dba15045df45878d320a0c91345678ace1da22a0c2bf058a09d40028587038a1504255864b09623fac228851708f217244db8987135a189c60983a51815) (ReplayFast.packedGroup 6 0x20c01247f583b2075c891461d8aa618723dbcb61132601b404c858d019d1ece429848110991eb62e8869e8f4b0c6c31990e28f370c6c7db4747877a3b6a177c13f05de208a2c8c33b066e0ce42c880bf09e20aac3a343f9a2e60fe44ae40339e423d0c19580331e591e5e33c874c8dbb4d6c1bd42ef85de20c43d7813d082a1b743e8473b86f20dec28f800d06cd1cde1b383e2894b19d41bc913709491c8e33c85188dbb0be42c846718b02401a2c8c0bf0db914ce311846e894b174425244c786b246b224dc6332559107e10b8293216d0bbe177813d0fa110061a988f50c064dfc3918fb485df109424d84c705de143c4cd42ef89360cdc19c85910a1e19c4205841f0e7602fc3d284f1132e1e6c18c87ad0a66171c17784010f2e4c5439b473b85f21b72382c335067227bc26689908dbb0cdc19c84f11f1e04ca2c8c2f9098e1edc27884c7093602fc8fa86cb0d2a16442db8840898f126c33c86dd09e60cdc19c87050816107c26387a48e0b1cec3d984f3060e191c8fa86c909921c123d9c49b0f66170c39d84d50a3213d425484a7060e04fc40a87f5103a206699a91f4902b0d4c9018fb502264d6c8d047b38dba20f239dc49b0dba16dc3d246dd89361b74279864706760ce42dc8797099a424c80c46dd817e13cc323895d0d9213343824591866e0ce42088402898f02fc201873b0d9e257224dc6dd09361644263864506760ce409f879f102a20ac27b87b309e21c1c35e85cf1032209e26988368f6704fc3cf87b3102b0cec19c830709e6205494d4591904e13442c88999084a146427b899b827e20aa4ccc13f0f6719d44154591860e13cc322833b067204fc3cf84cf0b2247d236ec4f10f65126e267833b06721914278849b0d321b723a3d1190e8d209e09f881c8f6704fc3d9882705aa46a24cbc4f1018a0cdc19c840b08061cec3678fb0932713f489f498385ca3f52202c58100ed058e0b1859903990a9606082f7082e138c2028fad0f320a948b5875090f308a483d41398b1a04e239cc40f11cd124e43c84930e7125ee1a0895f9ece1ec2382c33906761c124a7c31120f123d626b92391e5a03c43bf9289210516b62d6814c91bb297456a860515cd232e1f292fc90f7141c27284e712c521e618284170b960e021a0c4bf0681210e16993488347314c0d18e1c8fd7119c2318da48fbb1f7462a819f1be91f760ce81a318611f666eb81a91c49012e02592848f230c647ac475f9b4a36ac2318da68923154c2d0814c8023004424846f580221bd203ac01100e91d6600887908dfb00443af464380221f72299c0110a65020600880808027004400945fb802217ea2e4c0112745136e00884da8b1b00443214549802217222a1c0110b19150600887d88a7b00442a445398022150a293c0110df9146e00885408947004429e42418022146a0e9c011094506e6008875882a70044120414f8022074a0a6c01103710096012801182a617a4008814f029a1bda0a9c527002314e40a687eb119621ec0a98115053a00449338e891aa637bc6d08e7f1017110c01b884280231fac2dc801082a71fac008814f029a070c089815310f621e440548cb8fd6053c0a692c3256921ee0a687eb029e21ec08b85e9038d21ee3f5814f029a48ba43cc14d1cae41846a9486f85a24d22436c4f51ef921a6570874290cf0af4256866a90c70a24785452d8a5a30dc6ee81a71c1d21760f5832690b30bdc26181eb0649215e26884250a31215626087988f5b0c643d648519f9e012c22c484b970a2b4a2cfc59f0be11a4e0b486928fc3072c02081c48da701bc3f0467d8cfa06a43694849875a401a421c0eb0a8d20ee25484a71f6a3f1490148218a3204547f3481389960f2c24d41bd837a3792400c2d5098623f23fcc4fb25951fde7c586ec84cb0b4413241e1882e07823dac0050f691fbe08d927486a300e41a847ab87361eaa3f6c00511b91f8600290ca8fbf13444a7466d85ce4992307c3190cd90f8e268913486930bb41a442fd8576183a04ac3e30129096617e82588fb319248e844db8c92136a132c28304c91f3e325920e8f7713a492c4767800a30ca307c2c90c1d1bd627d87dd0cd1124627d82e9061e1242343c21f0c01124633987670d0d101617b84910926101437a873b054a460a0cac1950a0914ce33887ba842b0c6416640f7842a03da06cc2d505f2139c299832501b23c723e5c2d526911f0e16a80f927011ef616a93808a4f053c0a686ef022e149a3dcc11508a90d0e27282fb06850c3616a830c8f630b6c5c247ad89ee19aa37bd2e706791afe17c91fe8d5b13043e5415382a60534175824a86470b8c14383228cbf121459540338c0600ca30fd1770a3114be27a901e896b1c3c373432f81e21afa0a8c4f702a1099e27b9186844f0b5c356865282a319d45de40cb89822b5a055c95d243a45ca008c0110f5900ce0788f24803f139432f40199a6a37141188d7e8023006414e81511042004400f80ab0032032c08a8033050214bc0a785390fee204c40587f905ea099c58c8c9d19123234785870f04c603e441d8f431966212c26b919f0c7a10b442c84f5168e11520f5c715025b1c2c3cc40cb853200660a7801902a6053400f931702260cbc25a8b8f04ea09ec5e487ef055e0c54065824b0f5a04b416987cf100221a440581d103d6)) (q (ReplayFast.packedGroup 6 0xbd4913832305024aa44c045418b4215020adc15b20050d36794834d240d101e23d85c706da101a379c6f311aa1bcc476841311bd22de20988b691db140483286f310fa24bc37985b911d92c5e3a98f43162d23b626184e30a0e1d4c3ad88ed0d3210b441c8671164308a4466492f8de622f248dc4fb1039124e497849312352c7e4b18493124504b640c8f2d025a1dfa40cc81912c11bce2808141082e1bcc21684fd023600ec28085b90ce2400c4c9879b0452160489486811f1a4a9c00a800d163e140421380ad184d2c7e26b937909720f841ee8a0a8de7105c2dc86f2963b29949388ada8de714043798b1b8b76109a379cafb0a021a043798eee96333cc43a9467189fa400c3388476956339d468280db18a5293e0528a928de7130c3798a4f15623d5455e4b17a4e223aa379c41d0de51d0e3a1901314092c5620d869a934b1b2478c870d1349294655687b114a12c3658688ee96230d641e24ae380863ff2570cae111d523b67a18f2115c623b493888be961f3d5447b4b0d91823d5447d46f3a5fe121c52d886f15b5047608e86f2961710cc2e04b07853a455a455cfb11155085632581d5042922ce6de847b1dda098c7c28e38850722cc141888491670a2414388b29607139c98040d7999e31c406b8d1c95ff08848bc45a58b4a4b4240cc81912a12bf65248aa50c0a2a6257dc31b0b5616d432186f515ef177c8f74af381aa22ba577c49f21a92b8e45e901311d52b8647b8605117909fe10b827e8b8317043d94ac980da11ea3d5c55506d508e60028238888b462c3d584451d652ad61fa809a82730c5c09c4a9da18e43642294a8f82ba12e250ecc5923021074505cc731a3e035c66849f389fa031c4f9858c8c0310cc30049f3886a448a4d6c1d503ed25663848a2e9033181449642838506221a3ebc30925bd1ba617f849785b64772155c13b014f247c2db8ab50dd223c448f85b9143a1f5c15580a7092e47fc40c89448faf2a3c49c89ad15391ba6478891f0dd216e450e80af04ce2ad450587d6892f27844d68910814f2b244ac89f3014e104424b46f18de21c3a55ac13d0dd32b7c48f85b70dd12a8620b87ca8f0b0b543c247b38b5e0532374c6e90f660d0c47847b38dd2247c4788ab70f662ad492f81408f67247c3d9866f15411ece56487b325da27ca55bc5b9123d1bc67a189ee8dd3247c55b85b7151d079637482d105ee07440f286f0956f23c426187990ea61cbc55b4a2581d6289255bc0a521352ace1698f34944b0444005c6b70015285617d84c31e19161e16885868ffb1ff45ee49a585ae3cc48e5499d8eba17f48d9499b9e6210624c8c2db024d247e40f8ae290d70b5440448699e861d4c3cc481f956604fc40f486590363f7a40fcab311e2207c1338a9b05ae04f415583250e1a3c644ce481f956623c44d288690f66207c3868f190f0604f450588651336211448f486991e20b5c09e886b02a2264490688689323264451249a5934a2a7450a8ab3027a035449c49a5956605444788a15134a2a3a559cadf156623c255ad19b13e52ace260882d0f312abe7988326902b166440a91c28f670bec3d94aa191e202bc50e8cb4950319dc8c24a3f898228fa519ca33004529f63cc86c78d8e4232529c4c10a0e3d943a74a4d94660d023f1c41d23311f563f187d4941702fc5054a3f94661e62430c8610b9d28ce3a98f430b9d287605280a313c11a6e273869b0fa926b620880bf1079269606084111347029442d499d92aa0be48fa8954933747d44ac499989de3c9a4cbc64d1f510aae17d82f912b100c6155803081e70aac079400b8556002a341c2ab0d051a36155868c88970aac2254991a3ba247a434c869128923d61ac845890d70be417b891e90cb25747d88a3290b73c245c4485392ba210688a80e0907b3d1c4ae4831878216048fc48238a2e3b2240fc7430dce28ca3e8c1d5062e046c32584ff0c1e175489382cd1eb217f43ae863c8f670bdc51947af85ee07448668bb88f3f1d4c3ad8f3126dd1e4e30d8e7a8d473e8c351473588161002384c4170925036606c879284b30b840e8825883fb0c1c3239209017a074478b862303f9164617d82d324dd102695d875287f3103c2e5934286770b8c9a4433995c20c920b7c16f224a214219bc1d5062249dc7d1818d0a790cd633d829b24c90bbe33d8140808b0a6c02242ab855616441fc831b05de0cdc19c8fb706761eba155c2ab05de1ecc42984e1090a20c4204883d0fa20d4c19a88648e0b1604420433587f2164419a83370cde02cc75d85d11081102617787091046103c38287ae855716441fc831b0e120bbc26183370672216c28287510556102440f8fb70f3e0cee05a87348557216c16a82ef09860cec19c82ab21551cd620b873490b7138c17747d185c6191417784c306760ce438392948b2316443e847098b221c22155c2ab1f3121362ac836287f30fe443545918f5e0bbc26184170b211c2609d87d087f31c2417784e509860cec19c91af0ea6141c364878702760fe43e8470985de130c19d8339235e1d4c38487990f3d1c26177833b067246bc387870890833df40368b6085df0bbc42d446f85d219cc32c440989d20cec19b83391ee61cf45b0846f016a188c8f88408906f10cc91a45bf8b7e1734321482b885a13fc23c481d8c66183a40ac0872522) (ReplayFast.packedGroup 6 0x2b62dd812d0026201c17380ad0cee058c2cd90c50452130c20b8169140a28a44bd8a3c82d31a6c58f41638076058c0ba81891f0a44fc23d84ad0c5a05a43ae41758bd2072a056c12d085a004c40380ad0cee19ec0b1859b039643147bb83c7081644fc23d8993093a137c3118ff308ae03c426185070ea21d4c3c18f4303f61a6c0ba41fba6e2124a0f7cf1715a502b62808427100e004c01d8c270bd202b2096c5ed0259075e219868682eb2f7451e40ad9036072c056852b1f1102b619682e7257205d48628fe3015a07bc00e92e0825b16ec09641618fe211ea096c013065a201c173812d02c207ec01e808b25623f8c0eb89970bb6256423d45db9f0a44a413d41fb8bd207d40ba4161825a004c40d813b013a19ec5628677065a201c173816100e600f4045811325623f8c01d90fd033200740eb8407059a403c20b887b0ea61d547a186ab01c207ec23d87a325b907ee0cc808b225241bc2ed81fb1166283a0b0c12d100e206c0cc811902c21abc81d412d802619ec5628677100e309c09d808b010e0d9409684171cde21ec3a98f430bb611ec31689598c6a14f22edc08b1f0a2562096cc270116021c1b28083158a066420b8e6f10f61d4c7a1895908f6251c2ed843f15b204b42e7869b14452566041808b1f1a1b649839257163a10fc4ac4afb893e1274577912908ed1a1e316868695e7178c0e5451d8a3a115a522cde71c2a068473b4927817e03044934a13a59e3eda4f9d3391c951f7670e8e83034237ba3ecc64d0b811f2e3e587dd0fb110fe4f9843f0882044c6b449f39d82044c2218d5e933737944cd81ab033a38ea4cdcea70342388a4bac1d505ce45221aac355078124be06888ed8276004a473c4b3083d20763648f191e863c843a89388900f0cc400945db82be48ec7a041999eee066423d459f8be2167c2ed47cb8fba30f22ffd2c10b81107e25885ff0599101e2cc92d48647169c321814d0ba21f220adc3ab073e3172040c3cb018a2dd2009c50102b60c8c04084070026234420f815b06461d3446b849b8986138c4168022880f0c8c0ad8501010214040a08323085a056c175811b09fa126c2038323802623542dd8013082e130c20f83230a1616e455384e50a0e1d4c312d28f15490c8e00983230c491bce17186f28f570314581474b8bda464c29e474389fa04e2312c4c30f321d443a98f430e5e18943848aa68de71e1c9c5878c8c4b284c0918a108b571364312450b89f6461226ec40f11b50a9e082920683b321f457988f882d307640a640138b7614040a0815b264e13f4153842d020a407c23b858102d20c5c09c8fb7001e003480387590026046422c8975046e1fba0b4c501028213f4153842d08ee407c0ad810505d60c8c2dc8681069a41b40b484fd203e10b423b85810ce244a41148fb702324a9c15c930904a50a9e280814102b64c9c27e8fb905d60a9c0ea85b5062e04e42dc8fa3020214e430b8afb1eb227a440b845b126211ea191c5010a150a9e28081410646130c153840b09ba16ac311915f0a1623e22d5c40b1732130c3e588f889bb17b4153c3230986056c20f86f3160e0a9c26e86230b56457c47c44dd88f641b43a1827b09b91d0e14984dd8b56370471e8ef704c62332153c5011f720504325879b054e02cc5cc929d0f5613742e685a50c8640f42cb83c08de7107c1918e7926563bba2dfc40f11d116be2c08575078d16ae20788e48a172bec0a0441f8a02050457d85b90d010c8e0ad85010646107c040c0810281107e280814102b60c8c21682eb023613f420f849b83aa16d418b8fa30a72082429e85830b0a11d220fc323080f056c2dc842d0a0204148018993069a41b457d8681080e05a60b4821705262e3a0b4c58105d618e495385310436094c22c85db02d2437c1d685f0880f400c2c08501084e105c3388f8d2252206c50540818b5e10b408290031efe413c0408992869b46fc0459128864714040a084c302b60bac280811b0f321d4c7a1933d013a0c8c0ea83171f4616ec2da85b9135a16ac01f84dd000a05a44f9432385aa130c3cc875b0d32056c19182d509861e643ad86990286105c9a48a3c8647107c0a1832505ea283a153c4fd063619bc33485bf0165056e0ad88d50a0205042dc82a7064610b40ad84c30de6101c3a887530eb63dcc7a186990a1620e459080f1016a481c403836d087a0d34473443d89c60f2c2078402880f138c011834d0b76239a1a6c34d11c90c8e0ad82a706462c5c27184c30046170c4724323961e23aa153c8bd02b71bcc19182a702b6130c16d87990ea63d0c9b8812701e2481c5274323854e056c26187990ea63d0c9388a98854f056c52441238986138c5c280a50796048c153843d0e95056e20b850102821bcc26187990ea21d4c3c18f4313de142c0788323085a481c203815b15a1101e26187990eb61a643a98f4313de0c8c379850b01e2481c52b8839093629ca191c4c30f321d4c7a189ef0eb61a641919271080e1d0c2e18ac28e873d0c9388ad913362b6a203c4c30f321d6c34c88390ea63d0c93887511ee6138c27e879b016a101c53c4323864616e42618a6306762992191c4c30f321d4c7a186f3064627bc2db8a568647130c3cc87531e86142c078875b0d323c8419144078c66101c55d432389fa296c531874306462074522432385aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264a58fc2f105992c7658e81a1035a310258ece43033e31e20adcb1d02b6294258ec399074a0e9c630499798de4c4c1c98c6493274dac6364975809a0d9a0f2c91303ca24aa15dc115259a1ee213ac2bb05820a6413a48ed8c764a9c2c0899290530ac4414421d843a453241bc66f0b4e260c4ba4495885a08ea0f2c157120d04867a19365024212540f2460b8c1620da0f3c31d163e29720e8c1d10afe41ac0f342b985720b0410d803e8c87009428d84c6848b169c33788ed048a1bd43218609263d25d62d381530b622c7425147ad92ea3ec23aac66f0f5a1d52376c66f0dda3ffc318899686730b5417c83388f0b13343c245798af20f1258fd2e3135d03f607e8101004923b621688ec963b152485141498292052c38141b1885606c258dc4d108ad0cde17583368f830b8c3e045438a862f0258bc54917812b4e0ab8c9a87ff0ffc6534ac58c16128a520ca4106f1085641a82148df302a437c90189577458480c4ab7899a4cf255ac5171d4d294e23b847b08663fa48954a519d7e3ba41d08c6e94831d84511c57d1f0a082a4f9c3c90aee0f0a1eace63196a0f5473a41f183e21d5a018c0eb0061267626092d88ddb19bc2d386ed1307147c4c149978c56128a4c1c5d100e925e60ed802492eb3c6c347486785ce30fa3c8d02f26310a8e1518b848d37103c34d421583aa0b9c187864b0baa19dc3c888670cce267410a47ef83b621ea3d0c2eb03aa1e843f7495985820acc1274935a0322272497d1ab0049249e5e2893491db13648da4789884e17c2330c4290e0d0b4e16982d111310fa61838f190f06257405a878907d2171c22d92bd0cc122ce20d8a528ba7174c89c487b86223f52403c5d3100d20fe17d8962906b13ec54048258cee3eca409cf4b1135008e2718f670045041e30a81072401201e2c985f08b1702942c547e9814a02a445344c789b2131a3ecc4e30045049e20b81268b97249c2e543f9897e0fe219fc6451025008e25f802286470cc419f42458cde0c8a11cc24504711d1e1d887468cfb0c244c1402d805a19f2369c013156d15167e886d286a315141a847ab85c64e4237fc1ab0dfd1ea618b88348abf154c2af4547806e151a3d1c1ab22191d76062918e8eab19bc2d386ed03a6127c2d884a30c8648d22dfc4170b7d1bb617681d30cb11abe17b86ac8d370c0c3d5457f85ee1bb22b3c1e113b10cee1ac805083b3130419d4127881e2342010c2db2001005e9a081268027004c17381d9004204ec02292a50fae159c2bf80168acf0c2c0ea85671f0e003440d8974804316ec01080130cf64c740ec867702764d7c18581d511f21a6c28387511f2221f234dc7392502213a0fdc4fb157618cc0fd40ad8116166c05645cb91620314440432d8b96220a0ecc0130276008419681d88d1b031445746878a5a2242196c0130cee13ec1968ba88cd33ec4457450b9106225406a88708347068c72b417582ea3792249cd6d034a351a0dac62d259100862dd8493002600840da805311da159c285830b03aa0b9c1f487d708b611ec228903f126115fe2bf806d25ca3f7c4ba457f85ce1f5c022830b03aa11ec2288f9b0cd1005e18581d505ce1e241f4857f0fb201143eb8f8708b611ec00b8669a5ba3e941664567a5ca21940228974892706d4009802105ce4a9223ac2e7022e30fa222ccfd01b6313221ec0bf1a09107e117844314810fd60d28566836b105c0098021036a45c409d80d11a0a02fc58f43739fe246b20b4c16908f5084e06080bf124506d6009802105ce1f5c1b981b5042611ec2be853c86e7004c010832d89f60c3c33485d1040b18a429e41b59ea615ec81041759c26068473840bb8612265a05bc0bb016e1a32010c5bb004102b614f81ca8043004c056830b03aa0b9c0298021052e265c0ba853c8043004c17380ad00a601140ea830b083e04ec34d832d016a19ec2ef85e90bda130c010806b10ca4b947cd8f9303ee20944ba87b5036a2eb496e8373082e0f1c1b684e30a0e1d441028f91107e2c0a1b9c4c303aa105c5f78f8d088a0dcc25c84df0a0e1d4c7a1928f14a10dce24e8474865b004c05685df0f1105d60c68174840b4c2c3cc87511ee610f44a441fb840a09ea056c1fb015902c697a80b08477192c3f441a9885a1ea2056c92f015903be1b9857508f502b620b85bb002602b40d48331065a124c343811305ce03bc2f481f5037903be04280890ef21abc07781f7000a451c3da8fa304761a443a5809b26a243ea077c2c101de0fd2343ce4b0d0e17a47384493882e004c056813b09251abe0428089095e10d455a87588aa313ec55d443f88662d1a0d4c1a903f7004c33b813b0816130c0fd8b1e8353004c33d85e9082e16ec05681a9002604ec34d83310aa206f46e8847b0226130c7af8e6f0ab621ec3a98f2120b2451421f8ad88d3719dc00941a98a022c6c0d441fb8fca07ea0d4c013066202b409d8551082e06a47254551882e124a0d4c9f30d0e39c42bc859d0aa237940d48c4a8d0f06bc6254493898625e434d890883f7258c34d8a3c815b004c62180ac82eb18d413d4169886618e2096c15f0eae3d02056c5bb015a04b44038169011610b4043811302ea12740df41758bb644fa0b4c0ad025a004c4038677085a022c043808302260664203836708aa11642ad8aef0b024a9a0b1c069227d) (ReplayFast.packedGroup 6 0x19241768165042e0a4c8b381ff1fde076c0c680fd03a5095654b8bc514cd059609d83010d2e029c31d84e104aa130c49a81650a0a105c5a1416582760c0434b863b04aa24d426180a709c2141c0b28b4284ab0a7418b861304aa3f845e785b114620b0401f41658a020c042db80af1cde0a741768649084e022c2cd816524f91a5e14e84fd264e04e4080808702310c0609d85b70d2e0c024e6c4e1082e130c8d28b4092ab029c2708935098614143a8875316861e0c7a1841b12aa2f148cf89cc860316dc09d8301014e13845a6893509860414309850708b21d4c3ad8fcf1e861a64910914326312d36180813b014e14245a5874d0bda39ba5a5c7531e861d443c184c312aa2f14535884313a12d0e3a8878311f22d065e288cc93bf25545e2891892d31d4c7a187510f06277c8cf896e926b029c2808ae525ee120417d84c3216a3c344f547e996822b9497b84c3108625ba180c13b0b6e0c0434bc5bf024e0bec20b8b4286030c040578f0519510ece49a88d08603130c99383171f6e032406380fd016a13f4176813b0a02102c21383b30eb204644b487e915de188c34b88cd060223e234bc2ed0fd20a0420586968fd317b432c469789862bbc3118b4b22be1a5c3f48ad09697130c3cc87531e864c624b4c28105da192409d8317023608dc12182cd04021bdc26188910f321d4c3ad8f430d32467c19389689683142459dc7531e8625bc8cf889095af370477b84671ddd2b1e6d08e7f08ce3a2a48cc9d12336233220ec5050ea23c64183914f1742257487a846b08392206440918d12312a2e7e7930c90f7116c93f86638b0611ea2b9c3190cc618a42b9424d842e21ec002824c946326542c64a2f87223b6a222c4451cdd15ce17e9214840f082c103857305f925e64bc8f86941f36f42368ed0940b0b045a082fc93bf221c5e2889483a70c5c08d902d03a6093a348c501082e41f444541658192031c18b811b039a072c10081650d210ece07783b302d305a423b4955967623e24a2c1db20ad24e6216924092232b748028a7a83c319cc3a640cb8da607840658859054a247c14d82e50b6e23c42618c3f26c224449278b150d922a2c4f0491192221ab44a246af9e9623da2e5cf4b0d5a21fa0f0c85903c2032c15286af0606130c06a85cb1606203e20b88f88d5f0a6c34541e190b20a940f0469ba33a13944b141e1802621f40f08914867321fc8cd891681970ce442c82a501961a6c25f86af0936255a357c80f0b72244234dc33910b2032c15284bf1271032e19c80cb158d18964b28f4b123112fe25f869a86731abc312833910b1207600988d71e962272357c0cb054a216440e86af12aa252c98582f7141d25563aa894907f2258a40ec2a51279121e171881c8197032c05342a795b6121c55f40cb90b225543128a050da6130c065842d09ae041415384570c0603147d893030d923c642098f210e1a2b5c2bf89de81973ec416a84e70d923c647a18f210e1a1d442bf89fb019636644f54a058da61d5406a8fb11e321c342bf89fc8c4b255442c862501aa2a9a312c95510b21d547d886250d91255642c82a512aa281449e801325f21c54385887d10aa2582502c93d09861d540098a0514431c2443e4a0f881e138c9aa4a0591023c3c48c45678606159a4ddc4c30ebb0c0c3ae48b3922a203c4a4485980ba2812400c41723311b6e20b85068d47040408c441d87fa42aa02ec05d0d460a94491829b05ca22bc36d8a2f083a26ec36984e70982200432f85071442102c20d84011451107645784e711664664514840b083a100451046db85360b9442c86d30902139c36d88018ea21d4c78c8bd52282085c507405d854a248c50c80d9115d00c602e803102491a8e1528801124628ec35187e70b6e22bc5178a29090228c43698755137628f416f830723b91a8e261867b09ce0b9428287510ea63c647a188af0d461f5c3699141141d20061528801124628ec5a58a31090228bc5a28349147a40145074b4b943216ac51784bd272622ba400c2a51246200450c456789ce14da152c567054a04ec50c485990b222ba295c52b24d11f860e287e11e3d22de20b88b696931c1484a91ee8acf04ec2b34a3f8ea646ea2b3c2a50ace16e446a8aa5147e16ec549456782760a942b34b458cde1d322b3c56711a92d060b3932095372a6c2428a8c967f0dbc3dd849925e526fe8ce89d8933b12048ce47a58c4e2332356c41b2331178621084008aa3120452d401f87e6007a148c5ed0bc109fe18d82290aa21e94319827f05223822152c2a5140a0a9445782a50d5a267426187990ea63d0c4f785c31451267618e8501133a19bc5a0499d882e26fa42cd19b13751ab61528a3b10aa1d4c790899c8d47467c4dd42a58d5a1a8c45e82a50e12171c532866f01651ab635182f70d5a298a351c859167e16e418e8b4505da046c280831b0b4e1d5433780b30d462e625a2c8a30b2223e25a1cf050f0a23925a0cb9901660c6c176811b0b4e1d54351c5d10d4647dc9364b3f90b22cf635788f696772b6c5da89fc9673467c4fd4b3389c246624dfc4c305aa4d248cd89be83d707ac0a149bda33626f24ffc9ff233e23ea598c2fb0d59216616a8858965f130c3cc4b278cee17545d24b258c6218ac1204b218aa63fca0d3c1a719cd2c7658e8c351c1a069c6ed499382b6)) (q (ReplayFast.packedGroup 6 0x22440b980f110d20caa0ecc501005a3e7c08c80f1020a06f400d82cb0592093430187f11a0648e40b941bd842e459c0de80fc83a719dc93241bd823e1fba0b6c501005a0502083c311042e006c8b38fef031a205c85382ad0bea00140be8610807f00b4280868b028100b6016813b0a0249b492f802d02da47ec08b80c701fa00fc13f86ef010e01043ab9272807f00b40b691fb018e03f40b28117007e26ac04392050b1a0d5c8578f710c7a2564893403f805a05b48fd80c701fa059408b803f240a443c12887570bea01c6893863c807f04ec05384e1005a05b48fd80c701fa14040b28317022e192c08d82171fde00fc315863104020b3c038899514621d6402081070a9216742d484c3084e074c0de840f0c81074e3488af902e506de3a98f431e42194c0c7cb3911ed05ce4b8919b112501c6994807104a105b6016925f005a2d840c7829d027600b40b28173062e031c064921701fa05b44ca858d03a606dc49c842d015e0cec33841b7850213fc9028705036e1f34843900911e906de0538b11036e4c4424284c31536237c3b489dc836f2c4428084c30d2206dc242834f26260d7c21341d3848621420b6c0c9018e03f40c7829d005a05940b9864b03a61bbc314862f02da07743f881d883bb00b4325818f03a61bbc09d81650c5218bc0b684c30192031c07e829d242e0a040b981dd1f1a081c9888e7910ba4bfa103c1b7069e18bc92a92730ae6156498641dd82ca18bc92a91b1015e01441ad857282db0c5c08d823d046a05b430841d3805a495406480c701fa063c14e816502e648147b881d3210e17bc8d08a8b24e5074e016816502e648147b8818f0192031c07e829d03a60766986927283a704ec0168165014e13840c78705053a0a047e7834f078a074c20b88de83a7130c283875b0d320c9c54641b7911626243b4896a831f00b45b080c7019203f408c4173842e0a4c8b38b610232031c07e416589fe183a01fc2170f9d00b601f802d042e4b5c1498be1056e0acc0898fef031a1c7c0b282510082443c377904282cb044c10b82931fde063438f8317023617d482488790dde074c80380430ab601c62a9905e805b00fc10b82931fde063496b871f02ca04ec2808681031e04647bc8637209204140808523126a05cc7568c771b923bfc705802d07060da4873403f80e2059401f813b036e022c04386ef014e140421386810c762b5c20b932a836f01c414e816502761404340818f036e041434b41b7a37a01c20c7c6a30ddd01c60b2813b0a021a0401f81b7022e0454038818f014e18ec0ec899508b2077409c84a7093a115a0eec501001a0d64213837b15ae4e3c20b84dc831f059405783171f6e1bbc0c7805103ba10b41ac867083bb1bbc0578165031e014497e86ef015e059409d83171f6e063c02880c903ba081c20b88e50d5e228a103c165027614043408e7483bb1404340840b07720eb459d847b206614b20c7c31702361d9c0b681dd0b8901c60db8115022e0a0401f813b062e046c11b8243047e40b410386ef0422265430a860d146204e40a684a7093a12ac3dc82cd06ce076c012818f06ee01c2103c6030276059405785010d02130c007800d00a20f442ac8207014e18ec1088359084e0dec56b938f0b7e049c2078aad05f61f4a108c0a712aa0842103c11b09fa1bac476901e836f04ec0db82070dde07640829246842324d45a58508840f04041288041023106de0b2813b0a021a0401f82070dde06dc08281130492255449a93770fd106de01f82070dde059409d85010d020c5c15381b7126a18543068a3102e614e43ab82110232474c93f42a7840e1bbc09d80a709c6130c18b840b0a0e2d2c30a860d146205cc15342078c06059409d85010d0200fc18b8101040e029c31d84e306020464044850315ad0c060b2813b0a021a04261840b084e141c4b48b4b06b20c02103c4fd1f6e074c338842d260e2d020dbc0a71dde27342df404794f62f1456e403f808e0a7409d83170af227a4377863b03b226547f092211462059c0db803f004a020c0c281ca836f06dc10346efa64e1d0a01fc1db007d0d5e4ca8025010646fa153c757007d011e2bc813b008e0a9c0ecc4e3014e130c5a1404783b215e40b2813b0a021a0418b8fb7264e1d0c49c8ac7022e011c73f84171cf1011e18b8fb7264e1d0c0b289390192102c09d85010d020d5c4f981970e3a39fc993874302ca04ec2808681008e3a2499387430202354c22188ea808f4b1402386ee8e3b105c44841d98af20764153c995020a1d2482784a70271076609d84c303b2029c27189df0a0d07660b28579027614043408225264e1d0c080871d1cfe39e415392ff142a07644fd471d87060d5c5a684211dea37046b58ec320961c747ec4b4d88423bba59dc4c31676141c3cc84e511f12b1e080811903a6315c128457982ca04ec2808681158e24e431d85788a071a4405385010d022d34242850315362afc9158abc969b3ab420b8919050e2352563c1650276130c4a39307158e029c2718b43926a14144efc7510ea61e0c7a189de958f0c5c08d84fd1f6e4c9c3a18101168208dc11f8479096210cc2a986108af32b1c0534301860202240d1845b0af125a626189690a0d24e64ca89390e852d060e9900702d11a5e49a8e7e8603003404481970345074e044811882cb) (ReplayFast.packedGroup 6 0x3d0c938919d138d02c647891bb0ea63d0c01692711179007e09d801f0162032c1a1919b13a9032e8cd89ec816323ac00fc4bd003e02c49388f430ea604ec3cc88d4816300b409d88b523362702055c13b005a029c45a899d1381007e00f84bd005a02ac7a187530f3223e200fc2fb0f860bec27284bd061a139425e802d113205cc058850705f6139432382d5097a1ef4192843b0e1a1c1c3c1801e81630bec3fb40aba4e223045da89ca80bb105c437403f978a3c4441c4031a21e0942016c05d006200fc112802d01960a9405589611e962524270814a80bb130c01f861300620894082802d01960a9402e80b1090a11644a1835311661f9c49e40b1815600fc1128349006200b406584e1054a017428287510eb61e0c34c8927016215fc5a289408157089401880aa8163089401682a5006200fc1a480cb09c214143a88783124e1d4c7a181e1110100c62618225005a032c080805d007e041c112802d019602c4242810100ba0c0c01f81050872138409189fb05c600c47964107860610e4270810705be23dc01886548247228c4ee8603162a43c44f24101844a00b402e8303007e032c3098349020202c42428123026215fc0e8870d02aa3c649109141050229bc785907314e504c61a4845d153629ac83987912281048e112802d019600fc1a489d1200a2d144fe41018fce00fa058c225005a26ec02e403f844a00b406584e108ba0a9401f932f02660894055c02d054a245201fc0ab0986089401680cb08ba017401f821705260404083816b16561d4c3ad8f430d324d3c2bf80f111aa0b940584107852a4322080c4c3024502ae112802d0196138422e82a501564cbc0998914815704043768225005a032c22e805d0156041c49a856711a902ae112802d00ba032c26181010dda048c1498217061202aa091c45d03b24bec4514101844a00b4065845d054a04049978b2b0ea21d4c7a1872f0b6e4cb48cf890f02462432083c4c3046e4bea080c225005a0174065803f898600fc22e8501233642d43ae40ab85be117428080ab15ca07f485a40ab89862cac97d8751097623e201fc30308ba076497d81ed021a226a016c101026202ac01f802d037a247c27081070b9625240a5c133029312144b085e1128504ce8ce887c826300fc2d5842d0156041401681070262413c301821110f904c6055802d0262074c49e4131820e00fc2d580ab005a04c42728625129904c62e58948820f02ac08340318eea1dfc78c86c302623c643228133029200c2055c02d0a023e9c01685010282130c0a5823d09ce141c0c782e1252a074c11a829d007e0414055880e831f06f40e786bd031d073e0e98235053a00fc0de81050156466c47d414b847a08d40de87510ea63c647a18f21039e247c8a0814b14d608d414e81bd007e04140e980ab047e08d414e81bd007e041417281d3015627fc9b3860326ea467c46741cf8ea63d0c3a8823d046a0a740de803f020a00b4280814103a602ac0e7823f898227fa0e7c03f085a1d4c7908f430ea208d414e81bd020a074c05589ff0e9e4d9c301904f233e23a2055c30b05ca1e0c78c8f910156061c0e7423d846a052c103c207114507764ed889d0b9e274a0e7ca050c1a25620c2c93712ca2f144ab403f837a00fa0a5c311047d041e0168914807f00fc08388a2807f00fc0a5417389ca05b617d8536807f130c01f82df09ce14143a98f431e4205b447e93670c064d3c0788751020e05cc46a829d0616074c4ac8f9111f105b608388f6807f00fc0a5c107005a21f201fc10711ee041c4758f4b0296139c08386f3090e05b41858e79007e05ac47c88e50156022c2cd932722e625748d881850b8e02d4497414b820e23dc261810703ba191411282df09ce08f417c825f1e3204c409980b50446073c381814b1e8a00c211ec1d311a507760ee84e70f561e520eec8d503a70b9414d81d2820f090c2618107233608f4185823f03b9090e016919b122908fe0c186b083b307644f8423d81b2276211bc0d925ed08d601f81bd85da00b419a8faa807f041c47b803f020a040408388d50536491c301802d037a21f427384c326ce1dfc385850708163d2c20988e50802237a0dec107114500fe0838173020200fc016887d1cf223540448085037a05ac99388f7119a0bfc18584e711d6121c09980b512f108461308338820f041c0b681bd2336081e26181dd94fa27420ecc48113d506f614d82e503b200fa083c101007e01cc016893d12c22454172829b061609847838603016a044c0838959250505ce0b984c3037a139c2828753251e23da0dec02d10fa05ce0b984e7020200fc4df81bd0986139c3638504837b0c2c14d82e509ce130c2828751233a274410b84bb22ba27f432581bc82e7040401681731279076610b8be082e724548ce869b09be2a020b5c5012169040618e816c807f00fc14d816c81fb105c05f8b02807f00fc280802d1f3e03f4932814081fb1404177403f82da0c2c0ec8501005a3e7c01f926502e6046407881050202081c0ee8e170bc605ac1058947159203f2103c03f005a18ec48f820708b609b4572932f200a2462103c02d1c2e178c868816b0f96180c99784812472244207ec30b01fa1dec0ed82390646178c94341dd88b611ec4a389310a4648ca0b5c209058205aa0cbc45b0cc6065a0b9c1190986))) (q (q (ReplayFast.packedGroup 6 0x8e00b919b10f9008601189eb0046032c01180ab0b6e139c25e802111463c144f281290203106c8ca40cb805a271c7aa89fa8157008c00b8873005a242c25e81008047466c475919b004600b40558f55117902ae58788be8047032c2738801015616dc47280232259032e8cd80170b6e12f406540ab802e00b405588bd09ce16dc01686ad14ad02ae01680ab10e9065620491ba82e73e4485641558aa618620a9c45b0bb104e6272813882971b948dd413985f60652099c2af22f504c600b8faa8207139c074c41b0295032e271884f232a4cb2055c02d2336242a036c3070c8e130c1c0850716061d443a983fd0cc21f02028c303018a104c5814021805a271a00fcc8b0462333200bc13b0042032c18d84ff0c96007c08d802d002e1e6c3fc842d08ee284c94e882b00da1edc96e80cf0476025c26c8b1e802f00840818051002e049c20b8b3d115d005e08182ab00a2130c2708021054a141c00b87531e861ec48c689e4802f138426185070eb61a643a98f4311ca0ecc055858b002d01c62338d9480a3040c06584ff0c96007c08d84d90b4e19bc0598b990b6217442fd85a516c1008608180cb09fe007c01681310042130c09980c70192146c038812700a21fe421684770ce203a408c808b0762116430184170e720a0c797865281d3049c14084170e721c4417a8813118d01c606584ff0266032400f80c70a3604c4028842d08ee19c407483b108b2180c03840e980a204cc00f842d0ce2032c27f84770c1e18bc3fc80c9018e146c0988439005a0464150819b00e2180c22c8f7b10920d646f2802501d2151c6a6407189860ca4261802d004206da028c0cb0266007c063802d00a201c40458759229a0874160927280e303245a480c70a36046403891a1078e0d642cd8025043a0a82038d25509fe183c2f78b11004a453410e8221058201c2028c0cb0baa13fc30781330192007c063851b020604c401682f10636014408b8139240a1f3c1608271041104e67f9932308b1014608180cb09fe183c09980c9003e031c28d8131005a0bc4057831b0c96046c08c8139043a18c4315826b0b1a18441b0845925d2014209cd20b240a1712099cb61019504c692f80ca820704ec00f80cb020605cc3cd410381960c6c325811b005a16dc178810302622d849678b2524164b7461d41318196040c016801f09fe49545b080c70192146c13b812389ae115c22c843106be04e2081c0cb15ee2e62065c13b003e048c05384fd203e032c09881030266105c261862309ca141c8af87531e8646640ee41338196007c09180a7020600b427e901f0c4604c40998739024e0bec9a68787081e22e479886068267032c00f8123014e040c27e901f0c4604c4261915f103a2342081c01f0246029c0658103003e136409180a7085a13f423b901f0b02188c065813109ca00b426181331f6e08a40aa82f3254e049c32e845705a60cbc3c3413389fa407c08d842d08ee1364324903d0b0219c4036809907a2146c29884c70c72087401240cb8276007c09184d7023600b428080a709fa10b423b901f02a61a0406581731f6e08a415d82bf11da3d5c794937922520f841ee8a1c8197007c09180a701960a9427e901f0c4604c427284c302e63edc114815505e623b432e8f290f1e23542c3813282e7032c21684fd08ee135c338806d019e0d4c210922482ab3edc179834a819710b427e8477062e3edc338806d018e032a0a9c42d09fa11dc80f8581023619247ab83cd02a62d1c9bc4131826216fc47c919b02a9040e27e901f085a11dc08d864909b240f40818229043a19c403680990c85040e27e901f023610b423b84d90c9240f42c080af11da18e422b84530a4614c40818367080a0f441d68099184d05562718154826304ec00f8123005a029c27e842d203e04c411486711e52136c5904131803e048c05384fd203e10b423b84d711f2046c28088ed08a23ca49bc903d0ce2105c89483e107ba282c2db86808247048c0988173031f105c20788a082e7466c09d81730262048c207802d1172234401f88c705be1384209859111b622b48f3888d051214ec3b68f270e1a1c3c1f98783235e117c9a641738262048c2df416b9072233a098c131024613840168155138e228c4bd89e482ab130c01688a713ce272c0a5c95f0a0d04c609d84e12332130c09185070ea63d0c1d99019108623a2091c123082e04ec2618131005a271c16d89fd26922762098c123082e2ccc091c8a3003e04ec091814b081604c40aa88d50802041c3ed8b190ed905562db88f68263007c01685b70261052e091813b0986210c46a41238276130c00f802d1182048c205841311c210042db88fa8247236427085070ea21d6c0918f730d32233c2bf853b062622c444a91e705324b5c0c1929711c20b0405a836f1ed20822099c413118904c620588bf080222da02ec4c300b9048e3a8875b0f061a645e2883911b1041e24288de8197146c90140b19b7e3bb42328ed6803f007c475919b13d5007e00f813b11aa466c4ec401f897a007c15292711e861c3c3a98799115e02ae2bf88a2803f02ac00f879b097a02c4065810190d249c2065c02d2336271a058c0b124e23d0c3878839064e0a040fd88cc816300b445e40ab81620aac27091bb0ea63d0c93880aa816302c4016831d014e138424091bb0ea6) (ReplayFast.packedGroup 6 0x4d7202cc05903da011c0fd8485020208840fd84e1098603a417d810712f62b3c0b986da820f239409c87d8820302ac55f8aed0bc203ce05588f9020e2bb202cc04703da02ac00881fb0026120485992f715ca2b6417d8210808f011c0f6805900ba02ac00881fb0026075459587510f060404091830b01fa3e44079412383f62cac3a8878302022f1426187531e864dc40788f2100ba14040948f311e5a1db430188c30246081a094c1fb16561d443c18101178a2a12080c1fb16561d443c18f190022004c055810101fa2a248a080f28203130c0fd8b2b0ea63d0c9b880f10eb61a6479082db09c2017428081291e5a180c0a58b850202048e82784a702460502080c0ab020220e453a414b815605ac46c412981562aa441c8a8881fb1b4c4168b2a80b3016402e831103da00440fd81d502760b6c59587531e864a3c07e812910fe25ec2dd894a81fb02ac47d85bb1095016607e84e502da03f416d805903da2a9209cc8d505f605cc47b40fd83da07ec595875b0d321d4c0558aa7155e2bb2023c0ab03da130c09c80fd09ca14143a887530f063d0c16d81fb24e20164023413983da130c07e84e50a0a1d4c7a1927105b60174008814b041e0bec09c914f02e60a242e392c71351052e02e801103aa130c27285050ea60c44094928f0276254a07ec1ed015607ec0ca8b2b105a2b72079c13b03090176079813b029607ac07e80f300ba0a9207ec0fd115d07ae07e8a18829708d407ec14b03d61c2407e41eb91aa03f40f582218b7600420f5c3f911c9041e0558651020e247c27084c114662b42080c0ab0202236207ec22101fa03cc15284c305a207aa110c0f3027608820a5c13b01e504060559333152e130c080899081e703cc0a5892283a313045198948829703cc51080f30156258a079c1ed0296074411a80f3147508d60558a3c83a307440a5c14b115d08860558aa68297035407ec0ab11f103ce26087e481b33d0c16d93710d1203ca055c0ab01b200b4175801302961f4415240d98156004426180d90b76004436984e1117a28cc52b40d981560364152925f14c5036605580fd125a036445e40fd815603f4524421182e62152074c107014e138426188d501d22a4a055c0110b7202aa107ca99002249c43698f43147d081e3d88a66829703f47d5410780260042055c0ab01fa004400980a709c20844083814b0982105c3cf8506829702ac24d88e4820f041c10882070155041e05580fd0022004c053814b05ba1304475820f09c213040834211815603f416e84c111aa2154107d2630ea5081e3cf8854820f14142838735020d02ae00880fd0026029c1128207041e23dc1088a3b02ca130c31187990ea21d4c7b9873d1e8649c43d88ad9159e02ac5b08abd016a121459f421185a2050c38a870b23761fcc56c8abd05a2050c3878f43044a130c90680ab159d083e10388f701b22582103c0fd154907ee369801083a3130c3ea40fd83a203f20f6c5b900210746016829b10cd03f609d80fd042a004207ec0d103da216433b830f00223dd40e8915301fa21d447f8193125103f618184c301fa22f20f6c0d10cee004423a84e30b76130c0f68ce31562027420585070ea63d0c4c841ed90fa22bc25f88e483c302944e941dd817e210484641d99e1226420e9c3ef20ad008e5c0862b004609020e8c2e70fad073e2cb842106a906f620b87388197218c0ab82a9019506de158827880eb169c2d8807483231c145cc418fa2fe175c37a417385b61d4c38b875a8263085c156412989ca130c0b9410385a21dda065c2df0df102b6278878a802f12a400b406d89a22082028c2e90321008e294898280432164501401789421502008c023002e130c008802100a201b42738a33114501b6016890b019621ca028c02d122e229408189c88043008c02889e48023008426c80510262008c016806d002202b44f089c311e2032e4af87d8815b04c401084d900da19cc2378609061e032c0288023005a04a441b84a30ba2164c3338583015a45a40c784e70986141c3a88f190fba45044b341298262008426c806d0ce611bc304830f00a2140421384a30ba2199c2ba85f080db032c011806c8197014400b8023005a242c48682db0fb21d4c7a18b852659014606585b709860084011802d00a22cbc3a98f431e4202ac8a289c881574dc407880ab0aa643c2028c05100462772065c5b700a2008401188a50bc2227a028c021002e008c02885b7123e245403687f9040d01b626188a30fca27f2028c65f0ea63c843a8873d1ee63c642618131002e008c2db891500a23f2424284e1114a432405f836f0cee26f43dd8b81093214ca028c48509ce130c4fd8645083a27f2011c02300a2139c2618f0526ca3d0c3a98507082e3e744724051804201442db8421080201b2055d0f1240610bc30c406da33623da028c0512336237a028c0230986139c01081310fc602ac328806d0196104c028829f0a0e22bc5938751106a060c78c891f22822462065c677005a22f4448815700a222bc41a8a41123e45a41b78e0480db3d2c27387e311ca23e426b806c8157008c27387e3019602ac47b40cb8046139c3f188f70046139c3f18131005a19ec2db9169015e22f44488f0515a502ae098829f004200b428082e90cf616dc26c86590c12128c2ca820f0abe1e22036c41300d9)) (q (ReplayFast.packedGroup 6 0x2bf417c827722a249c213bc35504ee09e457e8ad9049226944084249849209e609f835484930d541248277827a2062124ca6315fa0b5c79a88bc831718b410f901f03150146197812300a20c342dc812682e30b6c16a82a4824f02ac12482790696049c18b80af02ca09dc3b590bd222e05c460d427784e20a0c90d827684f302ac165827705560a0c09d86e904f10b2e0558165015e45a4124876b06020aa416f813b1e760b2a124c0ab04aa08dc182824904c204ec374824c862f0aa418282aa861b16dc19742f590220932093c12705b60a92028c32f0b6e0142137c0bf01820cda028c123065e09bc0a0829f00a216e4057816505a3034463f80c1041909be091832f027609bc072801105a20d0c176d1d906510b46194925f014a0b4418684cd082203040ec42d18de220e2137c13b002202ac18082a9054a0bd48ec420f8182083a0b2c0a505da09da090c2d101460482064c13b01ca0594091832f0192246c5a4891f0c8a1754008831706c23d6413784cf064e13a47288e491b1e1c341fd846886c3477c13542a381561ec4152429b879610441ec4285944641d213ac27505360a141518c6686b70d6c4da435f8a461e721adc9a70c0a2602192d239047d0c1600880e5099a1da217bc25f00420a2410742ed814602a419242e1840e1cda0f0c0a303c1081e1f1804d1e4907ae0f5820f060a081a0f5c2fb05ee07aa0f3c02124e20b82092c44103cd03e607c84c905d903e616a89ef024a0aa407c82ec858f16f42d642c58086409a0d6c68506ca010c08c41a7834e30a4679819f19d9069e0d38c250342308a0d3c1ad034d0a8e14d838f18e90a6e13a8285074a0e34634428587520e9c5174275932e4c4c1d583951da508d6481897301aa2632104c7eb1d41073e71481a1032905f687d82530aaa0d6a0abc2930231050e16387f4823713543df40f384d6055c0a5406b85fa0a140a54065827e019414f829b022e01ac079822080d7019414b8fbb00d503ce42380f3001a05f2035c2c7023e046c185820900d60332032c77b058e0ad4256811b061601ac0329265150219fc10485e315e6385c0a1823d049a49dc9ad41438ef22bd409f88c9046903ce42392851ec22bd2059c2c5000a092a008c07d04ea0d04072801101e6083416a81430e1a1c3c059866f02963cc419741919e860b54051911b02420a8a059c27506823ecc05380e502460044079820d241a0ca478c8f7321920ac45b08b990166064405a85c70b9a15240e78805020d09d613a834180fa0d0213ac0e500fa07b40088281028209d410682f7257d09d6188818325ae4a5c13a821f018e45b440a853886b701341b5435986f20dfc8334357877a010c1b441e7873e3d8c38c40118022079a1aac01111b90d2e0088a688693004437d434380224aaa1a0c011255d0cee008871a867300444dc43378022248219ac011146d0cbe0088ae68653004456543258022238a191c01109190c76008848886370044247430d80222832180c01114850bf60088a7e85df004454142ed80222b02172c01114ed0b860088a2c85bb004456a42d380222b7a166c01112650b2e008892a8583004449d42b18022256a156c01115210aae00889c48553004452a42a780222962152c011148d0a8e0088a5e852b004453042838022273a13fc01113ed09e6008891284ef00444f142718022275a135c01113e90986008897e84bf00444bb4255802225b2126c011120d09260088984848700444c5423f802226c211ec011136508de008899e846b00444474221802226ba108c011144d083e0088a16841b004451a420780222a8a0ffc011159907ee0088aea83db004457441eb802228e20f2c01113f100ce019878717ba188c29741d1814a2a520dec1ab034a376a0cace431c1a0674757418b8c3618020c2c2a323e905ce33a8fb282db1934327814c82d7287c7a0415b89d60bec32384cf04be3c643c190f512ba2f748b9846b0a49052e0088a5c8027191c00941499326056c0a48a51073a3b120a4c3a9267d04e66228e4b01ba328a094c01103c9049e00892da82470044479410780222ae2080c311031641148b340fda58e060c14c84070a7103ce2ea831903060a644a79099041218c40ed881505f903a60c1929881cb004454f40ab8022039203ec0110ad901761c1807c80b31e9447c404585ee2fcc864402d89da2022009c4c50ff5004602e8011005a0bac0ea81fb09c2016408d83171f4616d42dd85391eb2083403580c70b72130c0098045013a438499e81bd232901160ea82eb0f421a4c0fb401381e6004402c805d005a16ec0ea83170b72130c00980e903f6138402280ab024e141c3a88783178a09545368a4d118503ce008802d0b7616e407940e985d607fc149871f08fe32e202cc011005a01740228faa808f0cdc165928a8023011c02e801103f6138402c85b901d204ec08080fd2502154443a814903a104060238a6280b303a402c8b31008e292202cc0e90986011c08080591542292a02cc0110b8603a402380591e861d4c1a08a5680b3011c02c4101808e22f2074c0470156299202cca57149227bc45e404780b207b402380110b76017400880e903f613840809281020e04ec0e84107827621f2080cacf12f623da074c1fb098612142708011002602ac5728abf01e62bb4200928f0816) (ReplayFast.packedGroup 6 0x3b040a18eea86af074409c8ec6869f3b7475c804f1da906fe26881be869b3b2c0278ef8869732ac6468465194d019627a8065227d0d1e23284631b990d0672f8e69028639da193ce5d03e639620baca4502ea04740278e5e86470e0c2c4431d87060c8a18dc38306390c561c1837085930e0c2c741078742041a151c3a3020d09d61cf810680f301e4083426d882a041a132c40d020d08ee1ce810684730e6c083421d874e041a10cc483020d080e1cb810684030e5408341f38726041a0efc391020d074e1c7810683a30e3408341b38716041a0bbc389020d050e1c3810682730e1408341378756041a09ac3a9020d04761d28106804719dc011411b93de0a8a07fc2c90285033e0e888d6819b02fc34640c787560c6a03ac66f00e9005e25b80168167136419340a18f2e01f204dc2b70165025e2a783568127046c03e4077899e1f02037d07f26e60522032c4d109ea14bc2168f250b0211547c6800d01ed013e1cc8106806b09b423284631b3d00ce7728edd1b7211ec23380a70142247a00ecd9304da119c73640058b0a15740278fd1000a0194037807702461dbc1a1801d1eee00d41b580330b4205347be862d232100ce01984b8806b1dbc7be8035029a0f3408e802503be074a01ac1d70c5a46442fb4033885a3df200ec065009e3e141d6855d003a048c3b783430bbe146200ec005009e019403b8097003a07d4057401d80ca048c1a1855d009e1dbc0028f85075a146403b809706d600d40c1858500de05e406381db013616847be814d003a0d347f0401d83b646ac18c9133009e00743d4855d02460dac29786230cf221f40498032818f019409183430aba013c3b780051fa201dc04b836b00de009421891890971025e2c2806f07de0f7c1f589450246031c012409391aa09944664033824622fc01988c080ef1614828809321f60fac01a80970402080c0328005009e3f440d9855d0b0a01dc06784a7019a03fc0bb81f30bfd03fe10c823922f1033e1f583df000a12e421985c11ef608e408c40c79efa0d0c08e4097812643ec0328035036600140278fd10b0a15747bb80c707be033c81e809709fa42c425c8b0b02ed025e067809321f6019406390dd012e16ec01a8005009e3f447c290fb07be40f47bb83ad036616142a28f7b0cfa438c18a80ff0b0a0b6c2cf83430d0103fe30582c6819f161482840c789a6048a049c0c70892024c002804f00ca03fc066cfd100de009404c8123068612e2063c0350366161403b811881270194268812280cb00140278fd11f0a0eb401a81b30aba161403b806f0126309c063836b019a01947bb821d004a0264067904d0269033e02780c70aba0dac2c280771f0a0eb404980cf184d04d625c813701a101967e8858500de033c08c80ff089a146c2c680991efa3fdc11d834300ca0502084c06b0281033e2169050819b031c2ae804f06d6161403b8035237e3dea063c0050aba013c7e8858500ee3e141d68093184e01bc0668f7b01561dbc1a180c709723df41e683cf1f26053401280cf026a2bfc1008238818f00140278f85075a15742c28077012603347bd80ab0ede0d0c61384af018e047482840c7819a3dec027858500ee3e141d68093184e00d40d9806f004a042409a80c71efa3ddc23890e28213013c7e8858500ee3e141d68093184e01bc0128097019a3dec01a81b3023208e410180d0819b013c7c283530b0a01dc1d680350366024c09c815f019a00740848118819b161403b83ad184e01bc06680cf030609d2049c04f1fa21614037855d000a0d0404980251fca3fd41a383e10bf23df21a3c4370f650d0601a804f0b0a01dc7c283ad088a15141a38383033601bc1a0434799fe313c06d8e7086871614037886c8683163c3b18f9521d60c8a19bc2130d1a21f2193c60923c905260a483c9020d0c3e83f8358861b03540f242e986de041a14ac84505290b9e56d860514c9016602c88f085b716cc120816d1f8d0b4e2cd924c859710fc1204275827a04ec1a0425f878e09d40834259869e041a112c347020d078e055806b044a078c155422584b2089403580f284b302ac0f1806b04a9078e0f1822181e608820d4c7df07ca06a2126c0a507b5064e33a8542820f237c0838a8d049a250c0c982590b76277212cc10715662a32083c13f020d093609e81068467127c9bd421589ea187a0c9c2f915560b548ee40ad879602b20c6cb0d133203f20bdc36727320d9207ec8c311a6235c11988b481ef3cac2ac81b9088e0f341b340e9862203a205ec2e90fad02ee322825880d702ec0c98215017604ec126807d024603dc0cd806b05620bf410680bd02f60cc489d40bb81ee19dc0f680fd03aa04ec18482e7056249dc0c68053017614f2126c13b0326019411e807d0246093406a826104be0c2c0ea92811f2208fc35e85c30f6208da032c06501fb08340f6813b01aa0ac2032c2e703aa08545ce8065017603f210ac13b0562014494081ec832719dc07bc123032603dc10a820c81ef064c16d80ab05ce1f5c09d82b1029608340f692a50cda13cc14080f705a60fa435e87b105950b6e17387d705f9064e09d82e70fae064c02881ed05622184165c5bb0651064e18782e70fae07e409d8f7522a60bf40fc80d1061e3dd40c9822081932d8492f80c8850702fc09442798cf2263a13bc2790492)))) (q (q (q (ReplayFast.packedGroup 6 0x89c02b4035839e37e200ec0350039080e7cb832283ff096c6e441eb83d63af462e82011d6507ae0f5810703663b420f5cc65028631b20f3c9751fee079628f8191002a3e3209acbff026a303a0eac51702910646290835d07a104a6094849f09a2046c0a0412981da04860908ec91dde08ec63b412182423b0c10e8c628243013c0838c72823719c411440c999f633dc0278cfc818301f4268851309a60a4c0d680c1005f00bc72e8e6f04763132060c36f00f901d66a98e631cfe0cec74140218246008400880e502ca046c13681290651008600880e524460394091807d002203242dd802104d63d0c091807d01ca048488d81e7106e0cba010c2ab0042030434787af0e1e171c03a8190819303240a040db84be145c06d81d50402080c77d41d98146195a0eacc6b1dc604dc76f416f86820c9c0bb82751ccd059601f8426824f0594057813b05a1046e19481270116048c08d86c10e621334052859b007e0a6c1a28148824f03cc0088123007e01f40b88127065205bc15283cb170a029426686c103b21aac39880b5017e039c1ec8e4b19520b0403983450542206c11491a082df03cc0938329002200fc094c1d51c95049e0918411065103ce0798051017a0cba079c12300d602ac057816501e632c4892806b024602ac081c221000503ce035865101560d540b7823f01e6000a01fc103084a01ac01f8123084204a405e81268253040c212806b0246108401f807d02760594057840b03ca32c41aa816f00060a0c094883d043e07b20f2c421084a048c0b280af00fa040c01f840b224a000c141812918fe038c41e80d10d523d0c0f2867716422e020f2c1e503fd040e21284210652109408180e503ab01f4091828102e2418a081c42508420ca42128123014a109401f81230842040c0f581d5046e0c1412a41eb84e20c1415641d5884a01f4210812302060c5c05782891945040e212803f0842102c11e81d500fa048c08182ad054a083c26681d8820701f40b8812304861aac07180b504de07ac081870f1e86046c06082108207040c18f878105ed07ae5b081ea84871b04389811b02070aa4081821083ab1094091840b03aa216c2dc832e83ab10942108329084a048c03e8171170a3d0c38781d5016a088c2dc832f01ca1b9c0f6423d80fa05c4091840b046e09841218b85099a1af40ec8f19016a0bd45b0823d05f61e1201fc03f084210940918165015e17b465a421f8cee32d201fc42500d60c04212821f00a20a4401f421f81160c04029859b06260a640e581cd031214f410f87b4860310940a0423f84aa08fc3be823685fb19dc3e242e5888e4c3a164c4d106e63c92146c28d1a3502c60588a0f08ce118c6d9428d9a2a1194672428b998207cc66541af98fa09d46314153935a0abc7c0414b817e24f2087c10f1a1e345c0bb8d20821f043c68682751a31043e0a181f31a21036e63b8c7d03e631aa069cc81190609d464240c7818e32f40bb8cc2818f07cc13a8cba817b19ec05e4093958a024a03fcb170b9a0a3a02ec5b913b1016e4c38627136d00fe328801100fa039417e81ed02960bec3b8803f09de4adc32e835524d6029a02bc3011eaa0b92017c02f043a013c623402f9896041c72d402b8056312c1008e648057074410e8c488053309c0914003837630b46bc802b1bbe054c0e6800304ae096c6e7845b00b5000e0dd8c2d0056377c0a98de9035e379c09b8d7900ae000c02e869d0d42034c7ca8741063a373c22e84651ef2378a001c1bb185a00ac6ef81531bd2379c09b8d7900ae000c014802f192e378413e84651bc60eb46f2807f018e10e48fe407f80ae04dc13e8461035e1cfc3a286b30d4a1c04087807f051a0a2c06d8d0a84fb1aec18e402b837630b46f3802b026e37a410e8346805700ac0a9c5e91bdd00ae0dd8c2d022a34ec01583811bc635e402b8de902a637b4164827d00b9054e0dd8c2d022a34ec01583811bc635e402b8de7063a1cfc3a286b30d4a47340a9805c8593066c1c3415384ae066c0a9405b80b6378a13ec27d0eca0b221c0c1bb00b630b20ddcd79072206ec1d88de3077a37a42b28395071237946f3838f20b506ee6f083950722379c1cb8de303760e3c1c48de51bce416c6bc41bb87220e246f083970782378c6f285711b9e06ec1c083f719d10e5e1c883b71bd2379c089833b1a750e561c4845d07220e546f183b7076235e44188dec87130e441da8de3072a379c1c883bf1bd20ed46f185651af20c740308388872b42a46f343919bce0e446f181f31bd207441a3c3471bc90e4e27a8f56872341d41c88de51bce15dc6f48275105e37821c8cde7009e04746f086d51bd10e1e7b585d880b7379c1008de71af2119402d43858466158a02dc3851bc2016c0398de7070e0ee41c68de8870f37bc1b68de704be0e1c1c7c7271f2a0c721c6c56507170c741c4d09706290e1e18a85690bc637aa1c2c36d00e60d141e2834707850e0e174891e870315a42b88deb1c12373a1a3c5ef1bdd08263af82091d3611b4755420988ca0822019c34700650dde212827880f301e413680fa83cb40640f24347868e1f1c77e4371808605ea1b7c49f15de44a42b140e1814a02fc20880e10d4e1aa478c8f43030907a644481e911290d866608cc908ca324a1acccc708ce32421abc043037e0d921a7c34f06ae) (ReplayFast.packedGroup 6 0x3e34094800d25de05ec0a44049809200a60018fb3002e075c1848297027e00a42168333211e06dc7c28faf0c6a127422984570aaa09044ba402980520a5c184807d017a0d548478c511ce63e140ef8e6a80530a5c2ed807d024602f41aa82191cd6074473940038052000c2f4825e81d308740e8804f18b5000e0148017022e000c09e937d01b2044c33c85e901d200bc76a8eeb03e63bc2074c0e901e6074c77c826d15c103ce74d8d631dba08bc12440e9823a07440178ee0818f3a7404b8e8c8007000c0918189022e00a400b81d7018e03441378cfb19f2074467e40c781d2060c2f18539038a15740b74003818e03cc035812300fa42f40f1800281e70124063c029002e04f49be80d9018e0d3c33c802f95c209dc40c40298052045c2ed40299f0a00a413d8297005e01260c48140805f3e14014827b05260a640178149052e005c09e852f218e3e1413d82810cea19e4079851f0afa0da41b192e500923d3c06285bb163a309c451823510e21eb444140f38a5e3e34006915a805f3e14014827b05323f6c01740299f0a18d42398471200e3e342f48028819f1a141b381911fed00a607d8149007600a41f0881a805318cc08d8029027e05243118c27238203cc1408293019e431c37b40f3a382385c080850a819f07a443840c595c20d6c10981a6805300a40a0806b26b5005e00b803b018a13d428b80f30a5e033c89f862d0c6a44a47c6800d01ee19e493340f7829203dc07dc0fb0212300c09b8b008213087408e8b0881f704d458240f3802e031433c8017260e03cc83a905908f503ce30d8293002e031428b81192102052407d8160818f010c8ad40c58312050403e80c7052e0c2400b867b018a176c7c28119036a03c408440c5818a11ea063c0170c3619ec0794017818e062400b82970281005e00b80c701e601f405e861a802f031c00b8f8508f618b431a8126802f031c13d862d0c6a005c093c4a3018b44fc24e862d085a01f47f89267018a115200bc27b0c6a18b41618829018e176c08c80f1020a113c0848649002e40f2084c60324ce4ba40e48c2b0649031e27a80c7021213443ef901f227e18b431a8f851f1a0054006810d0232041425186190a420b0c01d903d08460f42086c42d09ea407c2688293057604540d481be8213031c0848293053243dc8d19011021a11ec0dc8258821b186c8d190f709ea043423c84330c3904367c6801509aa192427a814f056a043481e4109818e13d408c9081021209640a48f850a2609ec31a8f8d002a4bbc1238cb9057a0afc81e80171ee21484086cbbd07a1042607d85eb070903ee7c2857704f618b425187f0818f13d41b785190bd603ec08b85db08f618d431682c701f6045c2ed937d035a16e40578057018d03ee27a81170bb611dc25984b1095e11ec316937d06de146408987f105ca186c10b924908460bac0578f05018f031c66c40d98526044c40b8251055e4e6c35840cf89ea0a4c082913f0bb6055a062c11304b102b67c28168810305942f380af007e0a141ff8cae80af16e47824023827e00862058007024605942db802100d602fc011402180d607ec13f80bf014620f2003c00704ce01f401080510ca200fc02b816509ae048c2ea812b0816050403586771b361f14253807905660aec61f407984ce014411180b500473cf41354021800e099c0b280230041001e03c8081014e00fc17480c5017e001c252812b01a233e2040c007018a108c2788081015a21ac51440ad818a1afc040c00702e601e421180d9010228445038a1b05fe1d5424b8a00810302fc2788079000e108c205830301022a542dc81e10cad02067d886cb0d2a1b2439780bf09e201e400384f7084619d401f840b079602b404084030b8e18bc33582af019e135407d40cf8796033c26680e103660f6206cc00702e601e421182e301b2284479d8a0681b3001c03c84230606477454940c5915e001c27b867501b2171c14788cd000e13dc33a866508462394084803f08160314478869f0409042603c80070846102c08681090b1613341e5933d22421b02086c8ab205e0eca084cabb1145031608682e9018a04ba07dc5a7029d036645780070816108c05688e480f304fc003c007007e015c091812b081641940358127017e03440ec84d719ee2cdc79e83dd067213c424a8079103e0954174829f061e33e2003c12b0212102c0b283d303b2191409180bf05c6133c79e80ab10b60ce415584f1013e0c0c7d880fb0d92001c7a18f2101b20cac39083510ca5076609180bf007e015c2058051106e09fc19a84f1060607620e7c0d505dd04be1e5812e8313062409d8020831304ec0f680e5031216dc008812305f60bb20c4c01108321c3c7909145065d05c612081890fc103e61b5814881e703740f680e500fa048c0b882fb01e6004418f870f1e8627bc07c85c3039e0a9c5da82aa839f49c416e40f3a4a20cba06ec1cf00ae00fc091821f0ca2083c33b807d06aa186c1088e7315021754403849d095217c42cd90db01e6027406e83f10ee6314202bc123043e194402b821981560d543c94057843e194402b891f04320b7210fc051065e02f4010405780ae0144412802080af01f4328805709f62a0430d8355041e084609180d104de340202bc02100ad083e09d81cf80fa00840288057899e1944008835501ca)) (q (ReplayFast.packedGroup 6 0x25453891f314a6033408740958236495c8e981af227a174c03dc337021d01360258113032a01e409a80430aaa04ec08485e900a601341b5915b08fa16ec1ef808b08f64ca416d90590b06094419e835b1c32394c6ce825b002d01360e7840502dd012e03c813500f6012c02680fb012a10b401d8b47058a3ff204ac2c522b5013609a85e902ae04f497e404b80f6012c2f483af0399012e03d855500f2046c09a825f24620dd40b6804d0206014c16582c506d610b425c8f930b420254613814d000a046423c81050c5a065c02580aa800b00140e5404d80f601e409a81570212013408c40ab9856224203dc135029217a409e811b00f64b144328ab080f705242f4807b0b36048203dc135029217a409e88e500f204842c983c300f614f4055862d031d02ae22d81a3112101ee05783d480f3048c09a8117022a06540f480ef00f217a42a5859b02ca06a40c781cd1ee23f6c055853d015e01ec05792c48157063c09a81a903ae122c2fe82a105d6094c0fa92c500f70f544724079822e07a407781350292097c2aa837502da01e48d882411fda0b2a03cc11703d203bc0a4855502da097c0ca81150236048c09a807b053a0a4c22d80ab015e122c2e289050b420b9409f807906d502ae09a853d05d610cc0f1821b08f24a9c09f817c80f7045c0a4855503d203bc0ca81150502046c091813500f60a64055853d0866078c23c81b523fa43ec1b5805125ca26b40a98c27059e171c0c640ab8292155412f8195026a122c2e286fd02aa168c09f836b25ca036c09580ab0cd60bcc0628213005e34a206dc19505e2122c05781350c7211e447382f3184e031647288a31e1603f203dc11703d203bc0a4855502da097c0ca81150236048c09a82a1218e062c0b9853d0dfa05340aa80af05e2168c09f890500f60dac9729113184e031458680db065a3a120f4c115022e046c00181e901f6097c0a48195026a07b4099816f085a04fc228851d0b021834248844683db05241f680fb04be04d48ad90f325fa3e842dd83df05b616140e38079a5ca309c03c889083d3045c09a85e902ae04f497e812083c704d498d40ef81de48c2026c04d1eb9076609a844681bb07640f181d101b9078e74781431d3107860f081d1009e39620f0ce650286396a0ecce9b1d4a04e474841d59cce39bc09c8e5c819f033c75e8eb503a63b12067c0cf1da205dc77440cf827208e476d4011819e004200dc01b00210026004801082e705cc00841cfa6fa00420e6c385002101fe03f8010837f0ddc0084033806600420dec563002106ee0df801083730d5c00841b7a12200420dac2c9002106ce1a1801080cb019400841af9ede00420d6cb1b002106a641380108327064c008419b846600420bdc17b0021065613c801083230b84008418f842a00420c4cab50021060e411801082df14bc008416590ae0042036c06d00210586133801082a3054400841578fbe00420a7c50f002105062f38010827f3c94008413d977a004209dc76f002104d627a801082671344008412f8cf20042095c675002104a627b8010824f13e40084123827e004208dc13d0021043621180108213146400841078a2e0042081c51500210406289801081cb144400840df89a6004206ec04f1d1900a600885170051036e0cd807881b300442688a9c817b01a484a40bb81b60042055c319031d01e60a48fcf0bb100ae0158c4d03be399a035cc4b1cde04dc01593731ce1012e863804b029101460e38f7704bd008600690888023048c02880bb00d602ac00880d9004201e48f380bc81b3037c15840bda2d2040a03cc051017a02ec136800314820e0c732405181be0ac4028806b00f20d248fa86c91e86036203cc0110042014432880df01760c2c03580ab01ba19dc2ea82fd175245c4902920b094e127425485c505760ccc159813300f23ed413640df8276004205dc01102760ac409580d1017e341407280510256034405f80110cee0cc410684f101be040492780bb19e9039605580110612039433b8331041a13c492786cd0f1a0a5408082d903fa07b2080c06b0619039609580d1087902f605e801080d701ac00840df839e0b32008c0e502820624028801123c1036688d826a819f1354391404981be257200dc4350ac5002600180cf0cf204fc0b98049000613d423c843504f611ec09e906d0622006c004861b02320ec401780d881e726044da8f55134d03667438e811cf639841348d50819f022416281d480fb34946898d23024a3382024c0030b36022c0e580030d0200fc2cd808b03aa097c002c005039900d673f8e63020e314a011c035037a065200bc1bb1d02354437f8e52802b3bc476082751dd5000e00a81890282000c01182b0802b005428b8002802b012400b842d0006005421383e526f1005600180170a5e4df410383e30c6a3e140868f8d0586005403e83dd00760e4a03ec3e31e4a081c27a803b019d01267d9801703ae01f409e84f5027e012408b80d90226176c23d86230c6a2ef407940f79dfe3b9c0f98f0081e701cc1b884a301823bfc77381431d9d030640c8afd15c203043fe82e6818302fc07081ee80fb062403e8141017a0d547444049800617ac46580298052012441182a31df5012609b81071d9900a60d78c768007000c014804909ea1f7c10a83850a3218d489484d30182) (ReplayFast.packedGroup 6 0xc0f98a7121e63cac12880231a6e36046e5822b033a25f2011c25102f2096c044819d0046107c6a0408984b62c4c4438901017e337a013c019002a004c02581cf012e010c08b8113023611740138079000629c48798f2b04a202240488d651c023b840ce880a8123096c0d286df110e240405f8cda811334cc6db8d7d1b7206949c6407980720052034c0eb04f9009e00c8013002a012c0e78043068a045c0898d571b4a031c01c802680bf110c101831a804f43cc7958df31d3e06844054019802600540258117022600640138e9a8097010c03483b10119009e021813508ba009c046816300d2025c7958db51ac63b6c8068edc804f0ec43a38db507ea358a00cc0150086004c08b811306da073c04b80271b4e370c0d2801900730eec004401986da073c8798f2b003209444c04027802a0db40e780970ae2018c0bc80430026044c08d845d004e096c01c8315000629c4879805f1626012c0ce8e0680bf124c44b8cdc8073096c0bc87270e561adc371811102fe03ac2494027822e393200ac117004e01e4004810700be025401c801502ee372412d85351d51005601c8117004e022402f80950122002404c825b16d62da400a8db4813300e408b80270112017c04a809100122f345e580151d3500e604a805f0012041c03c8027022e044c22e83b500361d6404780391b6a096c74d4039828e018c2b883150e4a07fc6ac8da7007203ac22540958012041c04480271c810056080801480bf00240838089004e39040048107004e017c6e44015802a40f202fc1470012041c0448079004e044c00981170236117402f8099000635c4075809502221ae4370809b1e92027405c80c310ed027668487411a41026e039810d0bca3d241059369115224740708a088133017c0a3800900f2009c08b811308ba0ed41df801b0eb2023c04a8d591ac635b42b883150e521d0204ac03914490246998825b04ba371a044c009002621ec01f8002810303ac03ed017062901e60138e5c8097069458940278026045c089811b08ba012c03c800308b601f40408d551b46387c013826322523a52013c05f1ba237c40a280eb00d2023401e8cb7004e408c35a86b908961b840488d072526406c0fc80951d25020603e804b00d2004c03c808d007a009c001845b1ba2044c08d845d010202246e98d7b1932051c02f80eb04b6044435a86b908961b840488ceb2526406c0fc8dfb012b15ac0c040898246046c0898013012a01e4001804b1ba2116c034808d007a01f40408027022e08ac8f98089088602644c08891130e03d4128809b04b609746478daf014602942c085f512de17044d0409b828a362464f810b013e028c34186d102b102660d5819d1c5638b42bb9010810334c469e8d43033a096c4c3407d80f2044c13a80810012041c6ba80790226004c001807d012a048c22080899532269c1438a7881030df4025407d80960df403c8275009e044c08b845d031201f203cc04b076a0022025c04b00f200fc1e0407d9d6235740928e9680f3012c0de849f026a0efc2f481088097044c04a8013022e046c091800300f206f424f813508f6012c084857502d21674003854d12a247cc723404b88f615d409a804a80f301f4083807580f2047403a407980f207440278eb680f301e475f407d837a127c09a810900fa020413a8ee2810f01f40408d671dc60cec76f4013802602160868008805f254405f88ba802700242f580130012041c089808b010e05ec0018117023600bc2dc80af026a015c04491850fc2061c056402f8026002408381130116021c0bd80950236186c017808522523c0c77f8ecf1e0209a46bb40858c3603da00ac4af002902060bb81431df501f675d818303e63b32009c07d0106021c9938025022e044c04d80090202022c0bd80950006046c09a85eb010a02bc7828089002625441128ca480273c14057840b00e6001c009808101a5004e08f80b5013212e4214801310a60774543401391d6004c47c408981a20cdc069407d8012044c0458003022e046c039807c810b16d40f8815f05d605ac92b824b0572066203ec94914e6239420581dd013a04b4782407982863b4a03ac0cf03e609d4759404d809a3c8c07c404d82ce16640e4404b825605a2020c133037603ec0078a8e8063093439687331e321b140c24015826a44a423c4009809600242f4837d0399002600a804b0226013404a8073032a01e408d81230082022c1e08075025600c42d985530aae094404282570012188c06080168063177c0958103011602240298113012a05b4018914700fa05342d0903d0012021693f833d01e501f608980950c36021404580730236048c09a845d08662bfc0c5847909721d6493f8623079e3e4c19e80c104162244310807c806304ac04580890226025409a8031086611e431680aa806302543a58617006102ae82c863904a217f457892f480eb012c089804d00e9025621681b68083012c09a804115f60422020c015009604d4001812b20ea05a200ac04d0096044c0ca8079023604d48c98041203e46440c7847b0bd216149838095002a00bc92b91d3035e44f42e983370191005600a834d023a08e476340959ba205d412880f2808301348c980030096044c0ca80790236048c09a85810c5e15d42c181bd039e073406e84af260e0d3c01782510082))) (q (q (ReplayFast.packedGroup 6 0x3e13680010246002408b800b26e60084072810301f605240538e6f0aaa0f7c2d485c900e200da005c0090002045c01540098246002c007800900024dcc83f800480130024000801d014d0026007801504be010c004815100020d7c1b480090016005412f808302a2000431d85bb0b52003c1ef804306ba149c01d801927363c7c082821700be05342bd85f1003620a4127401b81ca111a00cc009001600540a8800100324884824858303890066004800b002a097c0a880010c7616ec0b8811300bd0026007801504be010c00483670b6a3c1200ac0150bd200ba00ac00f0002029c7df809702a2044c012801c8013003c00580090032006c0e090410029006e013828b03a2047466240198032006c6608201183d006e10e81d1183900666648cc303be308200ac00f001600040538009038607147df809702a2044c1b08025002a20cc661401583a20d62007c00100de0052005c001001e01bc0058009001e006400d8022801f002c011800b007200d40078043011a019c19e85bb265100d601c80350002029c406801c807300d4000802a806b002c000837f1fb6012c0078c2b21e6431c0828118801f09b4448400b8002029c00780350e76000489b81511fb60024025800106fe0dec1bc8761001a147c08c8369020a112406c899b0016035c4484035801e000405380350ade15d405840358002029c007803502a2046c12f8043022629c404680b1051a019c1af836900be18dc2bd820b066d00d6000803504be010c0898367016206e41af812b033500d61629088801f0004053806f003202c42ba854b0b39002e0e48c2b04f6016a004c00900160fb400c400b801e00f4005933700120052005c00f00163efc08981b70bd2066a005c00907de002a012c05f0f4d003e000802b0013000436e80010b76206c1bd4003866e069a000c0850002041c004400180d2000401292fd0236055c001887d015e3c14003800f00a900960348001006a00e40838024807301a401d800100a600e40e74035806a000c782804e800704cc216800100d23d7c001813501fe01940c8851f08ee407c2288f8d0082206c15a81f680cb04d4216813301fe055c7af90810ab20f9c0fb82b5056e0192027c03502ae102c08d80af02820154027874d001e0584003833712c2268c4a4400f800201a42168003026a05bc228800e809f00040349081085a000c09a856100d6003c83b8b35009d003e84081bb001e04cc95385290b0215d41e8844716522c8c0f98b2c80d700041228ff10f910156216813300d2447a01ac06900020d8c28f8365001a3e34034800101da015405d400180d200d40008029001100d60008069001217bc01a4069807e0022031c77111ed0186162836a80bf10bc2fa81ac80731cec09a803902f6003c0068f8d02ba147c1b184470321013e2ac884d06ce003c006873b02ba0762020c581226e00e47c6800d02f500e60f38684806f00dc779813718e100de08e821d18f5009e0138cc8805700ac035402f805e3bbc63b81df1dbd00be017821d04023b62017cc6b03a231ca010c0210bd200ba010c107006e0084000907e804300840a44037820e00249b9402f820e006457180ba804f330c0e98cd28043009c01086d8804f009439d803b085a04d409980fb097207941b38975001a0102012c0ed06c601541b2851f0c7e097a011c26d04ca239200cc075019d00560f081d4801717a4005801b007a421406f8109024e04d42ee913d002a006410582e91dbe013c19b8d148037037c1f885e90952042200cc0151cb239740e884651b5900562db891e801707ac07481eb0016317c09c8c668027048c053400b83d6077c11d8eb48003005401c80010046006400a80130096073c04b80430226000c8798f2b10f6375471a8d8b1c6238cc6a281ab101500060118019002a004c02581cf012e010c08b811302361174000800b00f229c48798f2b04a2006c0f98cf31bb2390c1158443005d006e6c68e3f19e2375c0758145006e08ac7de81ab0dae221405b88fe8017351c6968d4900c20e340f940018046004c00a804b037a10cc25984b108f6073c04b801b0086045c089845d0fda019c43d90a504e60234012825703b6023c9698251004e002c2b2831d0e7e3f0c18a800100c2018c37f8d830a7e017a031cd2b0f4634e2005c45d001635cc6a0822d037e0922005c00b1b020184034400b8456002c6e5844314b5009e0138dc31ada381c005c06101d6002a013c0271a7e35bc0d5822d1301009e2b280271afe371401b87a2804f0184040402380320054009804b039e025c08b811308ba008c0138e251ab2369c74d8ea910f603ac030856504ae01f2013c013002a012c00d80230eb2023c00c81bd0966073c04b847b068a045c089845d004e031c7138d5b1b521fb443d80eb00c237dc12b800ba046051401b800a804f004c00a804b0036008c3ac8019037a10cc25984b108f6073c08b8113004e38846ab87ed10f642941398df303b64b4c1288e9f088608c452d40278046045c22e8d8f00c20e32011c019002a004c02581cf012e045c001887b1c4a38840f98e268033004c00a804b039e025c08b8019004e008c03181d103e606247584063804e006422e857100c60e2a011c0270ae2018c00c845d0716009c00c80150026012c0e780970086045c089811b08ba) (ReplayFast.packedGroup 5 0x5c07380e3199237941b08c93016a119c0d980d7194218ec2d79049033e0a4c00f8980802f204400b40198b6e015a007c00b0b72003c009c5b7015d003e001800b002601cc0078007000a046c01f85b706c2005c05f841100922b4200bc4111291004e0078003001616e401f83c300260d4c78280070b7202bc1a54013801616dc009401585f220fa009c003001e00fc12f83c30b2e0182007c00b001200340018007000a0b5401f8011023600040d9800f1fb617cc615890905f247742db89a0801f000c01f800b0b72001c0028001001e05248d083d726b6309a007c003007e002c0978001076e02f42f8400d8b7204bc001803f22d23f3c049932913e50026001803f001600442dc812f0116166c0048149036600340e48f7b0b6e1d34026400d800600fc0058011001206cc2cd808b029216e400a91c880170b54005800723d20012005c11b12c60bec9298960800f00040094005800600fc091800b0116166c0a48007001a23940028129025605840b290fb001e228c46a8beb115d003e0b080030b36022c01f819300a1001600288f8801b00140a888f8800b048c275800700162354171865b0006166c01f808b02920024000800505020a6402c83208017001c00682d7001e002c47284cb24c612d2007c00f002e23e40b08668802f046c43e400f823621f4007812b11f1003e001803f03361b2400588e5001e005c477813300ed005e094816511d5003e27686cf08560cfa006c12311a9002e09188d502a223e408d887d000e002c80288cd01aa22bc0ad80471145001e00388f68017001c47b80030bc2048c46a8151000e2b84448909f161a0bec03140078b6e001a004c003007e0b4a003c003024600fc46a85b9114600044728007014200247bd800b001e0f1c7bc81c70019003e045800d917a032c448400b800623942dc80af000e228c0548009075e0d2a004c003007e04bc0cd81b70166044c4f984a2800f000c091803f0022235426f814f11ca015c47c88eb156e191c0d84003800617ac0008003021a001c83f873b0051001e00080130176000c00381070011001e003811b01760004001810d00863d7c1b3855906be01cc08981170ffe00cc1288209045a22f449680e114ad001e08d800702c2034403d40078006001c08d80bb021a00040218f5f06ce1564089811704a200744018391240a095c00b82311259002608980868007048c0008009022e002c1bf93730292000c1bd913706f21cec00685b70b76456c00a806d0a5646fc34380a704da2b5a001c009022e000400593730292046c010800f0b7600541bf87611482000a00ad3ad1f9d000e0e380031121)) (q (ReplayFast.packedGroup 3 0xb5c003800d09da000c0008129025605940b08151000a003c5618a292262493c02289e50d923c641408f430e1a0cac93880f114ae0bac58389a10a1a29cc098807e801f0be400391dd00090036000816102a2046c0038005001a25249068922801b046c091893c8013001c01880048003000408d8123000e001449e8aa7060e002442f8aa48017048c08d893d000e001435e8f190296476a004c0030246001c002811b127a00fc008805d02960b7c8ed91dd0d922a4c7a1883b176a2a62000c00b0b72004c0018007000a002c00482d50236005400c800f05020c7c38986ab0e1a3c6408a8117001a00fc00880010b6e) (ReplayFast.packedGroup 2 0x46c0018123000e001401f800102a205840a7800b001224944a5920d127d002600482f900160004001803f029e05840a88007000a0b5400691dd1455003616a802c8013002c0018001007e053c0a8812300122a52005c00102c205440918007000a00340078a4f14322e24181800a801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27526 : (runProg 6 (evenMask 217) (s27526,get4 s27526 0) p27526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h75 h76 h80 h88 h103 h108 h118 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4410 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1186,Z5510,Z1186,Z1186⟩,⟨(R u39 Z1998 39),(R Z6604 u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2942,Z7533,Z2942,Z2942⟩⟩,⟨⟨(R Z167 u12 12),(R Z4783 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1413,Z5700,Z1413,Z1413⟩,⟨Z2243,Z6891,Z2243,Z2243⟩,⟨(R Z3313 u124 124),(R (R Z7675 u24 24) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),Z5196,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1566 29),Z5998,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z7115 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3587,(R Z7841 u64 64),Z3587,Z3587⟩⟩,⟨⟨Z962,(R (R Z5349 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1817 u103 103),(R (R Z6402 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7314 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4542 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1299 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2068 120),(R Z6724 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2998 u124 124),Z7579,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4804 u72 72),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1461 u124 124),Z5745,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2315 109),Z6963,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7703,Z3355,Z3355⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5230,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6064,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7152 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z993,(R (R Z5387 u60 60) u124 124),Z993,Z993⟩,⟨Z1833,(R (R Z6458 u24 24) u88 88),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1347,Z5591,Z1347,Z1347⟩,⟨Z2151,Z6815,Z2151,Z2151⟩,⟨Z3051,(R (R Z7617 u64 64) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u39 Z310 39),(R Z4837 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1493 93),Z5797,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z7001,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3455,Z7745,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5267,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z7209,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3726⟩,⟨⟨Z1031,Z5432,Z1031,Z1031⟩,⟨(R Z1865 u108 108),Z6494,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 Z2779 118),(R (R Z7376 u64 64) u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1374,Z5646,Z1374,Z1374⟩,⟨Z2196,Z6842,Z2196,Z2196⟩,⟨Z3237,(R (R Z7649 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z375 u16 16),(R Z4867 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1509 29),Z5855,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z7050,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7784,Z3505,Z3505⟩⟩,⟨⟨Z921,(R (R Z5310 u60 60) u124 124),Z921,Z921⟩,⟨Z1758,(R Z6250 u75 75),Z1758,Z1758⟩,⟨(R u49 Z2576 49),(R Z7256 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨Z1091,Z5475,Z1091,Z1091⟩,⟨Z1957,Z6546,Z1957,Z1957⟩,⟨(R u120 (R u118 Z2869 118) 120),(R (R Z7502 u24 24) u88 88),(R u120 (R u118 Z2869 118) 120),(R u120 (R u118 Z2869 118) 120)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4452,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1196 u88 88),Z5523,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2003 39),Z6620,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2978,(R Z7550 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z182 76),(R Z4788 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1424,Z5707,Z1424,Z1424⟩,⟨(R Z2263 u60 60),(R (R Z6905 u24 24) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3323,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5205 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1580 93),Z6006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7121 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3596⟩,⟨⟨Z971,Z5363,Z971,Z971⟩,⟨Z1821,Z6410,Z1821,Z1821⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7322 u75 75),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1315,(R (R Z5556 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨Z3037,Z7585,Z3037,Z3037⟩⟩,⟨⟨(R u14 Z267 14),(R Z4814 u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1474 29),Z5752,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z6974 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R Z7712 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5235,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6074 u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7171 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨Z1003,Z5401,Z1003,Z1003⟩,⟨Z1837,(R (R (R Z6466 u24 24) u88 88) u108 108),Z1837,Z1837⟩,⟨(R u120 (R u118 Z2763 118) 120),(R Z7347 u75 75),(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R (R Z5605 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2171,(R (R Z6820 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7634 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z343,(R Z4843 u72 72),Z343,Z343⟩,⟨(R u93 Z1497 93),Z5806,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7009 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3462,(R (R Z7753 u64 64) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,Z6192,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z7221,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩,⟨⟨Z1039,Z5441,Z1039,Z1039⟩,⟨(R Z1870 u108 108),Z6502,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2802,(R (R (R Z7382 u64 64) u75 75) u108 108),Z2802,Z2802⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4726 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1388,Z5658,Z1388,Z1388⟩,⟨Z2204,Z6850,Z2204,Z2204⟩,⟨Z3260,(R (R Z7654 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z406,(R Z4875 u72 72),Z406,Z406⟩,⟨(R u93 Z1530 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7083 u24 24) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3528,(R Z7797 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z926,Z5316,Z926,Z926⟩,⟨Z1762,(R (R Z6266 u75 75) u108 108),Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z7269,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3823⟩,⟨⟨(R (R Z1118 u24 24) u54 54),Z5489,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨(R u118 Z1966 118),(R Z6568 u64 64),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u120 (R u118 Z2877 118) 120),(R (R Z7506 u24 24) u88 88),(R u120 (R u118 Z2877 118) 120),(R u120 (R u118 Z2877 118) 120)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,Z5533,Z1200,Z1200⟩,⟨(R u39 Z2034 39),(R Z6632 u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2990,(R (R Z7567 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1441,Z5720,Z1441,Z1441⟩,⟨(R u45 Z2297 45),(R Z6923 u75 75),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R Z7690 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z536 u12 12),Z5216,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1590 93),Z6036,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2471 80),Z7131,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3616⟩,⟨⟨Z983,Z5375,Z983,Z983⟩,⟨Z1825,(R Z6424 u108 108),Z1825,Z1825⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z7333 u24 24) u75 75) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3911⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4579 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1327,(R (R Z5574 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z6799 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,(R Z7598 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z298 u78 78),(R Z4825 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1485 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z7722 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5252,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u80 Z1651 80),Z6092,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2515 113),(R Z7178 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩,⟨⟨(R Z1014 u24 24),Z5410,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1848,(R (R Z6478 u24 24) u88 88),Z1848,Z1848⟩,⟨(R u120 (R u118 Z2771 118) 120),(R (R Z7361 u64 64) u75 75),(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z87,Z4672,Z87,Z87⟩,⟨Z1357,Z5615,Z1357,Z1357⟩,⟨Z2182,(R (R Z6826 u24 24) u88 88),Z2182,Z2182⟩,⟨Z3158,(R (R Z7639 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4850 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1501 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z7015 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7769 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6212,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩,⟨⟨(R u29 Z1044 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),Z6512,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2818 120),Z7490,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4768 u72 72),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1401,Z5675,Z1401,Z1401⟩,⟨Z2229,Z6861,Z2229,Z2229⟩,⟨Z3293,(R (R Z7661 u24 24) u88 88),Z3293,Z3293⟩⟩,⟨⟨Z459,(R (R (R Z4891 u60 60) u72 72) u124 124),Z459,Z459⟩,⟨(R Z1552 u78 78),Z5978,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7100 u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3540,Z7805,Z3540,Z3540⟩⟩,⟨⟨Z931,Z5325,Z931,Z931⟩,⟨Z1789,(R Z6288 u75 75),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩,⟨⟨(R u118 Z1128 118),(R (R Z5496 u60 60) u124 124),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1972,(R Z6576 u108 108),Z1972,Z1972⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7512,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1286 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6664,Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R (R Z7575 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4800 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z1447 76),(R (R Z5735 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2306 45),Z6949,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,Z7697,Z3339,Z3339⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z5221,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R u93 Z1594 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u108 108),Z7139,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3620⟩,⟨⟨Z988,Z5380,Z988,Z988⟩,⟨Z1829,(R (R Z6450 u24 24) u88 88),Z1829,Z1829⟩,⟨(R u120 Z2667 120),(R (R (R Z7337 u24 24) u75 75) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,Z5580,Z1341,Z1341⟩,⟨Z2136,(R (R Z6806 u24 24) u88 88),Z2136,Z2136⟩,⟨(R Z3047 u124 124),(R Z7605 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4829 u72 72),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u93 Z1489 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z6991 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3428,Z7738,Z3428,Z3428⟩⟩,⟨⟨(R Z776 u75 75),Z5262,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6124 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7185 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨Z1023,Z5426,Z1023,Z1023⟩,⟨Z1856,(R (R Z6486 u24 24) u88 88),Z1856,Z1856⟩,⟨(R u120 (R u118 Z2775 118) 120),(R Z7367 u75 75),(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4698 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,Z5633,Z1362,Z1362⟩,⟨(R Z2186 u108 108),(R Z6838 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3207,(R (R Z7643 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z357,(R Z4858 u72 72),Z357,Z357⟩,⟨(R u29 Z1505 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z7026 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,(R Z7775 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z904,Z5302,Z904,Z904⟩,⟨Z1753,(R Z6240 u75 75),Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R Z7241 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨(R u93 Z1077 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6538,Z1946,Z1946⟩,⟨Z2831,Z7495,Z2831,Z2831⟩,Z4254⟩⟩,⟨⟨⟨Z160,(R Z4775 u72 72),Z160,Z160⟩,⟨(R Z1409 u75 75),(R (R Z5690 u60 60) u124 124),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6871,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u120 Z3304 120),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z7109 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3572,(R Z7820 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z936,(R (R Z5337 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1812 u103 103),Z6366,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7308 u24 24) u75 75) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3875⟩,⟨⟨Z1148,Z5502,Z1148,Z1148⟩,⟨(R u39 Z1987 39),Z6596,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),Z7519,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4412 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1191,Z5516,Z1191,Z1191⟩,⟨(R u39 Z1999 39),Z6606,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2946,Z7537,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z175 76),(R Z4785 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1414,Z5701,Z1414,Z1414⟩,⟨Z2244,(R Z6894 u108 108),Z2244,Z2244⟩,⟨Z3317,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z500 76),Z5197,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1567 29),Z6000,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2446,(R (R Z7116 u24 24) u88 88),Z2446,Z2446⟩,⟨Z3589,(R Z7852 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z967,Z5353,Z967,Z967⟩,⟨Z1818,(R (R Z6404 u24 24) u88 88),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z7317 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4543 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1304,Z5552,Z1304,Z1304⟩,⟨(R u120 Z2070 120),Z6734,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2999,Z7580,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1468 29),Z5746,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R Z6971 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R Z7704 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5232 u60 60) u124 124),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6066,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7155 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨Z997,Z5388,Z997,Z997⟩,⟨Z1834,(R (R Z6460 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7343 u75 75),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1348,Z5593,Z1348,Z1348⟩,⟨Z2152,(R Z6817 u64 64),Z2152,Z2152⟩,⟨Z3105,Z7620,Z3105,Z3105⟩⟩,⟨⟨(R u39 Z315 39),(R Z4838 u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1494 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7002 u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3456,(R Z7747 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z830,(R (R Z5274 u60 60) u124 124),Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6186 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z7217,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3729⟩,⟨⟨(R Z1036 u88 88),Z5437,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1866 u108 108),Z6496,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u118 Z2780 118),(R (R Z7377 u75 75) u108 108),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4722 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,(R (R Z5650 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2197,(R Z6847 u64 64),Z2197,Z2197⟩,⟨Z3242,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4871 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5860 u60 60) u124 124),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z7056 u24 24) u75 75) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3506,(R Z7786 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z922,(R (R Z5311 u60 60) u124 124),Z922,Z922⟩,⟨Z1759,(R Z6252 u75 75),Z1759,Z1759⟩,⟨(R u49 Z2577 49),(R Z7258 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3797⟩,⟨⟨Z1095,Z5476,Z1095,Z1095⟩,⟨(R u118 Z1960 118),Z6548,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u120 Z2871 120),(R (R Z7503 u24 24) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4458 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1197 u88 88),Z5526,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6624,Z2030,Z2030⟩,⟨Z2979,(R (R Z7551 u64 64) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z187 76),(R Z4789 u72 72),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5712,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6909,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3324,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z529,Z5209,Z529,Z529⟩,⟨(R u93 Z1581 93),Z6008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7127 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩,⟨⟨Z979,Z5368,Z979,Z979⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R Z2651 u56 56),(R Z7323 u75 75),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4551,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,Z5557,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6793,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3038,Z7591,Z3038,Z3038⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4815 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1476 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z7716 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨(R u80 Z1638 80),(R Z6076 u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),(R Z7174 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩,⟨⟨Z1004,Z5403,Z1004,Z1004⟩,⟨Z1838,(R (R (R Z6468 u24 24) u88 88) u108 108),Z1838,Z1838⟩,⟨(R u120 (R u118 Z2764 118) 120),(R Z7351 u75 75),(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4662 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1354,Z5606,Z1354,Z1354⟩,⟨Z2179,(R (R Z6821 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7635 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4844 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1498 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z7010,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,Z7756,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5283,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,Z6200,Z1734,Z1734⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7229 u24 24) u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3738⟩,⟨⟨(R Z1040 u88 88),Z5442,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6506 u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),(R Z7385 u75 75),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4727 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1390,(R (R Z5660 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2205,(R Z6855 u64 64),Z2205,Z2205⟩,⟨Z3261,(R (R Z7657 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z5868,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z7085,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3531,(R Z7800 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z927,Z5317,Z927,Z927⟩,⟨Z1763,(R (R Z6268 u75 75) u108 108),Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z7271 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨(R (R Z1119 u24 24) u54 54),(R (R Z5491 u60 60) u124 124),(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨(R u118 Z1967 118),Z6570,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u120 (R u118 Z2878 118) 120),(R (R Z7508 u24 24) u88 88),(R u120 (R u118 Z2878 118) 120),(R u120 (R u118 Z2878 118) 120)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4502 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨(R u39 Z2035 39),(R Z6648 u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2991,(R (R Z7570 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z221 65),(R Z4797 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1442 76),(R (R Z5722 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2299 45),(R Z6924 u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,Z7693,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5217,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1591 93),Z6046,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),Z7134,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3617⟩,⟨⟨Z984,Z5376,Z984,Z984⟩,⟨Z1826,Z6426,Z1826,Z1826⟩,⟨(R u120 Z2660 120),(R (R (R Z7334 u24 24) u75 75) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4580 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,Z5576,Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,Z7599,Z3044,Z3044⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4826 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z6980 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,Z7733,Z3422,Z3422⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5253,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),Z6096,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R Z7179 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3679⟩,⟨⟨Z1017,Z5411,Z1017,Z1017⟩,⟨Z1850,(R (R Z6480 u24 24) u88 88),Z1850,Z1850⟩,⟨(R u120 (R u118 Z2772 118) 120),(R Z7362 u75 75),(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4683 u60 60) u124 124),Z88,Z88⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3181 u64 64),(R (R Z7640 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4852 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1502 29),Z5816,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R Z7016 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,Z7770,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5296,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z6220,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3759⟩,⟨⟨(R u29 Z1057 29),Z5455,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,Z6528,Z1924,Z1924⟩,⟨(R u120 Z2820 120),Z7491,(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4769 u72 72),Z141,Z141⟩,⟨Z1404,(R (R Z5677 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2232,(R Z6862 u64 64),Z2232,Z2232⟩,⟨Z3294,(R (R Z7664 u24 24) u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z7101,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3542,Z7806,Z3542,Z3542⟩⟩,⟨⟨Z932,Z5329,Z932,Z932⟩,⟨Z1799,Z6352,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z7280,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩,⟨⟨(R u118 Z1139 118),Z5498,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u39 Z1980 39),Z6578,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u49 Z2895 49),Z7513,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4520,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1287 93),Z5540,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R (R Z6719 u24 24) u88 88),Z2045,Z2045⟩,⟨(R Z2995 u124 124),(R (R Z7576 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z244,(R Z4801 u72 72),Z244,Z244⟩,⟨(R u76 Z1451 76),(R (R Z5740 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6958 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3341,(R Z7698 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5222,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z6058,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R Z7145 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩,⟨⟨Z989,Z5381,Z989,Z989⟩,⟨Z1830,(R (R Z6452 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u120 Z2673 120),(R (R (R Z7339 u24 24) u75 75) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z3995 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4610 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1342,(R (R Z5584 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2140,Z6807,Z2140,Z2140⟩,⟨(R Z3048 u124 124),Z7606,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z305,(R Z4831 u72 72),Z305,Z305⟩,⟨(R u93 Z1490 93),Z5782,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6992,Z2329,Z2329⟩,⟨Z3430,(R Z7740 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5263,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6126,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3688⟩,⟨⟨Z1025,(R (R Z5428 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1857,(R (R Z6488 u24 24) u88 88),Z1857,Z1857⟩,⟨(R u120 (R u118 Z2776 118) 120),(R (R Z7369 u64 64) u75 75),(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4699 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1368,(R (R Z5635 u60 60) u124 124),Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z6839,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,(R (R Z7644 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z360,(R Z4859 u72 72),Z360,Z360⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5851 u60 60) u124 124),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),Z7044,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,(R Z7776 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z906,(R (R Z5304 u60 60) u124 124),Z906,Z906⟩,⟨Z1754,(R Z6244 u75 75),Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7242,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨(R u93 Z1082 93),Z5462,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u54 54),Z6540,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2839 u103 103),Z7498,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4256⟩⟩,⟨⟨⟨Z164,(R Z4779 u72 72),Z164,Z164⟩,⟨(R Z1410 u75 75),Z5691,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R (R Z2239 u75 75) u108 108),Z6872,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u120 Z3305 120),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4903 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1557 29),Z5988,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z7110 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,(R (R Z7822 u64 64) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z941,Z5342,Z941,Z941⟩,⟨(R Z1813 u103 103),Z6368,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z7310 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3876⟩,⟨⟨Z1167,(R (R Z5506 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u39 Z1989 39),(R Z6598 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),Z7527,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4416,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R (R Z5518 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u39 Z2001 39),Z6608,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2965,(R Z7538 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z176 76),(R Z4786 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1415,(R (R Z5705 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2247,Z6895,Z2247,Z2247⟩,⟨Z3319,(R (R Z7682 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z501 76),Z5198,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1568 29),(R Z6002 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩,⟨⟨Z968,Z5358,Z968,Z968⟩,⟨Z1819,Z6406,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z7318 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4544 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1307,Z5553,Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z6735,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3012,(R Z7581 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u14 Z262 14),(R Z4811 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1470 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R (R Z6972 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7705 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5233,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6070,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7160,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩,⟨⟨Z998,Z5397,Z998,Z998⟩,⟨Z1835,(R (R Z6462 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u113 Z2719 113),(R Z7344 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4650,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1350,(R (R Z5595 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2156,(R (R Z6818 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7622 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4839 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1495 93),Z5800,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z7003,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R Z7748 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5279,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R Z6188 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z7218,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3732⟩,⟨⟨(R Z1037 u88 88),Z5438,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1868 u108 108),Z6498,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 Z2785 118),(R (R Z7380 u75 75) u108 108),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4723 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,(R (R Z5651 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,⟨Z3258,(R (R Z7652 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4873 u60 60) u72 72) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1527 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R Z7060 u75 75),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3512,Z7794,Z3512,Z3512⟩⟩,⟨⟨Z923,Z5312,Z923,Z923⟩,⟨Z1760,(R Z6256 u75 75),Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z7259,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩,⟨⟨(R Z1116 u24 24),(R (R Z5478 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u118 Z1962 118),Z6560,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u120 Z2872 120),(R (R Z7504 u24 24) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),Z5527,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2031 39),(R Z6628 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2982,Z7554,Z2982,Z2982⟩⟩,⟨⟨(R Z190 u72 72),(R Z4790 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5714 u60 60) u124 124),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R (R Z6920 u24 24) u75 75) u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3325,Z7688,Z3325,Z3325⟩⟩,⟨⟨Z531,Z5213,Z531,Z531⟩,⟨(R u93 Z1582 93),Z6020,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,Z7128,Z2469,Z2469⟩,Z3614⟩,⟨⟨Z980,Z5372,Z980,Z980⟩,⟨Z1823,Z6416,Z1823,Z1823⟩,⟨(R Z2652 u60 60),(R (R Z7325 u75 75) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,Z5567,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,Z7594,Z3041,Z3041⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4817 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5759,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),(R (R Z6976 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3397,(R (R Z7717 u64 64) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5244 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1642 80),Z6078,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2513 113),(R Z7175 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩,⟨⟨Z1005,(R (R Z5405 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1845,(R (R Z6470 u24 24) u88 88),Z1845,Z1845⟩,⟨(R u118 Z2768 118),(R Z7354 u75 75),(R u118 Z2768 118),(R u118 Z2768 118)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4663 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,Z5611,Z1355,Z1355⟩,⟨Z2180,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4846 u60 60) u72 72) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1499 93),Z5810,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7013,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3465,(R Z7758 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5284,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6204,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3741⟩,⟨⟨(R Z1041 u88 88),Z5445,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),(R Z6508 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2815 120),(R Z7395 u75 75),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4728 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1391,Z5661,Z1391,Z1391⟩,⟨Z2209,(R Z6856 u108 108),Z2209,Z2209⟩,⟨Z3263,(R (R Z7658 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z440 65),(R Z4887 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z7089,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,(R Z7801 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z929,Z5322,Z929,Z929⟩,⟨Z1765,(R Z6272 u75 75),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7272 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3843⟩,⟨⟨(R (R Z1121 u24 24) u54 54),Z5493,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨Z1968,Z6572,Z1968,Z1968⟩,⟨(R u120 (R u118 Z2880 118) 120),(R (R Z7510 u24 24) u88 88),(R u120 (R u118 Z2880 118) 120),(R u120 (R u118 Z2880 118) 120)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4504 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),Z5536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2037 39),(R (R Z6650 u64 64) u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2992,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z227 65),(R Z4798 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1444,Z5723,Z1444,Z1444⟩,⟨(R u45 Z2300 45),(R (R Z6925 u75 75) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3335,Z7695,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5219 u60 60) u124 124),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1592 93),Z6052,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2477 80),Z7137,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3618⟩,⟨⟨Z985,Z5377,Z985,Z985⟩,⟨Z1827,Z6436,Z1827,Z1827⟩,⟨(R u120 Z2661 120),(R (R (R Z7335 u24 24) u75 75) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1335,(R (R Z5578 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6803,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z7602,Z3045,Z3045⟩⟩,⟨⟨Z300,(R Z4827 u72 72),Z300,Z300⟩,⟨(R u93 Z1487 93),Z5777,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R Z7734 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5255 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7181 u75 75) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩,⟨⟨Z1018,(R (R Z5415 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1851,(R (R Z6482 u24 24) u88 88),Z1851,Z1851⟩,⟨(R u120 (R u118 Z2773 118) 120),(R (R Z7363 u75 75) u108 108),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4684 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1359,Z5620,Z1359,Z1359⟩,⟨(R Z2184 u108 108),(R Z6832 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R Z7641 u24 24) u88 88),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4856 u60 60) u72 72) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5844 u60 60) u124 124),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),(R Z7020 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,Z7773,Z3493,Z3493⟩⟩,⟨⟨Z883,(R (R Z5300 u60 60) u124 124),Z883,Z883⟩,⟨Z1750,Z6224,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7238,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3761⟩,⟨⟨(R u93 Z1070 93),Z5457,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,⟨(R u120 Z2822 120),Z7492,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4248⟩⟩,⟨⟨⟨Z147,(R Z4771 u72 72),Z147,Z147⟩,⟨(R Z1407 u75 75),Z5679,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R Z2236 u108 108),(R Z6863 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u120 Z3298 120),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4897 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1554 29),(R (R Z5982 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z7107 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3543,(R Z7816 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z933,Z5330,Z933,Z933⟩,⟨Z1800,(R (R Z6354 u24 24) u88 88),Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R Z7282 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3873⟩,⟨⟨(R u118 Z1140 118),(R (R Z5500 u60 60) u124 124),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u39 Z1983 39),Z6580,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R Z7515 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1292 93),Z5545,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6722,Z2048,Z2048⟩,⟨(R Z2996 u124 124),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z247,(R Z4802 u72 72),Z247,Z247⟩,⟨(R u76 Z1453 76),Z5742,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2313 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5223,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z7150,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩,⟨⟨Z991,Z5383,Z991,Z991⟩,⟨Z1831,(R (R Z6454 u24 24) u88 88),Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R (R (R Z7340 u24 24) u75 75) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4611 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1344,(R (R Z5585 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2145,(R Z6811 u108 108),Z2145,Z2145⟩,⟨(R Z3049 u124 124),(R Z7611 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z308,(R (R (R Z4835 u60 60) u72 72) u124 124),Z308,Z308⟩,⟨(R u93 Z1491 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R Z6994 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R Z7741 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5265 u60 60) u124 124),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6166 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z7205,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨Z1029,Z5429,Z1029,Z1029⟩,⟨Z1860,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1860,Z1860⟩,⟨(R u118 Z2777 118),(R (R Z7370 u75 75) u108 108),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4700 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1369,(R (R Z5644 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,⟨(R Z3234 u64 64),(R (R (R Z7645 u24 24) u88 88) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z366,(R Z4862 u72 72),Z366,Z366⟩,⟨(R u29 Z1507 29),Z5852,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2381 u78 78),(R Z7046 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3500,(R Z7779 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z907,Z5305,Z907,Z907⟩,⟨Z1755,(R (R (R Z6246 u24 24) u75 75) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z7247 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩,⟨⟨(R u93 Z1083 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R Z6542 u108 108),Z1951,Z1951⟩,⟨(R u120 (R u118 Z2867 118) 120),(R Z7500 u64 64),(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩,Z4260⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1411 u75 75),(R (R Z5695 u60 60) u124 124),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6873 u64 64),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3306,(R (R (R Z7671 u24 24) u88 88) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z488 76),Z5194,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1564 29),Z5992,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3581,(R Z7830 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z959,Z5345,Z959,Z959⟩,⟨(R Z1814 u103 103),Z6388,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7311 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3877⟩,⟨⟨(R Z1169 u24 24),(R (R Z5507 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1993 39),(R Z6600 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),(R Z7530 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1195 u88 88),Z5521,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2002 39),Z6616,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2970 u60 60),(R Z7546 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4787 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1418,(R (R Z5706 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2253,(R Z6900 u64 64),Z2253,Z2253⟩,⟨Z3320,(R (R Z7685 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z505,Z5203,Z505,Z505⟩,⟨(R u29 Z1569 29),(R Z6004 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7118,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3595⟩,⟨⟨Z969,(R (R Z5360 u60 60) u124 124),Z969,Z969⟩,⟨Z1820,Z6408,Z1820,Z1820⟩,⟨Z2628,(R (R (R Z7320 u24 24) u75 75) u88 88),Z2628,Z2628⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4547,Z35,Z35⟩,⟨Z1309,Z5554,Z1309,Z1309⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6736 u24 24) u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3018,Z7582,Z3018,Z3018⟩⟩,⟨⟨Z263,(R Z4812 u72 72),Z263,Z263⟩,⟨(R u29 Z1472 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R (R Z6973 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3392,Z7706,Z3392,Z3392⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5234,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6072,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7169 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3647⟩,⟨⟨Z999,(R (R Z5400 u60 60) u124 124),Z999,Z999⟩,⟨Z1836,(R (R Z6464 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u120 (R u118 Z2762 118) 120),(R (R Z7346 u75 75) u108 108),(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1352,Z5603,Z1352,Z1352⟩,⟨Z2170,(R (R Z6819 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7633 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z340,(R Z4840 u72 72),Z340,Z340⟩,⟨(R u93 Z1496 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z7007,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,(R Z7751 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5280,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6190,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z7220 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩,⟨⟨(R Z1038 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1869 u108 108),Z6500,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z7381 u75 75) u108 108),Z2787,Z2787⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4724 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,Z5654,Z1383,Z1383⟩,⟨Z2199,(R Z6849 u108 108),Z2199,Z2199⟩,⟨Z3259,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4874 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1528 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z7082,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,(R Z7795 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z924,Z5315,Z924,Z924⟩,⟨Z1761,(R Z6260 u75 75),Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z7264 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩,⟨⟨(R (R Z1117 u24 24) u54 54),Z5480,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨Z1963,(R Z6566 u64 64),Z1963,Z1963⟩,⟨(R u120 Z2874 120),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1199 u88 88),(R (R Z5529 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2032 39),(R Z6630 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2989,(R Z7556 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z194,(R Z4794 u72 72),Z194,Z194⟩,⟨Z1440,Z5719,Z1440,Z1440⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6922 u75 75),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3327,Z7689,Z3327,Z3327⟩⟩,⟨⟨(R Z533 u12 12),Z5215,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1583 93),Z6024,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2470 80),(R Z7130 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3615⟩,⟨⟨Z981,Z5373,Z981,Z981⟩,⟨Z1824,(R Z6422 u108 108),Z1824,Z1824⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z7332 u24 24) u75 75) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,(R (R Z5569 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6795,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,(R Z7596 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z4823 u60 60) u72 72) u124 124),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1484 93),Z5768,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z6978 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,Z7720,Z3413,Z3413⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5246,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1644 80),Z6080,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),(R (R (R Z7176 u24 24) u75 75) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨Z1009,(R (R Z5409 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1847,(R (R Z6472 u24 24) u88 88),Z1847,Z1847⟩,⟨(R u118 Z2770 118),(R Z7360 u75 75),(R u118 Z2770 118),(R u118 Z2770 118)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4664 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1356,(R (R Z5614 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2181,(R (R Z6823 u24 24) u88 88),Z2181,Z2181⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7637 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4848 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1500,(R (R Z5814 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7014,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3467,(R Z7767 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5293,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z6208 u108 108),Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩,⟨⟨Z1042,Z5449,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z6510,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2817 120),(R (R Z7489 u24 24) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1395,(R (R Z5669 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2210,Z6857,Z2210,Z2210⟩,⟨(R u120 Z3292 120),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z455 u75 75),(R Z4888 u72 72),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u93 Z1535 93),Z5964,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7095 u24 24) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3538,(R (R Z7802 u64 64) u108 108),Z3538,Z3538⟩⟩,⟨⟨Z930,(R (R Z5324 u60 60) u124 124),Z930,Z930⟩,⟨(R u39 Z1770 39),(R Z6284 u75 75),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R Z7275 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3861⟩,⟨⟨Z1127,Z5494,Z1127,Z1127⟩,⟨(R u118 Z1969 118),(R Z6574 u108 108),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u120 Z2883 120),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4516,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1281 93),Z5537,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),(R (R Z6652 u64 64) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2993 u124 124),(R (R Z7572 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4799 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1445 76),Z5724,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2304 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3337,(R Z7696 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5220,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2481 80),(R Z7138 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3619⟩,⟨⟨Z986,(R (R Z5379 u60 60) u124 124),Z986,Z986⟩,⟨Z1828,Z6444,Z1828,Z1828⟩,⟨(R u120 Z2666 120),(R (R (R (R Z7336 u24 24) u75 75) u88 88) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4588,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1337,Z5579,Z1337,Z1337⟩,⟨(R u109 Z2128 109),(R Z6805 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3046 u124 124),(R Z7604 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z302,(R Z4828 u72 72),Z302,Z302⟩,⟨(R u93 Z1488 93),Z5778,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6982,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z7735,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z759 80),Z5256,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6122 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7182 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3682⟩,⟨⟨Z1019,(R (R Z5416 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1854,(R (R Z6484 u24 24) u88 88),Z1854,Z1854⟩,⟨(R u120 (R u118 Z2774 118) 120),(R Z7364 u75 75),(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4692,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,(R (R Z5622 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z6833,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u118 Z3195 118),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z354,(R Z4857 u72 72),Z354,Z354⟩,⟨(R u29 Z1504 29),Z5846,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,Z7774,Z3495,Z3495⟩⟩,⟨⟨Z894,Z5301,Z894,Z894⟩,⟨Z1751,Z6228,Z1751,Z1751⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7239,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3762⟩,⟨⟨(R u93 Z1076 93),Z5459,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u54 54),Z6536,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2828,(R Z7494 u108 108),Z2828,Z2828⟩,Z4252⟩⟩,⟨⟨⟨Z148,(R Z4772 u72 72),Z148,Z148⟩,⟨Z1408,Z5688,Z1408,Z1408⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z6868 u64 64) u108 108),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u120 Z3299 120),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u14 Z476 14),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1555 29),(R (R Z5984 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R Z7108 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3566,(R Z7817 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z934,Z5335,Z934,Z934⟩,⟨Z1801,(R (R Z6356 u24 24) u88 88),Z1801,Z1801⟩,⟨(R u113 Z2604 113),(R Z7291 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3874⟩,⟨⟨(R Z1142 u88 88),Z5501,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1984 39),Z6592,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),Z7516,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4358 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1293 93),Z5546,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6723,Z2067,Z2067⟩,⟨Z2997,Z7578,Z2997,Z2997⟩⟩,⟨⟨(R u14 Z249 14),(R Z4803 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u76 Z1456 76),(R (R Z5744 u60 60) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2314 109),Z6961,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7702,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5229,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6062,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),(R Z7151 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨Z992,Z5385,Z992,Z992⟩,⟨Z1832,(R (R Z6456 u24 24) u88 88),Z1832,Z1832⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R (R Z7341 u24 24) u75 75) u88 88),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4612 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1346,Z5588,Z1346,Z1346⟩,⟨Z2150,Z6812,Z2150,Z2150⟩,⟨(R Z3050 u124 124),(R Z7612 u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4836 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1492 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z7000 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5266,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7208 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3725⟩,⟨⟨Z1030,Z5430,Z1030,Z1030⟩,⟨Z1863,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1863,Z1863⟩,⟨(R u118 Z2778 118),(R Z7375 u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4706,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1370,Z5645,Z1370,Z1370⟩,⟨Z2192,(R Z6841 u108 108),Z2192,Z2192⟩,⟨(R Z3235 u64 64),(R (R Z7646 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4865 u60 60) u72 72) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5854 u60 60) u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,Z7047,Z2382,Z2382⟩,⟨Z3503,(R (R Z7781 u64 64) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z920,Z5306,Z920,Z920⟩,⟨Z1756,(R (R (R Z6248 u24 24) u75 75) u88 88),Z1756,Z1756⟩,⟨Z2575,Z7249,Z2575,Z2575⟩,Z3793⟩,⟨⟨(R u93 Z1088 93),Z5471,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u118 Z1956 118),(R Z6544 u108 108),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u120 (R u118 Z2868 118) 120),(R (R Z7501 u24 24) u88 88),(R u120 (R u118 Z2868 118) 120),(R u120 (R u118 Z2868 118) 120)⟩,Z4262⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4782 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1412 u75 75),(R (R Z5699 u60 60) u124 124),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2241 u75 75),(R (R Z6889 u24 24) u88 88),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u120 Z3310 120),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u76 Z489 76),Z5195,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1565 29),Z5996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3582,(R (R Z7831 u64 64) u108 108),Z3582,Z3582⟩⟩,⟨⟨Z960,Z5347,Z960,Z960⟩,⟨Z1815,Z6396,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R (R Z7313 u75 75) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3878⟩,⟨⟨(R Z1172 u24 24),Z5508,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1996 39),(R Z6602 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2939 113),(R Z7532 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4370⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27526 ok27526)
