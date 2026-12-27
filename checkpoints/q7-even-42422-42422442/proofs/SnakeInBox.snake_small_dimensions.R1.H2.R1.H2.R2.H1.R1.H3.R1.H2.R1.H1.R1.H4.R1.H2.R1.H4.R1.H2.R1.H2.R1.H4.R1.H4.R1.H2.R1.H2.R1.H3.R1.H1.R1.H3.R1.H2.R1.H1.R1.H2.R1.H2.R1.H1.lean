import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23469 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080969471201927232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239992635415) (lf 9371810776238875213870) (lf 30239992635415) (lf 30239992635415)) (node (lf 186924762071122) (lf 114358605185036) (lf 186924762071122) (lf 186924762071122)) (lf 8121131123)) (node (node (lf 9814001136676590682123) (lf 1144013269854748688) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 4362592311) (lf 864791189248278582) (lf 4362592311) (lf 4362592311)) (node (lf 122060556353738) (lf 127554489745446) (lf 122060556353738) (lf 122060556353738)) (lf 1121531563521933528)) (node (node (lf 2326588) (lf 7895990182247599030312) (lf 2326588) (lf 2326588)) (node (lf 44535120453641) (lf 9150666030031676768320) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 118761215164496) (lf 7449927719) (lf 7449927719)) (lf 3457325)) (node (node (lf 3154468875) (lf 9150404810258172526636) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301325) (lf 8707493781512778776584) (lf 121510062301325) (lf 121510062301325)) (lf 132507057823917) (lf 3309923))) (node (node (node (lf 4630585349) (lf 138546787237955) (lf 4630585349) (lf 4630585349)) (node (lf 12953510069) (lf 8855446057362144362542) (lf 12953510069) (lf 12953510069)) (node (lf 119311441649815) (lf 1163278) (lf 119311441649815) (lf 119311441649815)) (lf 1135043461982863540)) (node (node (lf 112711552835717) (lf 1116998268757737488) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028284) (lf 7896125297933001785398) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827031) (lf 127557845188696) (lf 1827031) (lf 1827031)) (lf 14093884494345342271550)) (node (node (lf 1351717) (lf 9150449844055423057960) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 963882476215320652) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 9003074085033454960744) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 130303739076749) (lf 8855355984270085161004) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 7674593206973476683784) (lf 43435743043599) (lf 43435743043599)) (lf 62129856700463) (lf 3277175))) (node (node (node (lf 2617319431) (lf 1144006672784883728) (lf 2617319431) (lf 2617319431)) (node (lf 499763) (lf 864790089736650804) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 1228822) (lf 5973401673) (lf 5973401673)) (lf 140204444672183)) (node (node (lf 1224988445433233416) (lf 1144026463994478608) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 7969930296323065118788) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 56628540203047) (lf 9298122875837170237480) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 9372081008709192351820) (lf 128107668906121) (lf 128107668906121)) (lf 132506789159081) (lf 3490125)) (node (node (lf 131404458745999) (lf 9371954890327439704108) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434513) (lf 8707745983091911983112) (lf 62127843434513) (lf 62127843434513)) (lf 1144046262788374702) (lf 3359103))) (node (node (node (lf 1122313) (lf 864786790262095888) (lf 1122313) (lf 1122313)) (node (lf 532541) (lf 1135006070466002996) (lf 532541) (lf 532541)) (node (lf 136903762043081) (lf 8707908128071660404772) (lf 136903762043081) (lf 136903762043081)) (lf 9372058511608756486326)) (node (node (lf 5838921751) (lf 1117024657037197328) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 9150503900445091135552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 8707800060372300988486) (lf 6778560549) (lf 6778560549)) (lf 3522841)) (node (node (lf 57727112241189) (lf 9150368781461153497132) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 9371954913417183887446) (lf 42336231399437) (lf 42336231399437)) (lf 68726792478765) (lf 3490135)) (node (node (lf 16308920467) (lf 7084369475098456277038) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 9076734907762302648328) (lf 132506252353737) (lf 132506252353737)) (lf 132507124990184) (lf 139646432993296)))) (node (node (node (node (lf 1335429) (lf 918844280247222339) (lf 1335429) (lf 1335429)) (node (lf 11437512780695877238806) (lf 7896125293534955274286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 114358605185036) (lf 48934106488855) (lf 48934106488855)) (lf 8121131061)) (node (node (lf 13624270987) (lf 100060793061392) (lf 13624270987) (lf 13624270987)) (node (lf 8523341879) (lf 9150449851752004452406) (lf 8523341879) (lf 8523341879)) (node (lf 138553499295948) (lf 1605700) (lf 138553499295948) (lf 138553499295948)) (lf 208915598770236)) (node (node (lf 1826959) (lf 7896017203845363302440) (lf 1826959) (lf 1826959)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 129756331606096) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 15772000427) (lf 864785691690139692) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 7305550239107557474312) (lf 130306960629901) (lf 130306960629901)) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 9463472261) (lf 1144031961552699427) (lf 9463472261) (lf 9463472261)) (node (lf 16711688375) (lf 9298239972726016966702) (lf 16711688375) (lf 16711688375)) (node (lf 135804116164759) (lf 7969885230639977381902) (lf 135804116164759) (lf 135804116164759)) (lf 2023543)) (node (node (lf 112161729912964) (lf 109956397858832) (lf 112161729912964) (lf 112161729912964)) (node (lf 21475369022) (lf 9371864823832450269238) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 1900648) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140203706269886)) (node (node (lf 88255274414891845003001860) (lf 8265042157312772997160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 1144026463994495052) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 135256305746036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506497)) (node (node (lf 1062952877763674252) (lf 963864884029276204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 108860778528776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438291535) (lf 3424633))) (node (node (node (lf 2617434119) (lf 864785690750451728) (lf 2617434119) (lf 2617434119)) (node (lf 417835) (lf 8265042163909842763828) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 114359276273686) (lf 6510288983) (lf 6510288983)) (lf 140204310421719)) (node (node (lf 1225023080250834952) (lf 136347495546896) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97926681079912863791333380) (lf 9372080996614564446262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9002947964452679057476) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 100617059377319) (lf 9298167911833444024360) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262138234951729288) (lf 1135024762163740750) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150634525732254580904) (lf 3457359)) (node (node (lf 1071961176664260750) (lf 9298276000423524368428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 7674737322161552801800) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946281) (lf 3473791))) (node (node (node (lf 2751602697) (lf 1080959575597105168) (lf 2751602697) (lf 2751602697)) (node (lf 8389107765) (lf 9298122882434240004148) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570696) (lf 114360350015526) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440295513)) (node (node (lf 12282159239) (lf 1144050653250650128) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575462789314) (lf 1008911876090347584) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 114362497499206) (lf 15638241445) (lf 15638241445)) (lf 3473693)) (node (node (lf 11342766245) (lf 810742496161595436) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 9372062999808240975958) (lf 59928551661581) (lf 59928551661581)) (lf 68726792429613) (lf 3490139)) (node (node (lf 1387172460931489842) (lf 8264961095818015064110) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 131956429430984) (lf 118756383326216) (lf 131956429430984) (lf 131956429430984)) (lf 7986913395) (lf 864785690951942188)))) (node (node (node (node (lf 1335431) (lf 1117002666804314179) (lf 1335431) (lf 1335431)) (node (lf 12819292327) (lf 1116988373153202222) (lf 12819292327) (lf 12819292327)) (node (lf 103366625961301253300994070) (lf 127552744914956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905641320629)) (node (node (lf 3020005387) (lf 1116992771199516688) (lf 3020005387) (lf 3020005387)) (node (lf 17114341567) (lf 900819986267308086) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 135253218738246) (lf 8523620447) (lf 8523620447)) (lf 139104597409980)) (node (node (lf 303139) (lf 8264961092519480180776) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 1117002666804363336) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 8707908156658962727000) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 1417261) (lf 9298023798844391161900) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 82472499068936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 1155205) (lf 1135043453861691459) (lf 1155205) (lf 1155205)) (node (lf 16711590057) (lf 9372080992216517935150) (lf 16711590057) (lf 16711590057)) (node (lf 9076798002144061571270) (lf 8781623034677966864398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440148023)) (node (node (lf 81605370723237347941498886) (lf 1117002666804314128) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 565315) (lf 1116992771199713334) (lf 565315) (lf 565315)) (node (lf 15101321433) (lf 1998964) (lf 15101321433) (lf 15101321433)) (lf 3219847)) (node (node (lf 99517413499013) (lf 9150503887250951602216) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 9371909871923351961676) (lf 128106595147913) (lf 128106595147913)) (lf 136904835915977) (lf 3195205)) (node (node (lf 61026049777679) (lf 1144008871808450604) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 129751499767816) (lf 53331750412365) (lf 53331750412365)) (lf 132507192090799) (lf 3219847))) (node (node (node (lf 11208302727) (lf 963864884028997648) (lf 11208302727) (lf 11208302727)) (node (lf 1548459) (lf 7896125296833490157620) (lf 1548459) (lf 1548459)) (node (lf 794713) (lf 91270471270436) (lf 794713) (lf 794713)) (lf 140204310323383)) (node (node (lf 14161207443) (lf 1080981565829988368) (lf 14161207443) (lf 14161207443)) (node (lf 918844288368394372) (lf 8265042170506912530496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 8707836088069808390212) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 127005875364007) (lf 9372080988917983051816) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 1117024657037197390) (lf 5302231115) (lf 5302231115)) (lf 16040960235) (lf 3375445)) (node (node (lf 3557187603) (lf 7084360467899201519662) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 9002902895471056437256) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792662171728) (lf 105557613084688))) (node (node (node (lf 110512261111943) (lf 864790088797028368) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953559221) (lf 9298167918430513791028) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 134151559610406) (lf 680011) (lf 680011)) (lf 1693419988130267224)) (node (node (lf 5972877321) (lf 7084324435803647606824) (lf 5972877321) (lf 5972877321)) (node (lf 1035945575395639430) (lf 1144019866924728384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 118760544075846) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 11342749833) (lf 9297969755648862617644) (lf 11342749833) (lf 11342749833)) (node (lf 12249124496039062568972) (lf 9298276029010826690656) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104396091627) (lf 3408225)) (node (node (lf 16443154611) (lf 7379562416274619760686) (lf 16443154611) (lf 16443154611)) (node (lf 16309215443) (lf 127552476479496) (lf 16309215443) (lf 16309215443)) (lf 16443662547) (lf 900819985864613942)))) (node (node (node (node (lf 1597587) (lf 1144026463994478659) (lf 1597587) (lf 1597587)) (node (lf 16577388695) (lf 8855401021365870575662) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748119) (lf 91268994875406) (lf 119311441748119) (lf 119311441748119)) (lf 136905641205941)) (node (node (lf 3020005381) (lf 918839882200645648) (lf 3020005381) (lf 3020005381)) (node (lf 1564847) (lf 9150485880549023481910) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 129756331606096) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 1351843) (lf 7527136365566029725736) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 9150666034429723279432) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 129756868477016) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806791) (lf 8707538817509052563464) (lf 61028331806791) (lf 61028331806791)) (lf 9298240007367613317292) (lf 3506545))) (node (node (node (lf 1613957) (lf 92364211552272) (lf 1613957) (lf 1613957)) (node (lf 136351657132200) (lf 7896026217641687826484) (lf 136351657132200) (lf 136351657132200)) (node (lf 9076798002144061472918) (lf 114359276273686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204444672243)) (node (node (lf 9346855575561) (lf 1008918473160097808) (lf 9346855575561) (lf 9346855575561)) (node (lf 1614019) (lf 9150548930943806783542) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 8560181070686570725444) (lf 15101272273) (lf 15101272273)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 1116985074618318888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (lf 136904835899593) (lf 3375433)) (node (node (lf 11142328850567594819598) (lf 9371909854331165917228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434569) (lf 7305793433487435923464) (lf 62127843434569) (lf 62127843434569)) (lf 140203773485231) (lf 3441021))) (node (node (node (lf 11208417415) (lf 1135001672419213328) (lf 11208417415) (lf 11208417415)) (node (lf 104466222563498) (lf 9371864822732938641460) (lf 104466222563498) (lf 104466222563498)) (node (lf 8120967257) (lf 127554355527716) (lf 8120967257) (lf 8120967257)) (lf 9372063017957968363702)) (node (node (lf 1474692) (lf 1080987063388209168) (lf 1474692) (lf 1474692)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 127556503011396) (lf 7852630117) (lf 7852630117)) (lf 3162391)) (node (node (lf 8486322021408760414342) (lf 7527055302971760164908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 1144050653250650190) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040943787) (lf 3539285)) (node (node (lf 12148170899) (lf 8855247898978539700270) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487312) (lf 8560226073697495678984) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192107217) (lf 117653516083216))) (node (node (node (lf 900812293645844612) (lf 1008905279020367888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16980091061) (lf 9372062981116543303732) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 114360350015526) (lf 1810635) (lf 1810635)) (lf 16712130777)) (node (node (lf 153937533648904) (lf 9150359772062875484200) (lf 153937533648904) (lf 153937533648904)) (node (lf 57729259987013) (lf 9371909865326282195008) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 129755660517446) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 1044928033423917192) (lf 7527091331768779194412) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 9372081028500401651824) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725) (lf 3514795)) (node (node (lf 16443220149) (lf 8265006131814288850990) (lf 16443220149) (lf 16443220149)) (node (lf 5973368901) (lf 134149546344456) (lf 5973368901) (lf 5973368901)) (lf 16309182643) (lf 900825483422752832))))) (node (node (node (node (node (lf 1106053) (lf 1116998268757762112) (lf 1106053) (lf 1106053)) (node (lf 65424633159703) (lf 7896107279136445759534) (lf 65424633159703) (lf 65424633159703)) (node (lf 186924762071108) (lf 118756651761676) (lf 186924762071108) (lf 186924762071108)) (lf 68727329415221)) (node (node (lf 9597722763) (lf 864791188308672528) (lf 9597722763) (lf 9597722763)) (node (lf 4362592303) (lf 7896071254737473241142) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 114362363281476) (lf 15101305037) (lf 15101305037)) (lf 2072701)) (node (node (lf 19059408908) (lf 8264925063722461151272) (lf 19059408908) (lf 19059408908)) (node (lf 57730333745223) (lf 9298239982621621616704) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 8707908152260916215888) (lf 7986798663) (lf 7986798663)) (lf 3359023)) (node (node (lf 7181033515) (lf 9297978762848117375020) (lf 7181033515) (lf 7181033515)) (node (lf 130306960629957) (lf 9076428662987640897544) (lf 130306960629957) (lf 130306960629957)) (lf 139104396091597) (lf 3342691))) (node (node (node (lf 2483134469) (lf 139646433083459) (lf 2483134469) (lf 2483134469)) (node (lf 12282405033) (lf 9150593962542034059310) (lf 12282405033) (lf 12282405033)) (node (lf 135804250415255) (lf 7305793436785970806798) (lf 135804250415255) (lf 135804250415255)) (lf 1117027414004498612)) (node (node (lf 94567463469188) (lf 1135012667535654928) (lf 94567463469188) (lf 94567463469188)) (node (lf 175926223028284) (lf 8855355989767643299894) (lf 175926223028284) (lf 175926223028284)) (node (lf 2089183) (lf 129756868477016) (lf 2089183) (lf 2089183)) (lf 140204243271902)) (node (node (lf 29140078370853) (lf 9298023796645367906344) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 1080976068271784012) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 134155988795496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193)) (node (node (lf 846771849111306380) (lf 9150503889449974857772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 8707610875103090622472) (lf 61028197523471) (lf 61028197523471)) (lf 69826438324303) (lf 3342711))) (node (node (node (lf 4764803079) (lf 783720896249823248) (lf 4764803079) (lf 4764803079)) (node (lf 499755) (lf 7896071253637961613364) (lf 499755) (lf 499755)) (node (lf 8120901719) (lf 7674728322658879438870) (lf 8120901719) (lf 8120901719)) (lf 136905775440087)) (node (node (lf 10035389073414974177288) (lf 117653516173328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 5167980613) (lf 9298167919530025418806) (lf 5167980613) (lf 5167980613)) (node (lf 1925349) (lf 8560226106682844512324) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 9371909852132142661672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 1008923970718318670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063176) (lf 3539277)) (node (node (lf 855780147877691534) (lf 9150666019036560490540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 9002893888271801679880) (lf 53331750395977) (lf 53331750395977)) (lf 1144046262788341934) (lf 3383707))) (node (node (node (lf 1140924423) (lf 918829986595848208) (lf 1140924423) (lf 1140924423)) (node (lf 8389140541) (lf 1144013269854961716) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930377) (lf 127554355527716) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 10256777044238822162438) (lf 1135039055815114768) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98531217821735768159698950) (lf 9298077853035035983936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 8781587036667273412678) (lf 15906709733) (lf 15906709733)) (lf 3375389)) (node (node (lf 57727112241161) (lf 9297942734051098345516) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 9298239994716249522262) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930637) (lf 3359067)) (node (node (lf 8929043885775664726162) (lf 7379517380278345973806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 114358336749576) (lf 123159329734856) (lf 123159329734856)) (lf 132507124990160) (lf 1008898686447255592)))) (node (node (node (node (lf 1597573) (lf 109956397858883) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503480342) (lf 8265060175009817395246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426915254295) (lf 8707836057283482812428) (lf 65426915254295) (lf 65426915254295)) (lf 68727329300533)) (node (node (lf 13624500363) (lf 963870381587218448) (lf 13624500363) (lf 13624500363)) (node (lf 8523341871) (lf 9298023804341949300790) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 114362497499206) (lf 1826911) (lf 1826911)) (lf 1711436585663037500)) (node (node (lf 122058542596238) (lf 9297969753449839362088) (lf 122058542596238) (lf 122058542596238)) (node (lf 57729796874309) (lf 9372081002112122585152) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 130855843250256) (lf 16577798375) (lf 16577798375)) (lf 3522869)) (node (node (lf 11745452171) (lf 7896071249239915102252) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 7674485120582419595272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590573) (lf 3195245))) (node (node (node (lf 1122437) (lf 1135030264486920288) (lf 1122437) (lf 1122437)) (node (lf 16711606441) (lf 9372026949020989390894) (lf 16711606441) (lf 16711606441)) (node (lf 135804653068487) (lf 9076689875064563744782) (lf 135804653068487) (lf 135804653068487)) (lf 66528440377399)) (node (node (lf 1171471) (lf 963880277192015888) (lf 1171471) (lf 1171471)) (node (lf 21475369020) (lf 963870381587415094) (lf 21475369020) (lf 21475369020)) (node (lf 193520556818520) (lf 1933420) (lf 193520556818520) (lf 193520556818520)) (lf 1148553160883421374)) (node (node (lf 99517413531813) (lf 918826688195428392) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 8265105227498765598796) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803303) (lf 3522881)) (node (node (lf 8707709974640019669132) (lf 1080958476085739564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 114358336749576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291503) (lf 3449251))) (node (node (node (lf 4765048839) (lf 900814488306286608) (lf 4765048839) (lf 4765048839)) (node (lf 1414164371881738282) (lf 9150485879449511854132) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 5973401673) (lf 8707836062781040951318) (lf 5973401673) (lf 5973401673)) (lf 140204310421687)) (node (node (lf 1237139) (lf 138546787237904) (lf 1237139) (lf 1237139)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 9076734940747651481668) (lf 1990891) (lf 1990891)) (lf 3211535)) (node (node (lf 96218610196615) (lf 9371954888128416448552) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769480) (lf 1144031961552699470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052579047833768) (lf 3539279)) (node (node (lf 1071961176664227982) (lf 9372062976718496792620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 7969885227341442498568) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946257) (lf 3506559))) (node (node (node (lf 4899086345) (lf 1116988373152940048) (lf 4899086345) (lf 4899086345)) (node (lf 499757) (lf 9371909858729212428340) (lf 499757) (lf 499757)) (node (lf 136354476007624) (lf 127554489745446) (lf 136354476007624) (lf 136354476007624)) (lf 66528306077785)) (node (node (lf 14429642887) (lf 1144052852273938448) (lf 14429642887) (lf 14429642887)) (node (lf 963880284776317062) (lf 1080969471202017344) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 8560262136579375169606) (lf 16443613413) (lf 16443613413)) (lf 3490077)) (node (node (lf 128104447402149) (lf 7896017206044386557996) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124497688531386436) (lf 9372081014206750490710) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 68726792233005) (lf 3539291)) (node (node (lf 1387172460931489828) (lf 9150404811357684154414) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1728595) (lf 8707908112678497615880) (lf 1728595) (lf 1728595)) (lf 7986896979) (lf 918828887084204067)))) (node (node (node (node (lf 1597575) (lf 1135017065582231619) (lf 1597575) (lf 1597575)) (node (lf 16577454263) (lf 1135002771931119662) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151126) (lf 129751768203276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576181)) (node (node (lf 3020038157) (lf 1135007169977434128) (lf 3020038157) (lf 3020038157)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 1622086) (lf 6376054863) (lf 6376054863)) (lf 139104597278908)) (node (node (lf 319523) (lf 9297978760649094119464) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 127557845188696) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 59926403915789) (lf 9371810775139363586092) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 7231799291609604079624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167084) (lf 3408241))) (node (node (node (lf 11074117765) (lf 1144050653250650179) (lf 11074117765) (lf 11074117765)) (node (lf 16711688361) (lf 7379517383576880857140) (lf 16711688361) (lf 16711688361)) (node (lf 8191327264458147414166) (lf 118756785979406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 69826975260759)) (node (node (lf 11745222795) (lf 1144024264971190288) (lf 11745222795) (lf 11745222795)) (node (lf 581699) (lf 1135007169977630774) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 2015350) (lf 15101321425) (lf 15101321425)) (lf 3293443)) (node (node (lf 125906229502117) (lf 9371864816135868874792) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 8855446073854818779212) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803301) (lf 3162439)) (node (node (lf 11142112669538808283150) (lf 8855401020266358947884) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434573) (lf 130851011411976) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735783) (lf 3375485))) (node (node (node (lf 13355786375) (lf 1008900880973791248) (lf 13355786375) (lf 13355786375)) (node (lf 1564851) (lf 8855355988668131672116) (lf 1564851) (lf 1564851)) (node (lf 729161) (lf 8707610890496253411364) (lf 729161) (lf 729161)) (lf 140204310192311)) (node (node (lf 1196164) (lf 1117010363385823248) (lf 1196164) (lf 1196164)) (node (lf 8412634141899923931268) (lf 8855337980866691924032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 118760409858116) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 6715398561535624495238) (lf 6641611587432091074604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7181295691) (lf 1135039055815114830) (lf 7181295691) (lf 7181295691)) (lf 15906726091) (lf 3391829)) (node (node (lf 3691405331) (lf 7527082325669036064814) (lf 3691405331) (lf 3691405331)) (node (lf 62127843385361) (lf 9076689871766028861448) (lf 62127843385361) (lf 62127843385361)) (lf 1657386792662138960) (lf 109955995164688))) (node (node (node (lf 110512261111941) (lf 918833285130780688) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953559213) (lf 9298239976024551850036) (lf 12953559213) (lf 12953559213)) (node (lf 190221820510282) (lf 1359910) (lf 190221820510282) (lf 190221820510282)) (lf 136905775554777)) (node (node (lf 18790662152) (lf 7527046293573482151976) (lf 18790662152) (lf 18790662152)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 8707908146763358076998) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 15637749925) (lf 9371756731943835041836) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 9372063005305799114848) (lf 114912724082885) (lf 114912724082885)) (lf 132507057873101) (lf 3440993)) (node (node (lf 16443154611) (lf 7527136368864564609070) (lf 16443154611) (lf 16443154611)) (node (lf 14430134419) (lf 9003074032256896827400) (lf 14430134419) (lf 14430134419)) (lf 16443662515) (lf 100060793167926)))) (node (node (node (node (lf 7158066364012550996100) (lf 117653516173347) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135801968418967) (lf 9150548926545760272430) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 114358739402766) (lf 122610110881991) (lf 122610110881991)) (lf 139104664461493)) (node (node (lf 5167751181) (lf 105558351282192) (lf 5167751181) (lf 5167751181)) (node (lf 17114325167) (lf 9298059833138968330294) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 130855843250256) (lf 17114603743) (lf 17114603743)) (lf 1720444884563640414)) (node (node (lf 1368227) (lf 7896071247040891846696) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 9298239987019668127816) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 130856380121176) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 130303739125925) (lf 918828887218683948) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 90169080578056) (lf 44535523106831) (lf 44535523106831)) (lf 1957999) (lf 3539313))) (node (node (node (lf 13221798021) (lf 1008898681950502928) (lf 13221798021) (lf 13221798021)) (node (lf 136352328237224) (lf 9297978767246163886132) (lf 136352328237224) (lf 136352328237224)) (node (lf 9076798001593970114710) (lf 118757322850326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775538391)) (node (node (lf 44531361898509) (lf 1080976068271767568) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630403) (lf 9298122883533751631926) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 9002902928456405270596) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3482023)) (node (node (lf 1368103) (lf 1144006672785195048) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 9372026965513663807564) (lf 128107668971721) (lf 128107668971721)) (lf 128108474212521) (lf 3457353)) (node (node (lf 131403384971431) (lf 8855446056262632734764) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523123217) (lf 7674728314962298044424) (lf 44535523123217) (lf 44535523123217)) (lf 140203773452463) (lf 3473789))) (node (node (node (lf 13355901063) (lf 1144008871808172048) (lf 13355901063) (lf 13355901063)) (node (lf 1548349) (lf 963869282075787316) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1343524) (lf 8120901705) (lf 8120901705)) (lf 9372063017957968232630)) (node (node (lf 1237015) (lf 1117015860944044048) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 918839882334961728) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 129755526299716) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 8486322024707295297670) (lf 783720898397323308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1144052852273938510) (lf 1679437) (lf 1679437)) (lf 15772246187) (lf 3359063)) (node (node (lf 16308936883) (lf 9150395804158429397038) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 8707800026287440527368) (lf 123709085556937) (lf 123709085556937)) (lf 132507192074449) (lf 123151745048592))) (node (node (node (lf 109962438189190) (lf 1080962874132037648) (lf 109962438189190) (lf 109962438189190)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 8707836071577133973542) (lf 1827027) (lf 1827027)) (lf 16712114409)) (node (node (lf 18791202824) (lf 9297933724652820332584) (lf 18791202824) (lf 18791202824)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 135253218738246) (lf 7986815079) (lf 7986815079)) (lf 3260711)) (node (node (lf 1400875) (lf 819749695416352812) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 9372081032898448162936) (lf 130305886871693) (lf 130305886871693)) (lf 130307900154029) (lf 3539297)) (node (node (lf 1482917) (lf 8855301942174068244526) (lf 1482917) (lf 1482917)) (node (lf 7852417093) (lf 135249057988616) (lf 7852417093) (lf 7852417093)) (lf 1108019665060905138) (lf 918839882200670272))))) (node (node (node (node (node (lf 1138821) (lf 1135012667535679552) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578662) (lf 9150485876150976970798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1146892) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 13624254603) (lf 900819985864507408) (lf 13624254603) (lf 13624254603)) (node (lf 8523358271) (lf 8265006136212335362102) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 118760409858116) (lf 16980386013) (lf 16980386013)) (lf 208915598835820)) (node (node (lf 19059408908) (lf 9150368779262130241576) (lf 19059408908) (lf 19059408908)) (node (lf 48933166964745) (lf 9372026958916594040896) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 9076843033735778336848) (lf 7986798631) (lf 7986798631)) (lf 3457327)) (node (node (lf 11745468587) (lf 7379562415175108132908) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 78074452492296) (lf 121509793800333) (lf 121509793800333)) (lf 139104396091565) (lf 3178857))) (node (node (node (lf 4630618117) (lf 1117010363385823299) (lf 4630618117) (lf 4630618117)) (node (lf 16711606453) (lf 9298167915131978907694) (lf 16711606453) (lf 16711606453)) (node (lf 135804116164807) (lf 7674728318260832927758) (lf 135804116164807) (lf 135804116164807)) (lf 1135041812513980596)) (node (node (lf 112159649513604) (lf 1144019866924613648) (lf 112159649513604) (lf 112159649513604)) (node (lf 175926223028284) (lf 9150503894947532996662) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 135254426697816) (lf 1843297) (lf 1843297)) (lf 140204243271870)) (node (node (lf 29139809902597) (lf 9371810772940340330536) (lf 29139809902597) (lf 29139809902597)) (node (lf 110514274869385) (lf 1117004865827618892) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 135255500439656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440961)) (node (node (lf 1062952877763674276) (lf 9298077842039919706156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 91268592222216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438324271) (lf 3375481))) (node (node (node (lf 2617368583) (lf 810742494416699408) (lf 2617368583) (lf 2617368583)) (node (lf 516147) (lf 8855301945472603127860) (lf 516147) (lf 516147)) (node (lf 729175) (lf 8560172038198548529174) (lf 729175) (lf 729175)) (lf 136905775440055)) (node (node (lf 1225023080250851340) (lf 123151745400848) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 6778626117) (lf 9371954895824997842998) (lf 6778626117) (lf 6778626117)) (node (lf 1990885) (lf 8707800059272789360708) (lf 1990885) (lf 1990885)) (lf 3358987)) (node (node (lf 88859811120682653817520134) (lf 8855446054063609479208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1080981565829988430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579048063144) (lf 3359055)) (node (node (lf 1071961176664260774) (lf 9298239971626505338924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418185) (lf 9076680864566774104072) (lf 62127843418185) (lf 62127843418185)) (lf 1144045712696983726) (lf 3408255))) (node (node (node (lf 4899020807) (lf 95662746484752) (lf 4899020807) (lf 4899020807)) (node (lf 4094074925) (lf 8855401024664405458996) (lf 4094074925) (lf 4094074925)) (node (lf 136354476007638) (lf 107763280150566) (lf 136354476007638) (lf 136354476007638)) (lf 66528440393833)) (node (node (lf 12282159251) (lf 1144046255204073488) (lf 12282159251) (lf 12282159251)) (node (lf 127008023060679) (lf 9371864829330008408128) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9002947965552190685254) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 57727112224777) (lf 9371729710346070769708) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 9372026971011221946454) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930605) (lf 3391835)) (node (node (lf 1482805) (lf 819750794927980590) (lf 1482805) (lf 1482805)) (node (lf 131955422757064) (lf 8560262102494514708488) (lf 131955422757064) (lf 131955422757064)) (lf 132507124957392) (lf 1008898681950724136)))) (node (node (node (node (lf 1138823) (lf 963880277192015939) (lf 1138823) (lf 1138823)) (node (lf 12282388647) (lf 963865983540903982) (lf 12282388647) (lf 12282388647)) (node (lf 65426780905495) (lf 118756651761676) (lf 65426780905495) (lf 65426780905495)) (lf 8389566517)) (node (node (lf 909820592747806859) (lf 1008906378532012048) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953575599) (lf 9371810780636921724982) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 118760544075846) (lf 6510338135) (lf 6510338135)) (lf 139104664527037)) (node (node (lf 1843393) (lf 7527091329569755938856) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 918844280381472840) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 134154378182736) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 15772016811) (lf 8855301941074556616748) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 8781289765007005958152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307497500845) (lf 3244397))) (node (node (node (lf 11074084997) (lf 1144037463741677664) (lf 11074084997) (lf 11074084997)) (node (lf 12953493673) (lf 9298276001523035996206) (lf 12953493673) (lf 12953493673)) (node (lf 122609976533143) (lf 9076734911060837531662) (lf 122609976533143) (lf 122609976533143)) (lf 69827109511255)) (node (node (lf 43433863553039) (lf 1008916274136809488) (lf 43433863553039) (lf 43433863553039)) (node (lf 1581247) (lf 1008906378532208694) (lf 1581247) (lf 1581247)) (node (lf 193520556818512) (lf 135255903092846) (lf 193520556818512) (lf 193520556818512)) (lf 3187075)) (node (node (lf 95119098552453) (lf 7896125290236420390952) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906183) (lf 8855401037858544992332) (lf 128107668906183) (lf 128107668906183)) (lf 132506789404873) (lf 3547567)) (node (node (lf 1062952877763625100) (lf 1116987273641574444) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 118756383326216) (lf 1712209) (lf 1712209)) (lf 69826438094895) (lf 3539321))) (node (node (node (lf 9597689991) (lf 918828887084204048) (lf 9597689991) (lf 9597689991)) (node (lf 1564861) (lf 9298059832039456702516) (lf 1564861) (lf 1564861)) (node (lf 8120901719) (lf 8707908120375079010326) (lf 8120901719) (lf 8120901719)) (lf 135805995245751)) (node (node (lf 1728659) (lf 139646433083408) (lf 1728659) (lf 1728659)) (node (lf 112713432342661) (lf 900825483825446976) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 114362363281476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244303)) (node (node (lf 127005338443943) (lf 9298275998224501112872) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443753096) (lf 1117015860944044110) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150666052578913616040) (lf 3178833)) (node (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 8560181037701221892104) (lf 62127843418129) (lf 62127843418129)) (lf 62129856913489) (lf 3539327))) (node (node (node (lf 4899282953) (lf 1135002771930857488) (lf 4899282953) (lf 4899282953)) (node (lf 8389107757) (lf 8855446060660679245876) (lf 8389107757) (lf 8389107757)) (node (lf 778323) (lf 129753513033766) (lf 778323) (lf 778323)) (lf 1693419988264583256)) (node (node (lf 14429905047) (lf 6641602578033813061672) (lf 14429905047) (lf 14429905047)) (node (lf 1035937878814244998) (lf 1116998268757852224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 8781623065464292442182) (lf 15906676933) (lf 15906676933)) (lf 3522845)) (node (node (lf 11342766217) (lf 8855247897879028072492) (lf 11342766217) (lf 11342766217)) (node (lf 12248998395249496195084) (lf 9150666047623862812768) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 110016382146554406048989228) (lf 3318163)) (node (node (lf 12148170917) (lf 9297978763947629002798) (lf 12148170917) (lf 12148170917)) (node (lf 712787) (lf 9003056017858387312648) (lf 712787) (lf 712787)) (lf 13651122103080490516530) (lf 963864884028997667)))) (node (node (node (node (lf 1204363) (lf 1144024264971190339) (lf 1204363) (lf 1204363)) (node (lf 12282290327) (lf 1144009971320078382) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038389123694614) (lf 134149814779916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104933028069)) (node (node (lf 5167521805) (lf 1144014369366392848) (lf 5167521805) (lf 5167521805)) (node (lf 1564855) (lf 8265042165009354391606) (lf 1564855) (lf 1564855)) (node (lf 8523604055) (lf 118761215164496) (lf 8523604055) (lf 8523604055)) (lf 139104060407996)) (node (node (lf 352291) (lf 9371765736944066543656) (lf 352291) (lf 352291)) (node (lf 57730333810761) (lf 9371909869724328706120) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 8781713147352444665944) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 11068316684945203691532) (lf 7527172396562072010796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 7674521149379438624776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368015970476) (lf 3457393))) (node (node (node (lf 13221601413) (lf 1144052852273938499) (lf 13221601413) (lf 13221601413)) (node (lf 105565331554472) (lf 7527091336166825705524) (lf 105565331554472) (lf 105565331554472)) (node (lf 9076798002144061571222) (lf 135249460641806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826975031351)) (node (node (lf 11745222791) (lf 112155421147152) (lf 11745222791) (lf 11745222791)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 7674737355146901635140) (lf 15101305049) (lf 15101305049)) (lf 3326211)) (node (node (lf 8412490009117514285188) (lf 963862685006020648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 9298167931624653324364) (lf 128107668906181) (lf 128107668906181)) (lf 132506789388489) (lf 3211591)) (node (node (lf 11142328850567594852390) (lf 9150548925446248644652) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523155985) (lf 135249057988616) (lf 44535523155985) (lf 44535523155985)) (lf 132507192058031) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1080958476085461008) (lf 11208351879) (lf 11208351879)) (node (lf 1564843) (lf 9150503893848021368884) (lf 1564843) (lf 1564843)) (node (lf 991321) (lf 108862657576996) (lf 991321) (lf 991321)) (lf 135805189939383)) (node (node (lf 1474706) (lf 1135024762163740688) (lf 1474706) (lf 1474706)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 8707908145663846449220) (lf 7047258181) (lf 7047258181)) (lf 3490065)) (node (node (lf 8486322024707362447522) (lf 6715398563727063498796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 1144046255204073550) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3424597)) (node (node (lf 7717969971) (lf 810743595673223214) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192721) (lf 108860778528776) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792527921232) (lf 112155286855696))) (node (node (node (lf 92368171745412) (lf 98961281417232) (lf 92368171745412) (lf 92368171745412)) (node (lf 16980123837) (lf 9372026952319524274228) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 7674728331454972461094) (lf 1827037) (lf 1827037)) (lf 16712130805)) (node (node (lf 153937533648904) (lf 7895981175048344272936) (lf 153937533648904) (lf 153937533648904)) (node (lf 44535120453701) (lf 9150548936441364922432) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 9076843028238220197958) (lf 15369543845) (lf 15369543845)) (lf 3162407)) (node (node (lf 128104447385737) (lf 7084369473998944649260) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 9372081019704308629600) (lf 114912724082829) (lf 114912724082829)) (lf 132507057873069) (lf 3473761)) (node (node (lf 12685058213) (lf 864786791201767470) (lf 12685058213) (lf 12685058213)) (node (lf 16309182611) (lf 129751499767816) (lf 16309182611) (lf 16309182611)) (lf 16577880275) (lf 963870381587324982)))) (node (node (node (node (lf 872488965) (lf 117653516173379) (lf 872488965) (lf 872488965)) (node (lf 135801968320663) (lf 9298122879135705120814) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 118756785979406) (lf 122610110881943) (lf 122610110881943)) (lf 1135043461982863588)) (node (node (lf 81000834017446539126980612) (lf 963875879145439248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2089151) (lf 9371846809433940754486) (lf 2089151) (lf 2089151)) (node (lf 1843423) (lf 135253889826896) (lf 1843423) (lf 1843423)) (lf 1720444884563509310)) (node (node (lf 1400995) (lf 8265006128515753967656) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 9298276015816687157320) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 134154915053656) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 130303739125901) (lf 7896125292435443646508) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806735) (lf 8707601867903835865096) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574799) (lf 3506547))) (node (node (node (lf 1105927) (lf 1116985074618007568) (lf 1105927) (lf 1105927)) (node (lf 136352328220840) (lf 7379562419573154644020) (lf 136352328220840) (lf 136352328220840)) (node (lf 1777753) (lf 134150485868566) (lf 1777753) (lf 1777753)) (lf 140204444672231)) (node (node (lf 44531361898505) (lf 1117004865827602448) (lf 44531361898505) (lf 44531361898505)) (node (lf 1663171) (lf 9371909859828724056118) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 9076689904751377694788) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 30239724216359) (lf 8265105207707556298792) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 9298276018015710412876) (lf 119311039013001) (lf 119311039013001)) (lf 136905372803273) (lf 3391821)) (node (node (lf 131403384971407) (lf 9150593961442522431532) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192783) (lf 7969876220142187741192) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374758) (lf 3506557))) (node (node (node (lf 13356032135) (lf 810743593928343568) (lf 13356032135) (lf 13356032135)) (node (lf 4362575925) (lf 1080962874132250676) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 114360215797796) (lf 123709622509769) (lf 123709622509769)) (lf 9150697582724241866934)) (node (node (lf 3691175955) (lf 1135030259721961488) (lf 3691175955) (lf 3691175955)) (node (lf 47833655336967) (lf 7896125303430559924288) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 7969930297422576746566) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 1384489) (lf 7895990184446622285868) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (lf 1071986469458493610) (lf 3424599)) (node (node (lf 12282388627) (lf 9297969756748374245422) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 8781587002582412951560) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856721) (lf 123151745310736))) (node (node (node (lf 109962438189188) (lf 1116991671687872528) (lf 109962438189188) (lf 109962438189188)) (node (lf 1135012671898681516) (lf 7379562420672666271798) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827019) (lf 118758396592166) (lf 1827019) (lf 1827019)) (lf 16712114393)) (node (node (lf 19059408908) (lf 9371720700947792756776) (lf 19059408908) (lf 19059408908)) (node (lf 48933703852103) (lf 9298167925027583557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 8560262142076933308496) (lf 7047274567) (lf 7047274567)) (lf 3326247)) (node (node (lf 3154485291) (lf 7896026213243641315372) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 76974940848136) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091621) (lf 3162467)) (node (node (lf 16443154597) (lf 9150449847353957941294) (lf 16443154597) (lf 16443154597)) (node (lf 7852466245) (lf 78074720927756) (lf 7852466245) (lf 7852466245)) (lf 2007157) (lf 105558351306816))))) (node (node (node (node (node (lf 1204357) (lf 1144019866924638272) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 918829986730311726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254343) (lf 107761535320076) (lf 65426915254343) (lf 65426915254343)) (lf 68727597867061)) (node (node (lf 11476787339) (lf 918834384642424848) (lf 11476787339) (lf 11476787339)) (node (lf 4228309039) (lf 8855301946572114755638) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 127556503011396) (lf 16980353229) (lf 16980353229)) (lf 208915598835772)) (node (node (lf 1237135) (lf 9297942731852075089960) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 9298276011418640646208) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 127557308317776) (lf 6912794663) (lf 6912794663)) (lf 3522863)) (node (node (lf 11611234443) (lf 7527136367765052981292) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 7231763262812585050120) (lf 130305886822541) (lf 130305886822541)) (lf 132507057627309) (lf 3211625))) (node (node (node (lf 4630814725) (lf 1135024762163740739) (lf 4630814725) (lf 4630814725)) (node (lf 12953510057) (lf 9371954891426951331886) (lf 12953510057) (lf 12953510057)) (node (lf 118211661586583) (lf 7674737325460087685134) (lf 118211661586583) (lf 118211661586583)) (lf 1135043461982748852)) (node (node (lf 112161729912970) (lf 918844280247222288) (lf 112161729912970) (lf 112161729912970)) (node (lf 175926223028284) (lf 9298077847537477845046) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1769560) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204243140798)) (node (node (lf 88255274378863047984037892) (lf 7896107275837910876200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 1135019264605536332) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807751488355205487591464) (lf 135255768875116) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473729)) (node (node (lf 1062944631225090188) (lf 9371864818334892130348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100948774286038799349235726) (lf 107761266884616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 61030076637231) (lf 3408249))) (node (node (node (lf 4764852231) (lf 819749693805658128) (lf 4764852231) (lf 4764852231)) (node (lf 516139) (lf 9298023803242437673012) (lf 516139) (lf 516139)) (node (lf 66526963769431) (lf 8560226081394077073430) (lf 66526963769431) (lf 66526963769431)) (lf 136905775308983)) (node (node (lf 1225023080250851336) (lf 131948912164880) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 5167947781) (lf 9298276005921082507318) (lf 5167947781) (lf 5167947781)) (node (lf 1925351) (lf 8781587035567761784900) (lf 1925351) (lf 1925351)) (lf 3457291)) (node (node (lf 88859811120685952352403462) (lf 9150593959243499175976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1117010363385823310) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8855486620552901755048) (lf 3408207)) (node (node (lf 1071952929991475342) (lf 9372026947921477763116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388905489) (lf 107761266884616) (lf 44535388905489) (lf 44535388905489)) (lf 1974385) (lf 3441023))) (node (node (node (lf 4899020805) (lf 963865983540641808) (lf 4899020805) (lf 4899020805)) (node (lf 499765) (lf 9150548929844295155764) (lf 499765) (lf 499765)) (node (lf 136354006221000) (lf 108862791794726) (lf 136354006221000) (lf 136354006221000)) (lf 66528440393817)) (node (node (lf 14429642899) (lf 1135043453861691408) (lf 14429642899) (lf 14429642899)) (node (lf 118210990497927) (lf 963875879145553984) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 9076734941847163109446) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 1333122667058085896) (lf 7527082324569524437036) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 59928820162573) (lf 9298276023513268551766) (lf 59928820162573) (lf 59928820162573)) (lf 62129722466349) (lf 3473755)) (node (node (lf 1387141674136125476) (lf 7896026214343152943150) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 131956429430988) (lf 8707836055084459556872) (lf 131956429430988) (lf 131956429430988)) (lf 132506990739664) (lf 1008913530189774888)))) (node (node (node (node (lf 1204359) (lf 1080973869248479299) (lf 1204359) (lf 1204359)) (node (lf 16577388723) (lf 1080959575597367342) (lf 16577388723) (lf 16577388723)) (node (lf 103367511432038939215151174) (lf 8707908114877520871436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104933028083)) (node (node (lf 1155085) (lf 1080963973643681808) (lf 1155085) (lf 1155085)) (node (lf 1581247) (lf 7527172402059630149686) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 129755660517446) (lf 6510338127) (lf 6510338127)) (lf 139104597410012)) (node (node (lf 1835200) (lf 819747496393097256) (lf 1835200) (lf 1835200)) (node (lf 57730333745221) (lf 9150503904843137646664) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 135253889826896) (lf 15638257831) (lf 15638257831)) (lf 3408183)) (node (node (lf 8633859947400709554314) (lf 9150449846254446313516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 9076437670186895654920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1144046255204073539) (lf 13221568645) (lf 13221568645)) (node (lf 16711688373) (lf 9372062977818008420398) (lf 16711688373) (lf 16711688373)) (node (lf 135804116066455) (lf 8707836058382994440206) (lf 135804116066455) (lf 135804116066455)) (lf 69827109511223)) (node (node (lf 9961448974183116652550) (lf 1080973869248479248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1581245) (lf 1080963973643878454) (lf 1581245) (lf 1581245)) (node (lf 193520556769360) (lf 1949806) (lf 193520556769360) (lf 193520556769360)) (lf 3195139)) (node (node (lf 125905692598437) (lf 8265060171711282511912) (lf 125905692598437) (lf 125905692598437)) (node (lf 119310502125705) (lf 9150548943038434689100) (lf 119310502125705) (lf 119310502125705)) (lf 132506789404841) (lf 3178821)) (node (node (lf 1433647) (lf 1135001672419491884) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 127552476479496) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735787) (lf 3187075))) (node (node (node (lf 10134560903) (lf 94563234840592) (lf 10134560903) (lf 10134560903)) (node (lf 1548467) (lf 918833285265195060) (lf 1548467) (lf 1548467)) (node (lf 8120967257) (lf 135249997512726) (lf 8120967257) (lf 8120967257)) (lf 140204310323415)) (node (node (lf 12013723795) (lf 1008923970718318608) (lf 12013723795) (lf 12013723795)) (node (lf 1026932878649893058) (lf 7896107289032050409536) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 8560262135479863541828) (lf 1876069) (lf 1876069)) (lf 3326223)) (node (node (lf 100617059360903) (lf 9372062974519473537064) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1135030259721961550) (lf 1663051) (lf 1663051)) (lf 7449976939) (lf 3342673)) (node (node (lf 3691421747) (lf 6715425586424339398702) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 8707754990291166740488) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761) (lf 100060054863888))) (node (node (node (lf 79791760605864921497911300) (lf 1144009971319816208) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1024061) (lf 9150593965840568942644) (lf 1024061) (lf 1024061)) (node (lf 778315) (lf 130853024677926) (lf 778315) (lf 778315)) (lf 1693419988264484952)) (node (node (lf 963870385950048390) (lf 6715389554328785485864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 1135012667535769664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 9076770970644182138950) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 15637749927) (lf 9150395803058917769260) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 9298240000213807661152) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 110016824868412175078228012) (lf 3375457)) (node (node (lf 1482931) (lf 9371765740242601426990) (lf 1482931) (lf 1482931)) (node (lf 942163) (lf 9076842994153359736840) (lf 942163) (lf 942163)) (lf 16577896691) (lf 864791188510081078)))) (node (node (node (node (lf 1335443) (lf 112155421147203) (lf 1335443) (lf 1335443)) (node (lf 16577388711) (lf 8265105211006091182126) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 135249326424076) (lf 119311441748167) (lf 119311441748167)) (lf 139104933028021)) (node (node (lf 42334217707533) (lf 900825483422728208) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325175) (lf 8855337975369133785142) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 127557308317776) (lf 8523604047) (lf 8523604047)) (lf 1139544861982818492)) (node (node (lf 417827) (lf 7379562412976084877352) (lf 417827) (lf 417827)) (node (lf 48933703852041) (lf 9150593976835685220424) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 9003074076237361938520) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 11068532865973856059404) (lf 7896107278036934131756) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806795) (lf 8559964864919107715080) (lf 61028331806795) (lf 61028331806795)) (lf 9298226494919463764140) (lf 3482023))) (node (node (node (lf 1351813) (lf 864783491727163408) (lf 1351813) (lf 1351813)) (node (lf 136352328237236) (lf 819754093462863924) (lf 136352328237236) (lf 136352328237236)) (node (lf 9076770979996205891734) (lf 108861718052886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 113038991888536552793096246)) (node (node (lf 95667109314694) (lf 963882476215304208) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 8855401025763917086774) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 7969885260326791331908) (lf 15101305041) (lf 15101305041)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 1008898681950814248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502109321) (lf 9150666036628746534988) (lf 119310502109321) (lf 119310502109321)) (lf 132506789388457) (lf 3260743)) (node (node (lf 11142328850567594852366) (lf 9298122878036193493036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412361) (lf 1114120) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735727) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1116987273641295888) (lf 13355835527) (lf 13355835527)) (node (lf 1466539) (lf 9298077846437966217268) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 118758262374436) (lf 6510288969) (lf 6510288969)) (lf 9372063017957968363734)) (node (node (lf 12080791684) (lf 1144031961552699408) (lf 12080791684) (lf 12080791684)) (node (lf 1026932878448541828) (lf 9298059838636526469184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 9076843027138708570180) (lf 7047258149) (lf 7047258149)) (lf 3522833)) (node (node (lf 8486285992611741450374) (lf 7084333445201925619756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1135043453861691470) (lf 13758980235) (lf 13758980235)) (lf 16040943819) (lf 3473749)) (node (node (lf 12282405043) (lf 7896017207143898185774) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 7969930263337716285448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507192107241) (lf 5235040272))) (node (node (node (lf 109960357789828) (lf 963869282075574288) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685058221) (lf 9298276004821570879540) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 9076689888258703278118) (lf 1810643) (lf 1810643)) (lf 16712130793)) (node (node (lf 18791202838) (lf 8264916056523206393896) (lf 18791202838) (lf 18791202838)) (node (lf 48933166964805) (lf 9298122889031309770816) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 127556637229126) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211559)) (node (node (lf 15637749897) (lf 7379517379178834346028) (lf 15637749897) (lf 15637749897)) (node (lf 130305886871749) (lf 9372063014101892137072) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757) (lf 3490145)) (node (node (lf 1548469) (lf 7896071250339426730030) (lf 1548469) (lf 1548469)) (node (lf 1089988771729391762) (lf 130851011411976) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577880243) (lf 1116992771199623222)))) (node (node (node (node (lf 2483101701) (lf 136347495546947) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 9371909855430677545006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 127552879132686) (lf 135804250415303) (lf 135804250415303)) (lf 9298276040563618513076)) (node (node (lf 112711552835723) (lf 1080969471201902608) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581121) (lf 918834384776822838) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1704016) (lf 17114587351) (lf 17114587351)) (lf 1720444884026638398)) (node (node (lf 1466531) (lf 8855301938875533361192) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 135254426697816) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556295) (lf 91268592222216) (lf 61028197556295) (lf 61028197556295)) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 1006706695) (lf 1134999473395925008) (lf 1006706695) (lf 1006706695)) (node (lf 516157) (lf 7527136372163099492404) (lf 516157) (lf 516157)) (node (lf 6510288983) (lf 135249997512726) (lf 6510288983) (lf 6510288983)) (lf 140204444672215)) (node (node (lf 44531361882121) (lf 1135019264605519888) (lf 44531361882121) (lf 44531361882121)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 30239724199943) (lf 8855401018067335692328) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035209) (lf 9372062994310682837068) (lf 128107132035209) (lf 128107132035209)) (lf 136905372803241) (lf 3457357)) (node (node (lf 131403384938639) (lf 9298167914032467279916) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412305) (lf 8560172030501967134728) (lf 53331750412305) (lf 53331750412305)) (lf 1080995317913796782) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 819750793317302288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362575917) (lf 1116991671688085556) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930391) (lf 118758262374436) (lf 136904298930391) (lf 136904298930391)) (lf 9372063017957162926262)) (node (node (lf 3691175943) (lf 1144037459110920208) (lf 3691175943) (lf 3691175943)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 8560226107782356140102) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 22542605918217) (lf 8264925065921484406828) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 9150593984532266614870) (lf 59928551710789) (lf 59928551710789)) (lf 1941613) (lf 3473751)) (node (node (lf 16308953267) (lf 9371756733043346669614) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 9002947931467330224136) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587536) (lf 136347495456784))) (node (node (node (lf 1006739467) (lf 1135006070465789968) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8707908129171172032550) (lf 1728715) (lf 1728715)) (lf 16712016089)) (node (node (lf 2326540) (lf 7084333443002902364200) (lf 2326540) (lf 2326540)) (node (lf 57729796874311) (lf 9371954901322555981888) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 8707836094666878156880) (lf 7047274535) (lf 7047274535)) (lf 3457321)) (node (node (lf 3020251147) (lf 8264961094718503436332) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 7674476113383164837896) (lf 114912724033677) (lf 114912724033677)) (lf 132507057823949) (lf 3228003)) (node (node (lf 2007221) (lf 9298023799943902789678) (lf 2007221) (lf 2007221)) (node (lf 186922882973764) (lf 108861046964236) (lf 186922882973764) (lf 186922882973764)) (lf 68727597867123) (lf 963875879145463872))))))
set_option maxRecDepth 524288 in
private def p23469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4615c82d085af0ae416b42ef85760bba0f1c11f03c50afe15f83f69b9309bc34342d385720b4a167c2b9059d087602c821c9b7b145c6e44db580b236f2329c2970ca5366602e8d989b270ae46da4d69890e35a20d6c16d1b25069e0d382510359396e28b8da880f300bc19280789cb3014c6d44e578a2636a272ac04f00e9355e1498d568dd71bac12587790e39394e028816d1b3539461ab83909c9f083412c4e4d809a01da6d3c075000a02da10ec11b043a369a725c11b042e14640aa4d9b8236366a310c5170c411d4e3db87529c93358c150414582260512704c059023608747044d93823608546c94e3380ae367a714ce290ea5366e28c8e32885701746cd4425885610926e4c2bb00b610bc17747b1892237223c5c7b10f15389e2738e268e2b1f0c38a824a9c8f00ac03b42ed8576143419882ec8f47046c6c946fd8c6e1e8c37e4e4582ee01ea16ac2b905a9390e01580749c83142c2a24e3f805201d271ec25103851ebe01480768db31ebc36c4e3b83ee07bc12c454f8a9e15b271cc1ff00f90e161c283790901109621284809c6f18e426647a38e3e1e8a0acc11b02b138d6286832309ce1522719c21702b138c62a885be9c5f175c28485be9c4f0ae47134e2d831a0962715c1130a0a080c0a24e278072389a6dec50f1b7938a63db87710951389e19a82d49aa3000c0098d509c4b044c05681429c47000c710c00f01a51cd639887349c3f11f41c5441d8996171220cc41d0832120270ec4cb0c3910e632c85b9099910de21b847b08711f2602e87c89c3717bc27884cc8f3f0ae46a846f9806237fa366c0af0df21e7c3664e198bde19d432e42e985760ba21a0c177068201ea70bc05705d9364e02e8d928c4f128421a4621883e0ba22ccc627098a18822cac5990986165270ac24d0d51384e1ed84830729384604b8ddb0ad6065c3dd87018f2e1c02707c4fd0a4938360be81b6827313d409c4d4f8106028a109c213041e09620adc2950532056a64dcd4f036d049e08880230326049a627c5510b2d197e0708c4e8cb7196c264865e992f326464d85c9192d382e08d8e098a32056a703c28d1b41381615c848305ad380e25084308e231eac3884e01834a06b40c380a49bff020c0524dfd823a061c00d4011802213326fdc50705bf0acc16f4df98072034a6fbc11b0a2a1332378c6090c0a21fa361c6f10f621b0a3c2c5c30f091d36399874c8f831f043e187509beb06140e14df38f721d563d587549be30ae419b802f05a937be28485449bdb0efc5a247b585060a8a35bc7b50d6e37ae3b884aa8f531ee433686b98d721ea2164c2b105911cce3d787329bd304440934de7809e01da379c2b109aa0c2c16446c98d921bca6f2c5bf030a09626f1c5f10901378606580d28153128c14e86a8814f029c00280a88ca7127c32986a69bbf14f41ee85e69bbb0a4431c86a69b770a0c6dd4ddb84da15ac3444dd9895a375e1538dd58eee1de43944dd38522126c353851104ea121434a855101a9374624d8dcc9b9f158c6a54dcd85221aa206cc4870d29035634986950bde13ac266407d81aa001c06c407b80fa000c03d46b180720b42357c0010d621aba6e5c55706b10bc602d82f09b9312b46e3c69f1b8b351c3b74dc38ee61b7e3d586de85e30aec217851705e1370614d86aa9b7f139c1674dbd823608540b7815883bf077c12c4dbb84c60a9a6dcc0cb01dd36de276838305ad36d627a803b05a536ce3d886f09b630ca46d7c50d1b510bae15d82ea9b530aec17647c9857636a23a4c7c90e9136b62a885bc9b57056c28a85190d5536a628d82ec9b4f14640ac4da58236056a6d1c5f70cb936860c281c89b3f0aec1784d9d9b1e12b26cdc2bb0a360bc26ccc11b0a36056a6cbc48307b60e32364c79f0d911d163e187448f1b1e7c3c649bb93762dbc2c389be9377160c2c789ba8e17120c1c646bf8d7e1c2a6cac48504f21a52398c7b10e61364e28d81588eb71f0c3ad4d918dca1dc235dc6bb0e91363e6a487708ec31de43b0475d8d721d726c6c2731add362e38487ab0dcd3626142828b13e11e463c885d09b0f1c243d587b89b0b06140e24d838a16150a6c0c1850b1a04bc0d2454d898219622a5c54b098215326bfc4c9099616f26bec4c1098616f26bdcd390f7935e6047855f1add35de28886589aeb174c3c8c7c10f861e423cac6bb0f2935661358d588f67351c3d94d73892e167434d4d6584ce35926b8c11d023e09626b7c185035135b62ce8d429ad70d5c2404d6984f6163c34b4d678a42174a360c6c10e1a081a6b2c6070d0d358e39186e58f6e1b9236acd5305451af635e86d49ac304ac13b81a29abf0af415f84809abb110c1f684009ab70fb42094d598aca1a226abc1d71aab061413b82589aa735243914d5189e20b5237ac6ef0b871ebc37a45c18b82131c2e1477d85461cae35f872a8e0f1afc38346ad8d5a1df425f4d4f9a9a1a7a3e4c7970f9135363e487058f2e1c12381c7c30e05352e2e886890f2635263db87b49a8f1f0c3e04d4584ee06926a1c285092e350634f8d3f854e34f63e087c30e4134ee13082a701261ca40818d398d7a1baa69bc093020634d606286e50f6e1b42699cd331346025442b4d338126026c45e4d31877a0aae24784ac85530aac11f82a89a5f09840804d2d86aa0e2a695c2810551) (q (ReplayFast.packedGroup 6 0xe416b4c19970a307c0b18c189627116c22c844d162516f62a885130b793d1e0018da88b2735446d44013804e13846f44011802600422c8c5910142164a18fc31f1e8d36766ce8688826b00cc27781a10269390633b8e409eb314442df4f578056034a7aac6f51bd13d4e17d82de9ea309bc3444e6f80ba39ba7a7c72305413d0e37687bf0d1138be1b0871c866713b401783331e851b262a88e2e82d705ac2a2409d8d9202727a6c00b09993d2e04d88429e93132c2cb4f4789da3d0a7a2c13103453d0e1be82d29e83131c2cb4e8b8a3601747454f3f8ae615fc2664f3d8942191c07684349e77155c2404f3981ce03ac00d4f3789221c6279ac46b086d3cce0c581c89e6315f42b884cc9e5f184c30d84cc9e5b12447528dc509553cae03480c89e53132426086228ebf0d341a2850d1b3d1aee35d875e9d4b0a247524f279e3636442554f25877e123c791cf1b1e4336442564f1f895e031478ec6d70ef53c6e135809302053c666618bd905f6337a6f9cdf318a53c5e2a9835898a70fb4222840088e32e74630816318a50d76238835d07fd3c5614d8f138c7e072e24f86a6838f072c12a81c69e230fb438e4f0f8b6e3c3614d86a89e1716b40db42a385463c2669e869c82ab14640aa4f0784ea1a52782c47708693c0e02a81529dd73bac3dc4f018a4232a277fc49f1b993bf6132812303d51c1e0db870707513bee0a5814f04713be606685f5057d3bde3368eab0d393bd632086a69d4b12447524ef382fa065a6c3c60d1b0d3bc61a8836e88270fb422184129ddf0d3c160838a9ddb185c3494eeb8eaa1002774c0010ecd3b9e2c0857509993b961428ec5892a3b12771c2850d393b1e24b8ec69dc31efc7564edf84d2183434347918ec2104a382c7910ba211bc38287929dbb0fb4221862d08021f0434e4ebf84f63afa76dc59f0d3d3b661a7871c9daf11f41c84ed589da0b5235fc6bf0eb13a863368ea10d0d354e1518d530d113b4e13d8ed1890a1a4a767c5210cdd361e1348d870d0d3afe2428ebe9d9b14540aa4ecb8b6e0a6c0e28055039131ae0af8c6a9d931bb43ac47ad8e561eb2763c59d0d3d3b16316869c8bab14842ea4ec3827a0812760c3510751373e1e68dce9d7f161434a4ebd83fe16623c8c7910d3d1c1639e836e8d8f073c09e86c70e0a06d275dc5110cad3ae628b82e89d6f1d241d24eb3892e0d447594eb58b5a1a7a6c3cd8703d13ace34f874907513ac62af836a9d5f18143434ea7892e3a9a756c6051b913aae35c87c68e371c6c3e54ea98c6a1a72753c2891d4b18bc34e4ea39d3e0db23a5c265020b026c08247078e0e1d2a750c6b90f7103ce74b80f29d3f1cfc37447618ec21f2a74ec5171cb11c7e38f87bc9d371ee435c86709d330d642404e978dca1b7274ac14903853a4e02d82ea805b13a401681348287141c0a14e1b80aa386a748c29d0d4d0b261e083cd059139f624d86a69b97015c72b477983f601f239ac0550ef10b2616487351b9513d627a8e7c8d871b0c0884e79806e39e2747c2591d1b17cc0f14e8b89ea00ec731415782ae355c0ac4e8980b208540ac4e87806a0b42742c32105a93a0e27a803b05ad3a062ac818e9cff132c26186229cfb00ec16a441b8836105c2404e7b86e612023cfc0390f3d1d8e39f87629ccb05ac7324e7982e613a473bc1fb026d39d602d8dae9ce71384164415b8a1a056a738c3550ab9056e194815a9cdf146c0ab46d98db21bba736c4f3026d39ae23a84349cd313046d44e6784ee35ba3d9c7b30d3d399628784e91cc705640ab81371aae04d2730c4f5026d397e19e807a9cbb13d409a42ed80a60bb2710c02d00e90e561958076871f0e3c23c83949c3706fc28a8da48ef306fc3bc4e1789561c643b84e158892234a708c18d0999374e20586368eff14443bf4dd19afa37ba6d5c50909c6175c2a24d3789c615123e1c02b1c4201d23dbc49d09751eae14b82588f431214347474f8a26367a379c71d0dc51b3e241838a804b00943794529821a2b521ecc24d043d02c605883d90d9e1d3a293c02f00a601da25ec529097a149a3cec05305d51e5e251810a8f1f0d5c046478384ae087a3c0c08506f20af2177c51305dd1bce1b286f28eff35fc32b47798a2a055a3bbc51b05dd10e628884388edb09ac69b476b84da3842396c11b1b550ae615c8e1a8253374c6e84111822204a20a3c113028d0b8615982e08287044c0a142e385660b8a376c72d0dd91b8639686e08daf1cb436b471b8ef21c6a3a0c7790eed1c7e3bc87408d6b1c7c35a46cf8e3e1b3a000c76d00011ace3cb86b28e7f1e5c39f473b8f2e1cea37fc7970dfd1b4e3cb86d28e131eac38447198f6e1c62362c7b70d891cf63db873c8e3b1f0c38e40818f860202386c7c30e191da63c787a08bdb1e742f644bf8f0612fa3b3c781097d1d963bf84be88e71dac23947638ece11ca38ec76308e51c6e3b484728e331d94239424b8e3a092a38bc71904951b1e38d824a8d8b1c5c12540818d8a0202359c6c70101000635980008d6b1ad40004dfb8a260ba20adc2bb1c2d04e608d815a8233046409c412789b6049a6e5c04b1bf536fe24d8e14857b0af46e546b185721ac26dbc2b91b6d0fde15c8dbe831f04740c741578236055a0aac11b02a90d6615e8358826f046409b4135823204d20a9c11b02a5) (ReplayFast.packedGroup 6 0x2e46116822f044206e60a980591e06392c7de8e6f02761cb408584a10372240c4f48b439446289c317806917f506e60dc894b158a2d8403480e1172106e61458c41192606e4659840d16850806100810ea0af11ac6534fbb809e3eea100ce230401285e0268aad1841197e511804f009a042c1c184a1144e285c32d862f0cbd080610086d6a01b01a48064201844208bc116820100d2390c5db500d9c8630f2805c1a3011e06942af8c7184de402a61ec13d173d08060fd89471222415c13b8947201a240c143826f04ee09640ff817b02021b8c38a860518e2080461e505784ee403412c818720b6415a82ec5b30151416e13780310202069c376855f0c0a41663df868aa0af1f8c3f380cb003540361378257034a40340d1419b8336096260dd029176d2ff632d8c34970b2e145fe80bf1835415603480bb970a2df405d8baaa01b157c80650198a161aaa3cccd390f31353612b81a2971b04ec1458d4c923b3c0c7de8ecd123a27e4034901915fe2e3457450538442043a828d04b1eed413e39a83828d4b15146f7850b0d493b8613781010dda3b82810c59b2041413615f8480a0973b24629500f85163b12079c26f01e604027e5c26f1f9635ec807504987a6031a823c7bd1a723dda6a6cae9037306e46a68eb4971b16b40568b8ca0831a746d3cf7b0f892bf60268da68daf410c57e82ad0dad3d1680d8e891fb60e0a36bd041030a410c57e822d129201a436b882b84ee2edc028879b9e8a01d236bd041030a410c57e822d045e2dc44a48069105636140e1859b208a02ac5b78b4f0a420f0406385d30dae1e6a820d04315fa08b4110894900d241027a2ce3f1e8941167c685b10b6a3ea2292c2f30a4941068089040a0870a7c0875041976e3ef4639503f81b60e0a81ec069176d40ee14c8d549f1b16047c6503980f62eda6adc4451ab540de06d810a837316b40dc503586ce1a22819c00302a540c605683bb018d06e605681b88e5b128c14e872ca0234044561502f84c61a1a816c1fd034940ae2c28f62a053301405c8c209ce3392407e45738ae639c26e0c6e31e3516ee2dd8dc0a04f1b443728102a04b161c0d34797815216bc3cb4b2b879a2caa811c73d1f49408631486aaa03f1b9478d501d9abe035280dc29b0b76071428c8fac9fef39247ad472d8e5a3fdc7d65019853a128c766872d1f59405e2c180d8a02b161c0d2501384c23d6a808c949027a289275ac4971d693b2e4a389111d4e24da2dbc299030a16dc7658fad1b3636121c9c47708fe0e4a7f5c53f0bc1047e08f8feaa01f25147cb892ea01b023c805c6891af63a12802cd490dca3a14344808f0abe399a76bc4751dad3fc60c482589fcb3f940634fa78c523a42750c70d0e0604f4802471f82f606922d3c1d91aa915a6137900b02010e5e05a8ff0832b181422a8ea08183376c38f8fa6810302b4143817d04da024c3b68f1b0dc61ba438187150da61c040d981b703a607540608197032a140409f85a7072e15a400f80811dd1402e6bd8dc8a0131c04374500781560e0a802cec3049206ca801c1311bfd400609981aa9fff12242404ffd812a3fee39f8fa49f4f15ac7d34ff98aa20692396ce090e5a01541c14ff79c361cb402c810a9feb038407b4b6d96da3e4c4de4ff385963efa708c25704a238427f8c0b300353fbe0ed85fa9fdb0a041534feb83b2006a7f4c5b90b760a6c7d4c2771aaa35c40ed84cc9e8709b47a18f1a8ca319447d44fe79f7e000c0178d9f06953f9635e87289fc707147ed81c89fc30d541ab818e9fbf00d41a64e119ae2384412c4aad955a02b44f44fdd80aa366a7edc05502b13f6603480c69faf08ec09581789fab14f42f24fd383b609627e8c4c5098219727e7c2591ae206242664fcd80b21cb27e5cf5b125d3f2614082a50e4635247b04fc7802a03ba37ac6f502213f162fa84cc9f870f9c64f4fc1827a31ca7dfc34d0686014c6cf4fbd80a2054a7ddc04d07053ee605d8c049f6f09240da4fb5810e063a7d9ce911eb202a27d8c277034a3ebe0f682589f5b128c3514fab8b7613327d4c64b09993e9e04b8fa5876a3bc27d1c1891ce13e863208e909f3f3c6c3bec6e51f391dae1318ddb0ed61efc123877c9f3b1c8c1544f9b84c63e6615487231a923aba7cbc5630d113e467c886889f2b3d942f04f939ab235ec78d4f918f7e1cac1544f8f80d203e27c6c27702663e2e0c281a49ecb16c42da84cc85930f4c1644d5384c6354a76dc28b1db53d4e2468f648087010c7a94f8987623bc27c3c26702013e1613581049d530a247544f6384f23d8a742c26f020539ce0138e728287012c0a1462180723a1215dc2bb0c41307e2788c1e9cbb00ec72e402d82ea00b23bbc05d0eed046601d81189f070f242564f8184ce11647bfc4ab1efb36440804f7b84de3de637281009eef09bc0804ea9892a3aa2784c495050a18b478482a89eeb126c14b86a69ee7120c1ef84ba9ee3097c1504f6f892212aa7b6cf6d099a076c6aa4f6d829a16d46c24f6b891a12aa7b4c5b701513d9e2558dc50d393d9621f8d5a9d2b0a4c74a4e9189463a42239c35108e53d8e30b86909ec3098c7574f5f812a2b2a7aec3cd0189163e2c780d89eb702540814e378c7a38da3cbc29d094602a435385b31c6d0e0e14e879684170ddc1c184808413082c1228208983f))) (q (ReplayFast.packedGroup 6 0x3e1a5b9c26f16e5414e05081a2a09f17e41f981e29c930a147244d41850a3502822c3f50bf502fe5db8c05017e327a81bc1e104b140c600a8007014940b600a80a4a053099c07e501d839e079a80cc25d02812e1624a8b848d1717f43454ff784c23fda808c5410bc140367c38d7b1dbd34fe1378d3e9c9339247c35009835206242e24d87839e361a803c351076a0ea27fec6e70e1239b27fdc12d0142069a7e5c5830d1d3f063728f869f7b0f041d24fab8ace3fec3744e97890e3a5a7b8c3dd1e8b15042f34d8b9b1603f2779c2750d253a5e2c486150d1d3a061f683fe9ce7000c05b4ae9852a2ba2082cef320120412737c1cf1cdb18240f44e6180aa01f238bc7090e2d392e37580fc9c17024c1358e0a9b833f2c3734087837a021a6bcc43d01ed358e7fe87ba976b06945c8c03309d204da562cac51ac9081e81f820696df09bc3728d4916dd17562af85d496e718446bd8f9696df3a146bc868896db0a24763403b807639825b0c6e70e12079a57fcd8b03d12b163de8d391f0d289e1378a271d09285e0d481a5006639b23f3ca170fce2b1250bca1716e618c45b04a178c5e18d45af48f7850a3b1a040c5b91f55015602a808104f207fc3498487014e23dc60249c185e639ca4bfcd631ee1257e172834a8103414c04044c78736324a040c081021d095e26584c70cb90206156822f045a020402a895f04ae07c44bf8f691e8a070c05589c1137e2d3c57f8b6e93830154658860516d9257e4bf8081055a0abc12c84a31b9a06f4116805512be40a45db8fbb1c8525fe116822f055a020402a897f12be26f60498c0492bf00c44af497f92fe27044de862f142d047608e811b038905360a681c6970b18d43504a2181d2039400d4a17937e27a61378194933f14ec1f4494b929607224afcd4f014600340c58f331297070c28a8158920709e477648f7812602544cf4087810e3a020dcce3f0052003405140bb81762e1405c80bd18010206087808104f201541168221045e240c47b872d037239bc0ff855f0d2124de24380d90aee1b5a47bc055045a08bc040890311ee05f44af8069129637043818b8d126d257e47b822d055a09e44af848701b21a4c2bb81f104b2063c002800d00ea2eda4afc0a701261f0c5be48f7845a088411789c1137a25fc47b81b90c5e04f40348fbd1769244605590369207257c48180691e363a5c51047e581b6401a32fcfbb00ed06e64af897f1f8223da040c055021e0a3c116822f044206e432f8b9120220204488809300d230145db8a171c7d0206089813d0fca020232fc9e91206024c0348c05176e197c71f4bb5973e392c5da4b91851e2e4463950058bde153430e41b9851e257c4bf88f703723f027f0c3f309013f2e36f80f69ebb01ac8184f4d8bfa314a785c4950c6a3aa422283ed01c21e4277ac2971de91c1e14580ad0b5a125c1da83510e0d3ba67f082589d97121c2c186969cdf09ac049817d1c173c6c804819682830a14153413f828204fc7744cb380d203ea635cf790f89316613786e3020131460268074987b00d46a74c198942042a5fec2a71737358c0804b8d851602b47854b4388aa100a57fc3c10ed92bee1e980c895d31284076810a9583146432c4abf8a7e179a513c6ed20b115ce2d785728103020449b4a2381b603da510ca2308aa03ea505c46d0ea610024a3c5092031015602a810e8e0b0f34145859f0e09251674b80fa925f24bc49ecc5918d62eba497ca2702c6059462849298dbe03ea3f1c04d00a2070a36bce910152128c288901c83fb18bc3364055845a01520f7c0fb1d2e03fa02ac055051a07bc6aa40558dae015413b858f125e08bc4a38455044224443f182ad012a03fc37486e70da61b7c07d80f700d6036c0708929127a128408580ab03fa3d744a241fd8b0a282c78381fd08ee144c288843a94171614415852d03f91b5e36b82ad00aa09dc6b88a0b1d2202a42888e3103fb2a1413b8691144207f430981891e99282e36b85c104ee01542c786d70442282c78181531f7a003400180a507ce41520fec2770b1e1a440fe8e00941709dc02a858f0dae08841178a0b00d21f0c61e8bb3158a167c55f4aad976e31cc0f6c15f18b5066e13b81ed0335289e5cd8161173d1b5e110822f00aa09dc2c29017150a1a44510861303fa04740c38189034e3804014800b0006133482e81530dae14246bb80b718322ab48068b428daf161441586d70bc5288613b902d0d210066005801901a5282e51389e91442288c505862f0a4211543cd866f0d721b9a55ac4a101d6042a542c2770c36162c34849f9801a054a415c5850bc11e6e04a80fe8daf14b41f1461184de3d6a02ac10f051e0152100c3f10c7618447f74157893e3c3202ac10f00aa08041168157044208bc36b879b045a0614034882a923b15447d847e7958218b455a479b923a252a0abc1852036355c0ab8fdb00b20e0a2dbc2f9179108061168055030a070c05a8d850dae08bc110879b13f21f9c2db82008fcf361481e87e7129527e681e891d9d961f14416c26f20091e6e13b879a8fcf061413b87e71fd23f2c099858d03490806416904480ab410c1008b9113f22474118822315f62a143968aff0c5e2e34659805502162ba425080ad17f932ce7058cb2971b3824659491d972227e4725891d042a2e3457f904f1f59) (q (ReplayFast.packedGroup 6 0x643cb4651803219427b2c0191ed938de00c8e369dcf00647734f3f80323d9279cc0191f293cc600c8f389e5f00647984dfd80323cfa6fbc0191e5d10e600c843899db00646fe4c29803237da094c0190251035600c80d4899b0064266401b8032006a1cec39d18620e6c676439d87320e7461446b789221ada6a7c0311a9d457601c909aa2b714540df85c4a2b345648ad8a190b3a287a8adc5ad0b422d928accb4b141a167c5a2469b805e0b52253c02f1bcd0aae1df82aa881f18b4771439f892a0fb4253876f1a8e1d6c34d839f081d42ce1ea90b2a2af37548a94f6f9b223dba8aac49b0d45454e1308140a2a30a5c354514f894637328a6c45922753c7e0478f1ea1db0a2c8765077984241dc657514b851a36128a4c44f1e59440624891009b8b37147525147847e3b1a80fd01f0ee132660c98c988d6f1adc344514585fe0c645dc4c6998d231728a1c3ed1dd50d761f6835d0e39450614290caa27f114489d513d85121ec289dd1071f0d44e604a90e388a2438a89bc4ad1efb08fc7be50dba1b612ba89acf211f0904161358104a26708fc0805131812a438a897c26121e144b67908f86a2570c1c5dd4945928a0402894c5fd2225449e8498770a24b09ec34a5123876212b2890c4511efa12a288fc29d1e254476056876ca23712a488ccd911f0d445e07090f0a22b048c0e78b60a22709ec2c28690a22314743384ef19f0e3b24200471787663bc20f3c71703cd443e2c28f8a8dab121c481426984d21b5476f510d84c63fb2885c53d0bcd44267c291079b2212ba882c28b1b8d440e0b68158a00f401c3a286e2a2030f2c2564dc59b8a129a724c2671c91408e2428c8f893612ea3c9d0230f25046e08d8c8c98ab12642194bff991e31540c98bfe9beb0a346fa50ff890a422624c84ba9af742243de46c5893e12022dbc3130b6d045e6bd8f84822b045408b86c4a08f411c7a8503588de12b2751c0951d453f7e6c78f509cc71b9c3aa83fe9c9f42941b24ca584de1b946a490351d0930ee247836588a212aa1b1c36506c631c22aac3fd0ad108460148fde823732942068c3a80df0844727403f8aa215540e44011807e02f418c806e8017046c26680110016398a779c4851de5375e22c8dd69cef014403a439f873e1c7201bc0371ced43f62108e92a1f713d41ed8e82a1f300bc16850f78792158c6ce50f5a1ea238c2b588baa1eb159c2b288bea1e7142428a8178a1e337040804dd7850a375a877c44f1edd43b62cf87b0a1d709b42b28d9ca1d309cc5b74eed84f2121477650e79eee35566c890e4962b0a44353464784ee35547f885be8c7f18fc3238641162918fe549863f1539439621f8f6a88f711ec25d50e381fe36442544e1f8906387c25d50e184ea1a42714c48d1c52314a86fc4a71b1e37226ebc2631bae3dba817c7a9205d1a5e30b8696a1bb0ef42ce8d3121b717443ca8774a1b3116425750d784ea405a86ac29f2119434e28682e8a1a309741524eeb9dbe183477550ab85163d9a83ec2612155411613d907c9d6b0a2c75a41e183c24112867c01f18b91b1e14386c69dbb125476e50cd85122782865c2611ce1371e2488dc7095527be1428283050227ba864cbbd06162f92863c26d0d0d431600a80d2a18709ac08150ab84d642aa4bacf8512e931a65d5815f18d1428e27390a2a18313c416b4d7b9af6376a85fc8a31132376c42450bd8c22273285dc00d0006028a85cc319116542de10e843089ef186409984f6a16b09ac080469784f21a5a859c4af1baa0aa2858c0cd01a5400e13b81a5200606a2857ce83068d42b614287b0a15709bc4c850a980d603e2459c8b111663cb444250a786263302852cf7b0ee1428e01a82d4a143098c0a0509f89de165a84ecf2d110d38762758e1d0b2d426e27382d4a13318bc31a8af4a12f23ac77088e89ecf12447b34931926624c4796890c83b3076484b4f49898a3d2241ec83d1dc220fa84bc1db20993d062608f409c2b116470a4fcf84ee3f3a84acae11f0a263a849c6e51f09424666e8cfd060e2f5a7d7c4ed059d07d60fa8fae8f57075c3d5508f89d2380401881a6a11b1294087508b8992130430e4f619ec2098c36a4c039806064c62b4ec3850e3b0a844c741095d421e22c866e84bf097c13188589fcb3f941544fc7801a3f1a4bfc97f1f0924de14e8936820b026c2b38104819f033c085505584de1b946a48e850d12023c82a50858c122bfa106c259041a070a841c6050c1229c2840c227045a078a067c0cf04b141fe2328ca68b9f173c64f4fc5a0b641ea10dc219046d033e10d80ce9ce700147394d5f9abe3f14240507d8b16185630a8690926f35c449b46a5852209d435284e509c61a42067c0cf20f717dc0f14fc1850e3b0c7e0870ea0cf125c05690669f6f04f47db8ec29d573aac33746d181921b44372879aa0f3058c6394b8585122e1283bc1b118e541d61f88480a0e718ec3218ee6a0e3193421d506f8c5219b2836c3c7019141ae22d80faa0d3018407c50678b5a401a832c4c90839163e13d858ea0c71df47c35053825a414a830c27b04b10fa61f48c9e8e3f1c54090871e95ff099c57f8f86a0bf02241ac46d7853a35c436b8694a0bb3a3482dc015001e02da82cc60918a51b5e2bc86d6a0ab157c0d34ff5889a3fd2375c287039e1baa5b0c26716c2) (ReplayFast.packedGroup 6 0x1bce159810d0fa21ff47de86f30e8e08fc7bc46bb85620adc15a80950ec5105630484028823251c2a143a7a35e42a2159d08306d60acc33191ce856747141d3849d101a0dac7b9880908a620343ea836b101201ac15882b31cd10e9e208836b074e1f4c3ef87d70772203c3f086410f9e127415b82b3056a0a7488f86a91cfa1f642cd8629092603841d286bb08290e9e208836b0e72461c1d38285238e202c3f9806b04c20a9c39386d30e76031c18e80ab08962ba440e43a7874e207c41186410fe50e9e24e836b0fe220443fb8833052a0e9c32988248fe312741b58815053a447c32087f5074e1fc240ac36b239620521d3c493074d203e24b82b3056a3ada39cc3d30782202a208c36b2396203a1d3c2b705660ad4225831d0e721d143ad83a712221042169c2e905d6130400182d2a39b016c6d44ea385d23ae48e64e6997d2334c2938cf0901b2034841481385a20b3c0018e68901b47141b591cf08a61f4c7519013088a0eb4372880d0f6e1c8c23b84851e7a204c88687f0a39f114c22a8810a39b16cc8aa431d85620acc035831c9f5f0b3c7d784f10d1d472e2299082a3930a6c7aa51c7850a1bca8e2c43d21053bc63048ef0a1070ac415b8f139cc634ba401c55f0bbd0dae8c7836a8de73b1c3a48fbc86d704341b546e18e7e0dc21b5c7d106d61bcc086829d0dc2408c40287ef08aa11144018f130ffd1fbe15882b71cc63dda370c6f3021a0ac415b843d08c6117440187ff07fe1d6437086ed1fea3ddc08087ef100a096c8df4c599d920402379c10d0de6201440387fd092e0adc15a871d18b13ef624b82b3056a16747de46f3821a1ff40868807092e1bcc40083c121051bce15b82b51d7e1fa437990b486d70eb41f0836b021a420e15982b5100e1ff440084970b3a0e94841874686d70f841ed83ad021a471415882b5100a1fec400856306d61d0c3768610a38b0ac415a848502521fec400829d0dae3d543f4825b0ace0dac3a186ed1eb520be86b882e9d470ac415a8ea32025470e85d875e9d6f23dc2ce8eb68ec71d8c1b651838906460a8e0c5631ea146fe14b8f548083080c0204199833207d28dec397021546ee05a810aa37322fc1d888caa2eb015446e4feb830a093c0ee81a51ade00cc00d47cd830a3ce47f58a1683670a1c09e81b28c07180c3e65083856a0adc38c425d84ba39c25b8c26f1b3929be2288edf1dd61ef423691748c1b420c537860d16e140b6018902d01a546de14583bf0b5a1ec28dacf7708a2441a8bdc5871b1900261488275090e0022524d17b149146860c5808c9ba7351c47b40d58bd2199c6e94009801203528b6c009234141ce00490729f5300248b64f5580123d526afc0091abd28860048a209ecb00247d44081801202021cbc009072d1e5e00487968ca300243284f3f80123d9271bc0091c6d3b9e0048ee69e73002479f4f3180123ce2797c0091e6138ae0048f2e9bfb00246fe4df7801237da21cc00908710ae600482b88253002409444cd8012133200dc009003501260248e2aa36712646cf4c9b8516326a238c471236631fc0af8beaa36705940b08ba2a363126422f8f728f5709dc3d551af8dbe1c9415450b785324182766c7a3216d055676681550d4546b62f285510bcd3aae3168ec5089a3aaa8d5c17d049546a602e8e56857b02141ba82bca34f12747b946078c0e1ea46b251a589ca138c34751a3800e000c0774f9184da3e426aacd551f0d326664c8c009d430a1c750511d877e4472207c491081d16de18585b69cab00ac72a516f894245ba708c2551c21154e1bd85529f4715ec7d141f783ee01f209fc113027d3d967c68f64841b0a4c1064fb7850e3eda36bc27b0dad468624f916d0d4d035606a8dcca33f0a44789519d812a31c28cdc29b04b137a61428d52813b008c04e8de89e431244790510f84f6443a8ccc2851fed465e24284baa32b07fc11b51618d1e09e4311477d8efa404a305c26122c1180e3958d2a897f182c30184be854b098415291939ef61c8a782cf05097546461f68ef0a31f005c154518d89363dca8c5c49b1e1d462613b81aaa30f0a040a247298e5245d63a083649f97121c7e5444f889e12aa00bd1750e450026004801701a51eb615287ad0cdd46163919152a22f111488b4269850a09a28c1c3db097537566ea82a8a0d701ac835455d8ae2460c354847508fa1a54128855ca307093412a869508f215728b2c64f22c946061d98ec0915f143471943cf879e22bc1de88a8879f0f441e783b7118d45fe46d88df0c5e223287ad0f5109a21542b18858a2fb1e8c8a5517b80aa22b208ec1c9023a0e5a8bcc00d000602928bbc28312fd401e8038f5aa2eb1b946974fa79f4e356a8b9cf1d018d035606a86a6a2e31824200516f87e6039c21a516d8c9e19242664dd59baa12aa8b5c45521e145a613091679736454a8b2c49f0d452ff612e8bfca2c709e43494f558936121435380d50d5105161308bfc8083007c0af80411eaa05126b8c69308ea1a9c6b88e3681ab144434a855101a919063208f74a2c31df407e515f80ae0baa839c5510a2613327f4c4630a7a1a027e4c2631f913f3e32e87ab0cad154e2a9808506b1006600c8fce823f006408f4a21803228827d4c01920e5020600c8080872f00641cb4f9580323fa27b6c0191f51384600c8e108f2f)))) (q (q (ReplayFast.packedGroup 6 0x2c39387d716c60f543ea87d116ce17548a68a688bab0f5486c87750f2a1dc4372828f0baa3c6c4db45d5830a3ec411685d48fa3002c3eb8b6307aa2d24247822f0fa11f5600587270faa1f5c5b183d516ce43643ba8795229a29a4054859b0ba6148411689408faf128c6e68e911e1e2d242cd8629143a123c1df87d716ce116488d84a914d21dbc110822d0e061c3455d8fb712811f5e2518f0f0fab287474886291f4208cc1178abb128229a439dc1cf1f8117562ea89408e4f002c39d8b6b09221c9c3e8d12d14d11cee1df8b488e4f08bc5b384591e5a088455d46f396de37aa35dc4511e4d1a165b787708be7161c6ef448b87aa2d1215bc5fd0d09095e22a86051d363ab206cc5ad07623aca01dc63d22a9002e12b889d00160a7401d82b70016095c44e803b11aa0364245885081b323540058257113a036401d400b91ae002c24b88c284af043401dc00b119e123c461400b8016233c01d810d113a095c46b829d056f1f5c7aa42578016233c086889d04c2095c4688d410b3a230a12bc03b0016233c75f8851021a22741308285090a127412b88d322a61c944bf8d410d7222dc2cd83df0b063dcc34785df087a17f488842579dda2ff443b403b91aa002c467803b113a095c42882b711ae122e15a88670916234c56288771aae222c279d1931a55122e15a8867030a0a7424e864111161a9c35482810c722ff46a990cb010221dc2af808f0266462223ac28302890ade14282b711a2230c69f8ec6856f095c428800b119e230c72482b722a621dc433872304ee11d215bc26f0b5a350212bc00b119e45a446b80d981b21cec46840d9a3160ad4433403b856e002e06c800b11aa163c45b803b11ae0a740548e91091623447c187710dca3e1c43b8a851f2a14447188f590c8e3d8c0eb82568917002c46a80d90076235c0548e910a22163c45b91130b5e230c6fb9123223221da01dc0d9001623542c788b704f600ec46888c31f061dbc6a38edb10ce06143a2859d16da460444580ab041900ee06c800b11aa163c13d8585222600ec43381850532443c6b7906109e600cc6ff85f31e72072201dc00b11aa03642c788b70e4e0a2c00588d501b21614256876f0ee2351c372869d1f0e21dc7b188d30c5e222c110889d04c23762005c0d90016235c054803b10ce06147b488c311a234c41de877116e21b942af8e85011e403443b827720023e5201dc03b113a0ad613787d8833f09bc890403ba01a21dc1178ee111a5002e01d889d0016455c256400b8076227400588b7194a461201dc00b116e0364139803b10ce2dbc4618771224500ee252826f001622dc87b88d1056a157c145803b075a0f0c2f185e71156166c29e8e151b8d00ee14587b10b5a230a005c00b11a200ec433819f113a230c1c9c3bd0b3a42b20cfc0d904e62dbc3b8900d095621dc1178e14807709bc3e888c28017122c44e800b1bae234a005c0d90b0e09bc46187d110ce0a640c2848b113a377c45583b7215a12b42cd87711f4617840e28d4916de415429f852b0cee14cc6e4824f04ee067c01d800b0bfa0e4c2fd448ba01a21dc117822111a6385435d40d990a2036444e87d511ae1bcc45b91770916219c7b488d08de71f5446b80d9113a214437988d5126e1f5e13c906310ed1f563ea80d990a21bcc46a87d701b2110446b40d98de6235413a80d90abe435c46890dd11851f5e42888b71f0a1d66372877106c91bce3ac86f311a11d663ac88d701523a4428885af0fad1f665cd8dba8faf045c45b87d711a6113e852844e8faf230c71b8533214a12b425583ad076e10f47f988aa8eb3230c3ac87d5a2d222723e9c3bd21d51d663e988d321de1dbc3b88d471a923a9c6b2875911151f4e117900d10ed1f466358eb48eb3088443b47278762230a379c56504da36741de88c28d773cb4445448ba24e3e0a23acebf16de235215bc10d119d0ad646788c3091e3f7c89142b38a2e11d2158c6bb0fa60ac43f782b685631bcc3e982b10fa60ad2158c2b3091612bc3b887530561122e24580090566123c40b83cb0fad1bce3e987d105660ac43ac87530dda1dc407f84af0fc202541ea882f10310ade14f87d1056620d415b845908921bca15bc2b30e4e0ad615982b7056a385a379c6f310611f4e22882b28fa30acc15b82b50922114470b46a38a6a179a2b8c57d21c111d66cf82f100ae0e0a129c9031ec609e430b847708ea15f42b88d711c6e094c2fd86a30b6638aa370c6e10dd11f3e321863b09991d8e1f88fee863b073c84242b385660c722aec5af0ab91d5e1418ff68ea33b245a1474789423cbc085473b8aca3e42158c2b1056e0ffa39cc5b322c91c9e24788208de7209c8cf88048d770acc0874441894600221b5c02f1da90c7673087dc8567043418e82b30ffe0dac3fc844105620adc1ff87510eb21bb435d88071eee42d440287e9090a1b5a35dc2b7056a125438e431d821a0acc1b587f9063a1f441dd87fc863b1aec21e82b306d61fe415882b706391aee08686bb05660dac3fc82b1056e114c18ec3ff0eae1cec18e87d08d77043415986bb100e0dac3fc86f30ff6463440083b90ff91bce08682b306d61c9c3fc46bb85660dac08687f90de61fec35d8727878e1f4235dc10d05661f4408682b30de61fec15986bb092e1ff2379c2b3021a12643798f731001) (q (ReplayFast.packedGroup 6 0x81e0058f9f04c6081c3208f991369081e279897c839b06ac0e680c70032002c10382a1050a34ec7fb899c85432cc43b589b8840f462c00587d71f262dcc4ce41ab8032031c0e6820703560a8483182a5050a29ac11286ac854300640e68207018e06ac150828505022af2150c2a5018d06ae0c281ab054a0a0415087ab20c63b8453342a19dc22ae20d5c29b0936120c0c286411cfa3c3431c80810cee1634152828120c628e413b903b026613dc0d5878103b1081e0e680c700160064103918b20c60a84142877d16610a861318ff7054e29444168722840f0734063820700161e2414290a11fee1c845968dd31641081e005818520c60a9414082a90e461b948098a510f562a820e6c0c70016073415a8f9f12b9073615080c70032073415a820722d2287a25fc56d074f1e343b24207856a12fc74886792319073615080c70032002c13182b5143228346b69063143e275c13b81cd14061bcc25f41cd943228341e0806b039a286c22d8fe50fca0e9a0e6c29d143228341e0864101523a444f386291eb20a046958ff11fca1c840e680ab0e1a081a158c6511d210a8606382a1003104fe158813e8ecb0ac43b2476785621d9a000c2b100011abe15886ae8543002c15087d91dc22cba3ecc00b04c6404c37687bf0eae3abc50d42a184c61f645048b21050602b45fe8a5105422cc43eed0a11a7a3ad2150ca0905063a443208629154208c449682a11d421c823ecd0130dca1c8c6dd87d92142287a3ecc641221a279a3a4c3e10e911f5e596876b13651f562b18dcf1aa6166c13f86a8818f0db4063471f84e6161c0c2871f0bc6179c0d285b502e613a42a447d1a1761eba3dec06b20911eee13981851c0e452c0b7850f00de3f6a3c4cb6516e62cc238fc22f04e6161c0c2917b04662ed42f3436d821a0062063c01906da031a2d3c29902150db61b6871e823b0a642c38277030a3e347338fd301423ce42d3811c86db0db41ef878915f2127400591a708c610f45678f7700d61b8c3738d470dbe03d406d8ae71d6a0eec4fb8be3053246ec723436d8f122be40058add15ce184437687bf1b920254374873f092e0ed41a8847307f60db23d9c06b20d91e2624e800b23163a444fb8ae70e262b747b986790e3d1c4e0568095076a1c4a379c48307b61d22063caf300322b9c0638af90e3e3ddc80686e31486351c1128b6d1505031e00586f315ba120c06383db0e3e1d262318c8e818f002c57383c100162b3c0358f770dd21b4c06380ab207e03ca39dc06b15f51c7e7708af48e2734d474246f38c2202542b186e90e7e3e9457346bd8686145c7df45d589722fa22b5c4b919a5122e0ee8396830315ac04b87bb0f7a1cfc3a0903506dd006608780191cc2002a092d0670e923ad200cc5d5003204947b4800b091646d209ec3d52369049600c85d5001604941478181077e2d2c5a3813d0922116413986f28303060435e827316de1dc415584af08b22d1a35ec13d1e4a25ac56289b4830309c40c0818503ea402a0c0c181027b04f45a546b589220812092c00b024a08bc35a83bf201a296a35ac491045e12b43b886e51e463e1c874896a824b002c09283bf169504961178a6b1696123c89640198baa049400c800b03023b845a3460788b2181a25fcee11435115e7e98fce8033002c05484a3162a3e846ee8457003208bc7c9828f1eb2156425f82730c7b3fc4067905b03c512fe00589a903034294155401989462c543148fa10016286455b81811bda00620c0c18114ca1b8c0e7870d1d8608cc49f40199f422adc05484a31bba2c54147800b143218f43148b451eb2447405684c31366006411981cd097e24fa22bc4a3162a18f46ee800b0f2e14cc22b83ad077e0f2c5908dfd0bcd115e7d0822f08ae275c6c389e688af002c7d080a9045e1e5c299859b09462c543148ddd08ae09cc11986b488af09bc005863d0c5208cc35a8ee70bce1af424780ad200e115c14387131f0e073c371871f16c11c4e005890914a201a41ee903888af2a8451c83dd2236115c54946bd94b62aac39d89348d6b1ad488e80ad12d625f447a81cf097d1ad652d8aab1352445449a44bf80d23b0c06386bd0e2504962ea800b024a12fc35a8b6516d20f54393d0a521b11ad6393848b877e122a25fc4bf0d5b3b845b444bf8e4e0efc1e5813d141a1144158828b04de064424885c7215612ac6e386b70ee216ac2d28d490d0e13642f4854f0f12206c356420588b23c9a09ec4910d7626a2092c00b045e049409e418387aa0f2c596413d827a0f548068a64827b04f453591190fad04f624884ad0ee21b940c090ed027906067c38a64824b1f44005822f046608a409284910e4e0eb41e583d1030228242f98a0283030a2c0c0853d0bce17942af859b0f663d420c0c00b124e01ec81e413d9f0e275a092c2b11052287c5358943157a09bc7c38069050e04f40e786e30dd21b9c0798b610e2a1c3437f870901be03740928181030608140b381e90d6a13ec25f47d180161f643ea87d107aa26ca3ecc00b045e1f7424887df075a0f4435d895d05161f623efc491001612b43b886e51e363e1c4b547dd943e26e488e8b4a8fb3124413789970a7a0d943b787711a8e352434f86890b36200a3ebc2ab095a12445a547d58d763e4c2488b648fa326e44ae90ed13651c9e248819e8bab) (ReplayFast.packedGroup 6 0x41c3cc45f384e60614114822f051a21f42508233000e230c08387cf0f3217cc7b280339b1a00cc0d248c389420a346fa8ecd02151f3e08388c30865001e1398185045e0a3443e84a1233e234408387990866190c7f18d7d0b7a1f3c0d28007026d240e8468901845e01f247ac4a50fd23f0a46bc015000e416c3a348d5976a06a20b0cc731952058462d48d3877e0f545a98aaf1b0e2972468cae909b1233e71081a29187372c8be48b7898a13242a347afa2f21eba455c5e5235a171226cc28d04e6381c6fa84d91afe35f47168c2889b30a340c2894b1c0e003c26c489d8fc638fa445c1df0fe921f6827825890ef3fc426647cf8f9e41ec7f84867863a21c20f4c1cf03d1214618d830f177520d652c8a63091e44e2419c45916111d9679c876490630d0c017834a905f127c7874765830a09dc73381a5200617848bc81310ec914ae2f285e30a563b9a416c7ff07621164464482980523802413c8c107622332285c5170a160d2a412c459167d208e140828313c920862d78fa8903f0ef443d481d81421eca40dcf8714f1162e13d847707e21a4c2c586949033061485b46818c4a1a0240bcc9f184202f45db4815812a2b82019c0331bfd1e2e0ba81a68adf1e2c2b747b38f66027c00d481190220ef41d888ba9023231c1e488b4901f3d64718880d831206a2405c185233520264738a6f10f9078e324880903c63fc47d448098982131426181e31bc9201e2ab905e900b3d64354480382563512400c29d0aea16048b647ff88b222f23fec48f11991fee23b8e6a8ff3232c53788748fef0b5c1a347f58b1a15ec26647b38f66006a3f9cfb9193d1fc630b8d688fdf24e4796890e8fdb45cc25747e987aa0efc1e58b228fcb07fc34047e19e3216dc8958cb48e830a143a047df88a234023a0c28b219914e63a08c3a8a6314c429c84cc8fb30efc1e58b288faf0a648de47cd87e210d23dbcd01189203c45f147b399da1e3a3d5c59f16450f461e883bf07962c323ccc43b0f3210d23d0c3f3094245bc21d879988c21e4e3e48dcb1b0917ee1f885fa8c4700541f98e988b17162c311478d8b0a35ba1cac05307291e260c281a28ed70efc1e58ada8ecf28b48db8b568e0f276c8db8a5e8d8f33b412c467380d22512338c18303df12942a74183818e060c122800b208a1e5c889822920561d9c2c2858f04ea08cc50b867b02f620ac2f3859b075a07bc33886c7154228243398a508d8f124489c467384ce1b1a338c901125a1c1c49a42138426368a0c1c0c7001612942c781831f8507be5988943012a07ba307c7710dca03fa0f7c45100d207ba2e8c06f03be15ce79c81c487170ab41168e8e81af003c00180d6840f01a447a4183840e060c5ae425188a211545af42499e72178a122c0c7021e17443b58251049212141ef849d09763afc2c1901704f2096c005824508ce0e2c0478573050a39c22b9c78d13710e2e1c783350bcd09461ef8485093a12ec2c1867d0d1d092624283df093a12ec75f85830d1e405c128824d1b7e1a9c2b986730b660acc2f784cd0572119c8d2838b071e0d1c1ab81b900e6028a122c3df090a127425d843d0b061a3c2fe901704f2096c75f898b15ce290c04980fd0dc61b9c38186df0e1232cc48d824515f2183c57a906b03d22b3c12481cf0a822e34541867113ed183e80b843d04b63afc4c5809301fa1b9c36f8cb312361ba436984850b061a3c74b84630a7e183c7988acf1eba27da122d01704b63afc4c58093090a09e452180fd0dc61c0c2c1868f0bfa462c6df89f70b3602b4706824515fd1dae087800b018e174475f80a70f121daa3c6cb690e7629aa3c4c00b018e3afc150860a8ed70a8456e898b15ce3e141da86e90da61ecc56783e1180119ce74887970ce615f43d0473b9e36421437282451e9d17468c785d1021e031c005876b0e762bcc5738af9093a2bd43c489f70532163c4c58093078203fc22a876d0dce02ac36f8a2302151e262ce8497015a3ad43c0cc9b0f8a090c7bc473b95e6174400580c7021e163c4c580931dda290c132848501fa1ba4369873b159e118c1ed87b68ed72bcc2e8810f018e002c57383c1053a163c4c5826b0126126c07e86e90dce1b4c36f80c50e7602ac567810b07b6036c6bc90228ba3463c3b5800b15e62b741e6810f018e1e0457c8ae70b3a1e244c585671f0a1e642e8478995e6002c063810f15ba1dac3c08af915ce167404a83cd090a09ec34a855f0f2617423c0c095090a472436b825b13162b9c7d58f5a8ed727dc0058add15e6043c063876b15f2167c5738497015a1c1c12190068ed7121436b810513150976049825c8ecf09ec2c29113208a183c3e647659cca071a390d0451c6d1ab605690068ce3099477e80fb03d6246c0308121029205e22fcd045032f02a474886390101025e04b8567032d15b62c585790999153e228907e89b335fc0f1436d89b20db227bc6111b224402279c4810bf20afa1d3c26f0ac6358c7cb436d874e153a000c0010ecd0ad62568d8f1bb50aa64da862f12f90a9e2908670854b2cc4597862f15410a8604a80931339081e1ea8b2a818f031c1b6918f15ed07362b38c12835709dc22b40c7803207340d580c70016081c7cf835b0fda26e414291530e421c8c6a38d491ea237244d484d9092e3b1c34f8ee30b4616a42a785e9074d))) (q (q (ReplayFast.packedGroup 6 0x2fc1de8865026e2332230c03503c60f4441e892f03f6166440486f119610fa601782d687a300d41ba846100990f3e252838187ce204464f4375894a0f3c1f4432787ce42ba0efcae913f220d20a8c28b10bd04de2cf9104817f223c4728f2d11c102ce7c3887e80831414020406f91ca0f244604035a11a240c01a806f016602fc21c858722f6027c146818504e6047405a82591fd608e2098ce070b6a0a340c2827302622ba47738fb1047102fe8468035016601bc1468185120609cc25080bf0156041c019858107a204c47738f390a5a0b948a585e502a23f741d68239086e066c21e8f1f0f1104c60ef8fd3047102fe1468e070f9e37d2059c06f211a00d40c2890304e602cc8bd9053067a16fc38f839709420dd41c08fe0816742341398035045a089c0c2828d094a21f403784a1017e02cc01985850aea0d647ff40bf84e6381c6fa816d02d204c47c5406f894a4234481803511ea0c9c21c8273051a141c0d180bf00de04dc8a5406f830a01ba09bc3ad04e612940d186530442041c2c7828d0e6a35f409b821f03ba0e5c0508d8d0b7a10dc21e903d095e1dc4372891122761c9c48540bf894a4234481803511ea0c9c21c81a304e60a342838185017e028424541a3820e12842c7828d030a09cc11c8fb103363f4c2bd858d03461fd42c88157072e45bc1f9843b05ca11aa21cc28d1c0e37d428a8e8918310c9e47a908d006a061448182731b02089c829822d0b7e09cc0c2828d10fa163c2508107072e40dc30f81571d2210ec21a879305ca0cb421e8327099a234c7d1859b1a1a343c68386651035055e21c914b02ae2b022dfc22d04e606148298d81051a381c6fa87b30a2a05a481b89150999141e0c287e3030a227446744898b5e1b1a15ecc1d017a2eb201ac1e3211a00d457e82bc88531294235804d88a2329a01ad08d051e00d446b804d0942042c60d80eb103910762d08b76867f2d447708b52867b161c7b841e3a11a08b403e41a184e60a3c46b84a1044e1a9c324864f0e5a41ec0f187f51fe23fec363865f0a6e230a0cec073059a0d1a0cccb3f0c222dea0a9c91b125d00d601a908d051e235c026ce7301a500d647a908d051e128401a8eff12062ba408580eb033a054c0cc8e3f1c4201ec3f9833f067a05844828459009a30320ccd08d120600d4252881707c60a3c57482390942042c0758153102e306c0cc8aad075a3bfc22881a1194e0cec41541a1921a24142288f2d0e4e25420ced08d051e128408580eb15d223d413980351dfe240c11683d10a8240442f2882b033a0cac19e80730ecd06761d68541051e12840858ae904e6306c0d0819d02f221f46cc8e09086210f438343d1894a0f441f18c9e826f193432a8876809b025449840359206423413980351ce601346ff8489026e14246d59008826f423448180351ce6013424485c1094a09cc0838dff15fa10a420e82210a0e17640d48e01031204dc26085c4883b12948468273120600d47398dff020e10a402684890b822bf482d80ab0b36107428383ad0bb206a46768057086e10f4257876f0e8a40f4498858b0fde24ea2c5c48f1d81141e2e085e71156160428987f689130a3c25082730ca61a9c324864f105208e477385af1c0204cc363442987c6372c79a8511101a22ac40085e6809b423401a8e7320b609cc6ff8429009a05c467681a2885300d4739908d1bfe1294139822d051e089c0838e1b0942416c48184291d2241948408ff10b8a14242898f35087610dc171858b087a0eb4383442984e6089c288841d101e192448985af069314dc26642e3868e3a0c0bc412d8a0e0b8a01ad08d04e600d43648509025a088432982270b8a062446a412d806a14243648903211a09cc252812d0bb60d242e28189034a06a42148b91051e3ec2214d08d04e606940ba8816869309cc14885af211e45b2096c5c1105216fc148892703123ec4496403595d242340968035057b0ab42508e55021500d6481812d211a20a401a81318bb2205a01ad08d051e128408580eb11ae240c09684a504720af441485e71f620eb41f1818919da17140988513034e023c01a8349087a183c25742bda11a240c0968829094a127c14886a70b6616bc8b682390c923b9c54281330bce069c15e849f0912042c21486c49053170414881cb0472062448e412da11a09cc0968927105217642a885810d8e4194846827310520a3c46b90810fe6067412c46c7852245b2096d08d094a08b4496891320ca09cc250828f11ae042c84080eb121204b43634913852216bc489916c925b09cc2e083e7093e0a4435380bb2062078a493c2730b820a440e58171122910766bb85110839246e1568198922b06247fc49138e5a230a468c02911a11fce3f98c20839717047ac81ca8917122c12c4033830a09cc01947b39bea3bec3d9414f829e37d240dc4af0ee21b9440d8491226e371a43bc20f10ed24467bb894c921b2ba4486891309ee2452406ce311019241649c894f236e24121f8c3f10415243e0448f168a9b13142a6483595d240cc3a340c3895e3c74061480d901a16fa3b3c4a101ce33b44874707895e1dc437287071f0e20d2383c81b0e0e40343b34835906a3cb451a8a37024a273a487c0cf10fa10c2484c17921e63692414c1711052069a468c1711c01230e09781788f9f042c2da8e888f33) (ReplayFast.packedGroup 6 0x6840e5848f036a1ffa0e5c0070342123c25587710dca068c0dad11d134a268c4d3914f1f0216cc1638966834742d41e741a1800e029c0d088b481230304003809108b21ffc592911d1345024684680c1027e0244250828f000e029c0d080ad077e0aac3b787710ee61d146a486b9223a123c2e389a3134e1fac6e6848921be3d44353859b099e17fc31483ab0752421c27e8353097d06864de899a812312841e788b5118205f4136848f1b9a122432984ab0b36133c443876f0ee20a1c38187150dca35240ea8090827f001c0608451027d060658688a71e4a265209fc28b0922371c2d688b51e4e266a04cc5ad0f5502460e990c30d12024404c8561027e06d2062cb2522922a7a060c0c501820f2c1d881cb022e232a062c0c107960ec4003884e8183001c0e5908d018a0ad4060919f034628c42bd818112c903060e58007018a0ad40d084f708b228b40608a1089ef407c25741a192b6258c247912303421dc215ac86d10860ad424788648347072c00380c50d32068c00384911e4613dc4b141a3834621b2062c1cb018a42348cf858d000e029c04a8c048b1b001c2c688eb10b61ff415a458d800e124414587b10b5a213c15a88ca83431b9430840d989ee260c79689c8818b001c0e5908d0942031465380d9034202b422c856990ae045c4734153812a3032062c4a1211a0a3c003843d095e1dbc3a281531b9a1a9c2cd8423070602ac2b480c482a710f42578007039616443b886e50ede351c2478eb50f36054a062c7750da61dc4372858d012a03122c8c7710dca164206cc1a101b2123c8918dcd03331dbc2cd85bc81b30684247912301b21dc40a886e508b206622dec7450ad115ee5188ddb12c9068622c81a087c711645ac43c3a29a298a1b4c36906b1072e22885bd0786072c2de8007094a029c2bd857107c630221e1c3c307620f2c454457b8b7a12942bd8007014e12bc3b886e50ede351c75a83e30b1a17ce04a8c088af716f4252800707c6029c2bd8c088ba314b42f245bd839616f41d683b107961744293853d0792219414584511b8e166c2f245d18b7a072c2dfc3cb0762001c41683c91ede16322dec0070396029c2c58491095a1dc437285bd0af603fa2dec491095a1dc4372876f1a8e001c75a85918f3616367c2884e8b1715c4602415190b60544884457b812a3d2a2b8c0950136216a2adcf2512c10da62ad82588397423400384510522235c053849f0d4e19246e685110ca609d40e585af058e1224715907b0ae2096415c8fb50706108c6068d1906d2334a0e5c49f05221a9c6e68511233e09d40e58e310ab2438412c81f11cfd036614580d88ad30ec42c541e984ce07a2293c7e91021060e00381828a2b123c3e9441588aa105226cc4452285122e13d878c88c3001c338444f864a149a21fc1851d290e7e21f839e8873112471443d185060a1443743cf800e2132163c55d04f20b1c6fb84770d2215f47158fa91fdd0f263ec882687033e144c440bf8ed602fa163c2791bee1a4a162c2c515be0ec457542c5877a0f2456d4001858e0b1400041a39086218c0d1886e86eb46d45718b0b13220ade248913483c712bc3b787711a8e1b9484a81e315ca3cb453f41e39f0a25d475289928347124415a41a1935a045c5ab415784f2186c348413188b212446e2412f918e21942cf88cc817f22641d8889a8167080430c84cc806b41f40814007a11a077c098858f211a02fc1468185006a001c417917b0b0e028404f8fb109423cbc3a387d7025e0a342f986790f41001e098908d017e129400380b3045a068c21c40b3a11a02fc098858f006a02ca098d08d017e09cc1468185056e055c1148227026200cc2c085d082af02fc15b882f211a09cc1468185006a0dd40d08f8d045a07d47d88fd302ae04c43c4910f0abe3ce4083808f22961eec3d185e5086e0eb421e84af212e1dc40cd873d1f12232c39388c88343423405f8035056e20bc1ba81a100661614097c1e3025d068611c82731c0e37d42cd8169221e06821bac0bf056e4234139828d030a08bc43e8375051a12843cc8f6500650dd605f908d04660a340c28ab512950ade25280350701001e139828d030a467c117823310fa136414684a1000e19e43cc41e388a2202479686f10ad2224a0d0c12f09220684256913d0ee22dbc44941a1905a371c0cd828907622222059c45104e61fe424784ab0ee21b945b780b28337427445e415188b223a2097c8e911d62b1444040bf817e01f4097813783fe444a097c035211a02fc14784a500fa08b4110813702aa1144097883d212e124425587711a92415c0a88dc71ece166c314819b0a5a329c19d85e3193e157c2c38ee723720adc3b1419b8bca17840cd8ca71cbe24ba0a8c28902a10556117908c82a723a422788ea825f423405f812f006a11442528291093e37342448581233e194c11c8133034e2a140aa86a7107a329c23584230a6a0e0c57e8152825f423405f849f1b9a12242c0812f034e14dc116865304e6244c468833d0341055624f865302a902fe84680bf03bf088403e40bf817e078c0ef908c855b059462d41df855a04de78181de817f00d405f858f079d02fe01a83d108a2078c84680bf15fa01f411088291dfe41dc42f886b1e5a21ba05fc3d1211a00d40f1804d06ea1144230833b193e01f411088291dfe)) (q (ReplayFast.packedGroup 6 0x123403781df11823c9c6299129134d077e75483cb00de077c55243e7930e3c6c44c41d3a1ca1dc4372876f1a8e074c7bb8b4083a71b940e983cba2663b120e9cf7b1679040e0e990e50ee21b940cc83cb21ca1dbc6a38ec5047e403c3b886e5089212341368f8702063c9c4e9808f0916259a0e9d0e50ede1dc46a386e51a9206647c38a5914ae403c1378a3f1f0e040c52b89d3011e3d442af8d8d03a50f3e037809116622b74048806f09220f3c59787591f0e08bc52843cf8922116425587710dca002c23082a101fd074e85a81d287973e1c52c43c38eb6356a1aec0a91d2214442518275051e3e8419387210bf238c40c48ff121c2417406741a38dc6068c373418f815216bc7b48e91053a17bc2fb911304b2063c7da83c283c7038431a8d5a83471d541ae406fa11a01bc04881a303c60f3c22b8275014e0f2c25285f301520f9c2ec86150f2d115e063848d08920f2c25487710dca08bc24443cf8346078c1ba844901221294053846502a50f2622b8087031e0f0e7e3838286eb024425282a1014e11441b0c465181909968a78e910a2211842248091094a119468083e72226077c70c41e383c6068e0d1848d089212ac3b787710dca1d4c132432784ee185c7b190450af235c2132c3ed04ca03fa15bc7730d721dd43ca85211ace408484342a98a22115a103c48d089237520d1c091001504ae095878880df42340d1806e818703847c7406f812201bc103857107960aa406180c685531234871420780de078e230844907961234898406f8122002c872848d08921dbc3b886e50ea635247c2885b040e01bc47291c111d6078c1f682659c5e0ffa103d0e50ee21d4c1038f4d2225081e7bd88ea840b32cc00941cb8c6a1e420d1c1a30922112425587710ea61b9422483ed01fe3cdc1b083fe836b2dbc43f41a38122002c23080a70542002c88087750da61dc43728461079606d40e582330345072e248865b182e3c8c15441b580160f2c2308227034703247c28206834342643168a888337351c4fe8b091d6a2bb20b3c3bf153d054603487ec8123024484641319f0e28fa05fcae1229229fa048c131233e001c04880bf02a2230459d89a707aa3c6c04986e90da608cc795893282a304c404880bf02a2149c2488167095a1dc4372876f1a8e001c79181d3133608945b6897882cf0f3c135912082a3024405f8007134222ec7928b22826302fc048813102a2001c0cd83d504ca0684329848f1a621dc43ba87730dfe1b7c35c8f230dca268c0e9897902ce08b4479416788b21484034908702ce080c07c419b917a149c86c87710dca068a0a8c0071646123c0a84131812202fc0cd81b509220f5425687710dca001c79181310442074a0cdc0bf117a1ffc2488f810336088443941b58922001c0a8c8bb166e08144d040c1a29a293a048c151012220bc1e481b5045212441178151017e072c1df8233018224ac5279115153d06d60a88091105e0f2404880070922054441780bf036a0efc4cd8205164905460a88091017e20bc00382b71182269c7928b28856f08bc0038491095a1dc437281d31e4609b67c3887282a30244417815104cb001c05f89a71182209427b415189220244003882f017e06d4132822102a1099625687710dca3c8c0e941999f0e29520a8cf230263268c09889788187114419340bf817e0544061852682a302fc0488f15094a410c25280bf02a20f9c00380a704ca02ac604809b1a66025422c884f109212bc0cc914e84cb054425283e7017e0e0c74884230fbd054605f80c3905e024205fd0d5018616fc48080be81b3099473740c3800e029c06c80c3056e001c0a889930ae2078e228826c82a3001c24884ad0ee21b940a8879b10910546117879b08dd030e06c8007014e030c0f18151056f0adc2c5415188a20dd4193815086eb0c9c423813110ad036600380c306ea03648498771078612b206cc0d9045e001c2b4885b08da1b943b882ab0af515a61178007092212b43b886e508de1226308848888df3e1c42240d9800e03641e1c48f092215ea06cc4ad0ee21b947c280d9217a054206cc3c301b2116430889c88787211c0988568838b201c0e283588187129408782290442030c247849107862d62061c4ad224e12b43b886e5094a043c113822104522ba405580071f0e11bc42288ed08b2025403480c28af715ec4d841e383c611644198f21212915ee08b8b5a829b16d40a645618b6a17420e2c18d038912fe0a487831d2912267c38f8512e111be7c38f8512dd11b67c38f8512e50ec67f0801a86df21644238d8710890c9e1e5809504db438c07f846f08da1ba4373873f0eaa0dbc200855f04d9030600383cf12ce114411988f304ce19ca048c0c1000e02444ac88631e4a281a15ac3d51af63562136c5fd21c1074e7c3896683970f3c04c8364836b0f3c3ff88c10303124425580998ee21b9485a40918182423425280910a4e0f9c04c8181233e2cec2e08b290b42342a0c0c0c10122149c04c80070342123c256876f0ee21dd43a286e50da61e540d1911d015a123c2528527000e26844d189a70b421ef42e9865308b21fb41d581810a3a1484396806105b223cc19381788343149c45a899b164a04fe80f90d881330a2c04c87b08123001c060908d027e02448cf88c1165244744d34091a11a030409f80070122) (ReplayFast.packedGroup 6 0xdb68da833f877e0cfa1a9c9c31dc2271215ac3d508a212bc3b886e5056a23ec88e85bc856b0f5425787711a920ad475688f884873ddc47141b78c6222520d9c4470b7d04be3168635112104563188ac8821326b48a4897a8133435404c80bf022a04240d988a521ae239469887710dca42d42c7885a8213045488e91b70daa0aac3b8875304f2042486b8ecb13262c242fe8d5d08c104268db911d0212112422c8461139504262e082ab0ee21d4c3b787450e0646dc05683bf090e123c252812f000e11846b484650bfa184c0db83a918620d3c82d8109209906de6ae841c825f02b41df911d091e271c2d09121048608fc0db4115817e045409781b39d6a14e43e5412f891e393c4754115825e0aac3b78703236e02b488e8115094a043c2c38461051e08b41108fb102f6439c4a881b3159104562478114825f1704097866305561dd43ca86d30ee21b943b78745236e02b41df911d06b6123c08a84610892187c2d08fd90f7a0eac1d490db0ba60d4c2688e0f0f0e192c2b7412f894a0aac3b886e5236e44742478115000e1184224861f0b42119468d41159c9e273204cc0bf21aa04bc1f184910132435c36a889b15da114479390ab131218b4230409987c60d6c228828b0922171c6e390ab0b4a16ac04c8461022a393c4654115892212ac3b88d490dca3c9c2de826f0d0e17a408a40998516371c2d585a52156171c316863306da232c04c811486db12442e38f27022a2bbc1178b56822b124425587711a92371c13786b70d0e04541b643e395e204f686b8b5b1dc208bc5ac412f827a0f8c228828b0922371c255812f0b3e1dbc4d58d4708c21fc48078b5087c704f414583e308a204be2488dc71e4e04ba1f1c13d08a20a2c6e3859f16a626ac00385fe827b23345aa83d5027a2d6c2438439136205f478d8e0b0dca157c3b8869707c612ba21cc4611ad217f421c413d827a2332325d0a51ed5187e7bb8b788c33114404cc0991ed5185e35d88e68c2b01bc52b4253966218c4554415784a6055a20ec41d16b118462478e4e8c1f061c3c745ffa1ce45622f9c3d5077e283a2ecc9631e4a284a2e8c3bf14b916fe3168f668b7b3c6c4d745919e36272a2c6c3bf1565162e1de88ca8b0b273478d88ea8af70ef446641e7839e0a1c0f34579995241e45db45678ae2159a1ecc24f07b115c62b8885103bd15c61848315062e2efa2b4cbd921220c0c5e44567a1922f5a299cfe7218112a62548b1316bd032e0658df8858f063c3b08b8483c71444266418f892a078a0abc15704f202a416385b3031d149e2ab8c28833306646d444bf9e52093476b838f05721a9a120c2410d8112a6225844d162d115e82c86bf08ad122e1ab801a891315dc2c4865088df0a4c25f446d86a20e92163c739058d115e1338e6c8827099c7fe9028881f40a4764905887cf3ea43b143cf87da110c77843c3a0b23b243a543a589263c42103cec50f82081a1c9c2791ea90e2e1448497074a2e1435082d9048a18a422f843086eb14cc193c5810bcd0b163288f74856f0f847a242978c2638aa0ebc1d705d108361f6871b1d8900ee2d9803a8067061414682730b0a122c88980331f6240c450b820d071509b63168495201e1d8420942658ace026c7c28e9f0e2d081e2218e8083bf330c67e831117b1075e8af81998a261f240e3412b84ee04aa0c7ce91031e19720b3cdc11f0d031684680c1817e3a4431480c1018a123487280e107861dba062c09100fa002c230822f06e903060378091018a02fc148807d01822a84443848d08923c9c0b38979064e0992062d08d094a024400c806f017e030406280e121ca1dbc3ad84a3162a18a47a940c5a1ca1dc43728f77154d030605f806f0122030403e80c521ca1dc43728d2f0442055c56f8fa115c2128c14b822312320b1415b41578aba02a474885b30c9619447158156818b088412240c183ae423205fc0c100de024459880c515ca02fc59d844921662302062c09100de030459880c51552038422490e50ee21dcc37286df1f0e29644608f8f045a24ca062c0c100de024459890e50ee21b947c3822114b1030605f80c1018a01bc0488245089204c45518a7f2166221a098c449051218d47b340c5818a066406080bf044a01bc872876f0ee21dec6a386e50e5604c480c828514a63b1c5274199818202fc037819921ca1dbc3b88d470dca077c316840f1ae62b6a0efcd2f15c1066656f8f09166d031606080bf00de02445968add07262c82060c09100de02fc0608199018a43943b787711a8e1b947548f87045e28d2062c09100de02fc060819903be01bc872876f1a8e3aa4552862d1ae603120efcaa322922cda0cccb2d15420a242288dc70b3a2c82060c1df017e08a40378207044243943b78d470ee21b940cc826d0c5a0f546b980c0840f43943b886e51f0e088452941df812201bc248845100161184793899c83af01bc04880c721ca1dc437290e71f0e088452b41cb9d5203840e540bf812201bc05f8207166212448ab836483a71244727410387861b8a05fc3cf21ca1dbc6a380bf00de040c1178ae51d52089453f4103879e43943b886e50ede351c05f806f02623e1c52c8ea9045228d205fc06f079e040c0e990e50ede1dc46a386e503be2b9457080bf201e075c4f9903b07cd077e87287710ea61b943b78d470892))))) (q (q (q (ReplayFast.packedGroup 6 0x68458486311519059e070816685670acc74843818e8228041438a8c839712540e541a1880a06821b6c57f07550d8621e857086bf13141f34033a1ae00ca19fc09f0c1d0cee130873a85c3326462e42bd9806328a156cedf14bd0a861868bd084e30e0456d42498a2e38ca0b0c1610491094604d81cf0825092640f88748487073c22b41ef95a62b345b68a7c83ab18bc33741c98f52431a0c6c7a3031a05620e3cae51d5229fa0cfc98111223c94558419987aa162a0c6c519086d055610585e682a3061440185751e7d052e1808cea827b16344494109857a3252014c155005102f665482ad176d024664f84c71841017e1ee85611bfa0eac124404d831a0722023c14b00e2017a014c029080a07ba014d08d008e0d7c84680470122079400480071ed212941108451009a04f4014846b1a020efc0844029808e0794004908d1ed209c404890d7044200a409e8007009a11442b08151194e123c25587711a921b9419a8c9f077e02f4047838f0abe3d440ea858482a30a642f285e7037a3f4c6fe413d88a2024425283dd20ad00a6846804703ca00247b48091000e0884116804d08a20a642528c1901d6252c0c58747027a00a42358199079100a60f28009012208b4110813d0ac205640f28009038e0244166800721ae088409e8451009a123c25587710ee61b9436f81510bae0e3c0478029102e02f20a8cca701b610848348346827b0f742144109876e22ca05ece8521862162026c451021212ac248813c808f129423080470122002c05382a104a20d82023c4a50a9e1184846819f008e02ac116824302a1011e57481e500120a6460c908d009a067c11680471d22108c22882431a01011e2528451008e11ac03d854b186634045f48d13017a42e2023c46108a20bcc1218151095e34043b881090842108c372848f19d2343c02383a30742140c6858e1705c235fc6be8dd10bd61cdc30e8d070ed2343433283ef227a18da121c3bd067e238c77088e0809b067c8468461075a0134055822d02a3114412184af0ee21b940a890b506d9090e22884af0ee21b9422c8f1b1eee23ea026c19f211a0794004822d05323064230804d01b62ba41d684a5087a11ac211833b1d2212bc3b8877302121b9436f848f07c63e3c1b6824321d63c0430b4459a36a20fa223c34b106231421f1d10707c5067e846848704e207fc34941098ee21b940cf90b502110fbe2c888e887c7040413588f911de452447e41478d9a051a1e4cc3319e20e6c68043bd877a0f541e443cb879623944e38f2516a90f2e1ea857a873f1314260866086bf01bc06341d591ce452444941b38afe179a0cfd0b51361060e6fe8d2c830318041f7862b03aa17b209fc35f0e31030e1a781d880df435c062401984f2405a004c0990032002403789d28013026400c885d018627641ea800913be124409f89dd21d611944a9413f8186026400c89d90012277c248885d07aa163c79189528013026400c885d0186276484684a30012277409f84471f26254a09fc0990032217406189d9211a128c00489dd07aa1c9c4ed4019a11a030c04c8019017e04fc0c086d5098621b20c0c13f0daa06040c1848d1c9e28c4098822513d9060622881810ee21b9478d8f7b12c5060625784ab07aa12445154019818a42340618099094a04fc8cf84a30012006424681811c9e21b20c0c4a5027e467c25180090032112458a86291dea067c3b7875b091a439c6ad80e113d904fe09f80bf027e060422c839f08c20f2c43781b310d50f2e2308459033e1dc43a983cb1ef6107451643cb88c21dc43a986e50ede351c7bd83cb083a28c21cfc39f07c5116622c844914350f8e0c088430c32002a0cfc4af07aa439450c4181800e067c1f1886f0302210a1f1c19f000e0e7e1cf8491145625941ea8f1b0dda28bc3bd90d8873f3c9c1108538827f030425184a5001204fc00c90e70946002451690e50ee61b7c7fa822113d904fe003813f10d221b4421851510c904fe09f85f32369067e003845907c504fe5148a2d027e258a061c39f0946026484680c310ba2754062848f077e00240cf89dc81871294117815709a20064224822d0442439c483886d13da030c6e190e489a3001c2688ee107c721ac2ad8a10873f026486a839f07c6277c05f849121ae393c4ee43e3817e129486b822f07c600642ac8a31145a06ce8728f7d0365156625290d707c6439c00c43e3a1ae08bc00383e310da28c451686b512c514e64b2896122922552268c5d910d9130e0e9886e87c718440e983e2873f026486a886113a2280405f84c313fa1344122862d13ea0efc1cf44d1940227f422c849110c2001c26844c3894a1b542618019026208944f044d19e4e255a261c861000e255c79289f488cb439c230444784e6128c77a8ddd162a128c14e8fb3031218f221cc51510e910767a68d68827f0f5409f43a992e63c9453143539e4e25c215ad1b514f505861ea85d08133026403e41038206040204cc099211a0584117800703dd05860628e910946002411783a9083a0a740548f590ab208bc11084c30e5a08b472081f506a6058415a43a984420ea220ec45106da09ac1e4848f1efd0f264648ee111950ea605485af1d2214441178271075219247d48dfd08520eae1ee86a28753144414e83c886db215c770885886a70d4c1b6911d16a5) (q (ReplayFast.packedGroup 6 0x14e629c8ca68ab713840884559828a225a2a7cee1114514e662080f11c8e2eda1a4c52f0691145628a85391a0a0bd466b453985fe0be4665451599ce32f41858cf48a0f14fc03d450397361ed227bcf770dda1efc1378ee11f2e2b82268c49908be465a261c48d05fe2f92246c41302960c5417e8bcc82970c6418b814a882715a4848831b060a337a151c32f0f39097619a854a83bf077c3f085b72289095671a805b0ebd077e3f081df061a0bd45e641df977e0c0465c418983122b7c08681de8313077c12a825d1672062459b8eed076e447c7248b3a831306248b48b3a8313097459c825503be194c551831d03120eda12ec25d1dc22cda12ec25d201a0eda12ecd2f0dca1c8c1128d2b154509561518b3b050a09542468b3884ab095459b8b2d002e077c77683b7082609744d0441383be3bb41db8ed30bfa11148c842a384aa2cdc596826103be190488b8aa284ab2cb40ef8f09089a2cec14e8e910c52121c1e78b3907260eda0c4c29d0725059e24d8255030a06244028e7c81b33abc3028df2802f03640b388e5092a104c086889f04c2005c470862d0545005e209801711c6043444f816711ca0a147768bfd076d059e209801711c6036414e8393076e130c4708fa1111e11140b344c3802e238c209829d07260edc1e780d98826005c47184850016043444f8d2f0dce1c2426188e5053a1b5c1c9911f0ca621541db88e101b2223a261c413021a45a444f42a3850a0a8a00bc4c3113e005c77088e10986227c20984d111ca1904886888e89a3130c850889e898f12148b144c3821a104a257c15b070612b66de805b1cae3eb2255ccab0b9e32a2254cad723822b2a252c26122d5124623183db232d123e02a83a8891b098c8b344878c0a40ba120c19504821e92235cd8b2039032681380c888cb09cc80a446189ce13b42f3445980aa01bc77082aa88af158c823424f849e353219cc3390d3511460b68e76876f0edc8c7810d1489001e00384a88893001c3064441800e292221fc00722fd02c600380b08873001c4dd4433800e1f6a214c007111910760038a2487af001c1eb4413800e23621f7c00716690f9e00388b887c7001c54a43dd800e2b0a1eac00715a10f2e0038878876f001c53643ab800e29c21d4c00710a50d9600389be86c3001c4a44353800e20ea15ac007169d0ab600388c48557001c46d4213800e23720efc007166507760038b4c83a7001c5ba41b7800e237a0dac007162d067e00388ac83330254571416b9f7e0b9c1a1416182c206146b0807c82c31be421f414f8866396c21a413d8c9e16ea098c2d11d0e00bc5bf412f81e23102062c4e902d503067b48e72817f159c1b080bf03be0c3466740bf8632429a04cc0071cc101be003917480ab001c02a4033825e06da014c0070fcd00262b28563130d001e014800903a6001a004c0070922002484680bf013200cc037845106a500ce84680bf013201bc43f40078012026400383a91101002684680c5027a026484680bf001200cc23086150262161c0608a3a827b423405f8009006602640038a7b018b118422480c4817f02fc0e9814e817f11440a784910132001c255876f0ee2351c3728753017e066409e814f092212ac3b886e50ede351c04c819f1e4e0f740b08968833f42d4422419994e629840b0d1470201053e04c8007110229d41ea82b5000e02644408a7507aa02fc22884af09ee1dc44b98753027b1074230409988a20262062c00908c209cc3428f6a8133066404c40c1852606141398d8d04b2028404f81dd072e053c00d40998132001c0b0848f14de2d6a04cc199018a001c6aa84611f0e1b943b884af211a435c1e5400980120264060813d1aaa118453785d8827b067c060c1b5001201bc09e80c0836b00241098491036a026400489f51f0e1b943b882ab10c1084e04c8009000e28547c3848f0eb106d63949018833f02640048a6f10d906662488161a23212aa09ec49122320d92060c009000e355423083cb227d001e8468199033e001c09e80c1045e084a09ec5f90425030609e83ab033e06640b084a3030a001c1398291018e12340608233162a02a40678677037e141c25685790ee22dbc48540c183320eac0cf8007018e123409e816104e606d425687710eea1dcc36986df01822dbc53b82ad1fea28ea156c18520360a4411382ad1216023c795421384e6202c0c2901b04263a420dac007018e123425681b50ee1067e0cf8029075604f41f18161236a0eda1f1c029075604f443d8845087221fa1eec02914ba3c944b643b7805225c47928a608757079403e42ad830a09cc4458d8c833306640cfc441018906660048a6f0332002409e819f08c2031c8cf8f870dca1dc415583b707aa43645ab419980120eac0cc813d0012355423082ad1f0e2b1437688570f7e35620ccc009027a238c0cc88e70757467c6aa80c6833306648a642ad958a238209ec06f027a3da48cf80c7033f3554004413d805201bc7b480091d2218a41338d55018e11843298f870dca1bb469c87710f7e04f40cf81cf07560aac1568b56875721ac42b8287235504f600486071f024534247813d119626bc1d58a12879302544c341b7836e23a21dfcfc5019d0ef62c78848876f27145a9911d14510eae1338f1b02fa1baa0d9c53703650e761ce8c94874316242bb8fa88343) (ReplayFast.packedGroup 6 0x11ea067c4991e0902962858fe681334644438408d809a1a0c2e38001010b089403e40818a663efa026ceed00f900fe30282410cd900d601a8a7d021a0f8a01ac035153600fc7cd8a98807f00d454d8263110a0f8c01f849b009a2a3c04087d5152d020654783e3007e1a64131918b13c602a4748859b0c7e03f4548404d910a00d454d8a91007e013454b8f9312ee0f8c241906314663a4405485110d3218fc88f829d0936124c3238d2f07da076476c86e2809b1a641f18e910c7e18e40548511090646341ef8dfd152210f42498d2f07da1b8c7898eef0e3900fe1318a9d027a00fc54b804d151e09a469d8a3312ee140c08e89e2809b04f47fb403f953a098c0db403587c6043453e8885006a25dc2c7877d151d00d67cf8884803f2b547708ad68023043c10a8db5019e00d41a581a5084e10b41a6809900b205646d2801f027204240088211014e37fc0528da1010a12046db8e05056e35f2008c1a5006a033c6da834d069610b42138215021e042402c80991b4a04e4217815902d2004408384ed007e133487f8597049e307c2fd4011834a00d40678db5069a0d2c2168427042a043c08480590132369409c815902d2069c0088005020e02ec0268481090a0adc87a8caa8023085402c809902b205a40d28035019e36d41a6834b085a109c08781091b4a039c09c815d003e036c7978397011a3ccc08680bb157e166c11b81e505ae133c008808102da098409d416d88aa228209dcd43094a23a2084c2cd09060e141058e511e5d01361ac8557009900d60678db502121f2408781a5094200d42188477097500d610a80590132369409c81a50942056400f813b01b618a40b682090e1e1c443728d490e4a12ec24284831f0e067c11682310cb215342658f6d1a5642fc7af8034833f3ddc526416d842a016404c8159003e036c54e888502da12142418a9b151e09bc04a916b22822a641198a7c82db42240d24099819e06946da895f0a3614640a584a10862026423b84bb033d026623b84a10976026209ec281050a2a72067c16d00f606b46da883108a1007e0d2821500b2127c396813d2206069424f8db50536007c1a5842f0d4d020622a88c8803f36d40d281d3010208540678059093e04f40ac8231003e041c0b481cf03ca11048c59023042606ec0fd81e703d20f0464b4213893e351425d848303f6029c05d41d385e604263e4814a810308540d280cf00b2127c09e8159003e041c0b4815d0536073c0f28db502120d2c21786ab037616e400884cf01020d7c0fc8fd2821304240e98897110a023c14090ca83f7225c44282810ab1074e08481a7057a212a00fc1a501ce041c067821500b2127c09e815904620a6c6da803f003e13b405f834d1c76062c0dd801b00621f2405d81d3073a22a20f4c455162100460088c94803f3ea4748401199422eb462b8c1d003e1b0c00841e7952e2b4c58c8fc91635074e22a88b0839f127c10a8291045a3f3409e8e88819f06940e7849f042a0a447e682af1e1a1a9c70d81bb019d073e0d28215223e08da0dbcd6d152106a604c819e834b016410a8db880eb01d403d8053068505fe5d4830d191504de02a808a821f0264045c10f00fa06940db808b02fe171c09b8221085210fc0008289208106960bf813702ae11620bfc13702fe01f40d28e911c46104c155822d03f6366c1a986a51c86148449e41a580fa04dc22c417f834a10a42098137055605fc3d381a904420f2a0d4c4550c120a9c113835282ff1b94110817e834b06dc0458413026e0aac31782890d3a1f1c35c81a506a6115411681fd0c120f2a0d2c62f08aa3b3a09bc10f026e08bc1e541818b3e0b1a0bdc26f222d04de0bd81a5030210a40e78413026e084c2c7835d07ce06dc7c38aff055a022c37486ed0bfa11cc1d983510e7e43841fd8eb0826f073c7c38b610dc6351c38681a90016038407981d30412057c09b41d38c5218d474881b68353467c1568b6d036d06960c084290b8e0004087822f1b0e0f2a0c0c229021d05fe7c383ca82fb1594823417b821e0ea411783cb045210a488a813784660d4a091c0570e9d03f624986ac81bf0dd479c852a8117125c15640018002043a037c08b04b10006209800107ba0a3c03783ab0426037c7b484a31d22107407e817b02fa0d941398121877e096207ec3dd083a0a1c0e7826716c20484725808f012a024c1f7902506c9037e109841300de0eac0e7826703a60a2406f841d0246092c69c80fd0f36023c04983ef22f60d92091c41300de084c0bd82b50246024c0bf827306c9048e0bd82130756099c07e846b0dd21b9c090873f0e1207a409b836502460d841198448826f09cc23281a507de157c7d240df83a60a240e782670826037c1b28273026e05ec0bf80fd08d61b8c090874508ca0fbc83382b482ff0d940478095035210e41f7413784ce073c0e9828901be0d9412581e71a72048407e879b011e40941f740df812605f472540018826435c03e8055086610a41f3828f02ae06dc1448137091e026c13590b50dc61ba469c8d470eb61cfc0c7800b045e0aac21f82ad22d606041a8849701b6037c06e86a1183216a42d180ab03fe43842af8371000205fc35944138132005a046c18b1e6602340e18d7d1afe149a0a5c413091a052c2618bca8ac7349c65685cb193915462a88f410b89))) (q (ReplayFast.packedGroup 6 0x9ec424849b049a1a9c09b88710d1e103c121809b1106122444c42838bfa18243028871026e228a140c2a90d5109ce5ad918b142509a617983d6849f0bcc16f406785e612f200fc067003d092e188801e848f0c4c00f4241861e007a11cc3c7003d08be1dd801e84530ee400f4227875e007a110c45b003d084e1e9801e841b0c3400f42098616007a032c065003d080618b801e83fb112c00f41fb860e007a0f7c305003d07a6181801e83cf0c0400f41df85fe007a0eec2fd003d076617d801e83af0be400f41d385ee007a0e7c2f5003d071618d801e837f0c6400f41bb862a007a0dbc51f003d06660cc88a2836b0ca425740c58a1e03120d7c9ef070106b62738338826f131c09b41a9872604da0d2ceed026d067e04481c4830b1e7486980be8253091409480c683030c2400f417f88a6007a0b7d1610d2905b61228f07018d05a631d87cc8237046c2048407187d056661b811b081632420aac18504e60a3412c414b8906069c87d839082870da4240406b80d6007a09fcfd7046d017628d805d236504f60b48e8a823b3ca46d440f38a36143c02640bf817e0d3400f40ef878a007a05acbb302be31ba02ac6e101fd013e2768df080530b6c00f400180b2000424e80288003000402a85870532013c6a7810a800301541bd83890002007c25080b481a341d46fe40b5a0ea017a058c5611b3d00a6014808a80b30434087405580b20154086823a80ab01640458055047101660008f71003d013e7e391a301450006179803d0002119a003c3f11bf9000608783df021a013c179803d0002462c24e8237003202d40038e27047614dc0b9816f068208dc0f2815d035e02c402c80d101e603bc180811c81df2eec62e90cf18ea137c07740f389ba0bd417d8c5d1742009c077c6f5028503461a0817f197d02c6802861d0be2041c21d4059816201645e18301199102c667282a11975016617a82fb17bd013e14c82f3000202d4087810d046e08ec02781bf037a07d47238178809f043c1ef85e4807b469c087402980aa08da003cdcb1b5e1792000c0f305e6171c01e810d21ae3da400080c703ae00a432d80071dc20772003c2f308d20b6c0038cee807b03cc17981d7048a171c1ad8299035e04f4045918b093a0f7c32d803302163f1c8d1803d01de01dc068813f047608dc0a880a3193a013c05882dd008a31da027cdb502aa145201ec0f3053204f4045849d0216468c7e38245231600cc32d83df05e6075c2e3835b035e00f4027805903860614051813f193a02c60588317029502c65e98b83073601fc058414b86020c641868cf519de389c65e413f985630b41808b8e827b03cc1798299047608dc0a88055093a0f7c0858fc72346028c6f380ba81e70a6460c80db0b8e04f411b810d0116000403580f2827b045c14c8c190942036c0a8822d026e00647b9843d20fa43c208ecba917560bd45d34117847608e4086813680db01b400f41038696052c00f405b80b61d3a04bc4810112042a026c34703be007a01fc2c3003d00d622a803e803f04f48c7804d15b200d4567811d223e007a01ad18f027a00d408e801e806b463c09e8acd0926047456b826f07aa013456c8641006a038474886290205013609f8097027a463c0268ad704de045c56781010dc61d6c0c78159006904fe09e918f009a2b5c08b8acf01871814828404d827a463c08b8acf027e00d40268097018626141359116818704f48c7816d13e220641ea813f006a0a242428117159e125424e8243147a030c106416d827a463c1ea8ebf15a6045c567813f030200d209fc13d231e045c56783ed092a225c1ea804d012e0f3c51e816d130a3afc6ab8ad313e236242c78edb040e2b2c7af87c5027e1c120b6c13d231e045c567804d012e0f3c51e8445112e3c6c37386df1966088c48b4159827a463c08b8acf09b2089451e4117823a045a084c289021104768c7813d07aa01f40ff84c6809b04f48c7804d07a9045e09e918f023a261456b81171dc2025a08bd18f027a045c565889707aa46c47c98ad2823b04f48c78ad704de0f54770809702b2040437186ed1a8e1efc8069047147a157c112811d236207ba08ed18f027a12a408e8ad282b304f48c789f115ae09bc08086e31a8e3ad4566413d821a06a2074d08b01d104ee04a8fa48273445c122411f84c2445a08ecf8d04021d92084c62f03fa3bdc50587a681d3042469180e91a51042608486650cd6347a084cd250cce344a074c6691a3902e622f808d0d01025e4588097163e042456a826101722c646b68b108173025c58f810915aa0a1405c8d3b133102e605c810915aa025c58f81b51d7e2c740748a050fba2c42074c10915aa025c58f811d1c92292a05cc097163e042456a9199161d025e0da8529017222c414e81b5161e03a458e84850dae0e4c4cc82611496404c37486e50e021c8c86882470506025c502918b163103a658788b10152166c13180e91b9e2c62074cb0f116206d48c58a050e262c4205cc1b50a5206d409c88b102762c6458883c1193e12e409e83831842047c0748fbb006a2edc14080b92195047e13088b102762c6409c8e91015214442cd8b1107820a740da906314960e4c58e8d4b1f26157c4cc8e670c8e0cfc050811e827b02d40838538827706d48c58139940a042423a8ad4821304340da40fd88ee) (q (ReplayFast.packedGroup 6 0x1abc36580ae8877344c66982091a0110c6284808883430c6c15641158342354c08a442f972a2e4c1048b9685f32fb417c8bc285570aac6438ca104962eba184c2bd061110461898e4503010c260d38308845f0fdc16790f905a213047a38102844f08bc113808a83030604208438d86e20d8219cc2c5071a11f41b0431386260ce414dc31305362ef40e78bca85370c4c0f3820d196d065e1ba8197053506060c081bb085d060621881dd030232e2218c431198510ce21981d30483090467b4439812626320e9c1d703a6344a219ccbf07aa07a60f48cd88863074c66f442f882207a41208cb4885b31b40af8bb088532c945ab8b7316a108a6114822f002d10761628d6a8827104c045818907822b6a209c413002e0ecc44d4413879a0ed45754411821e330465b81df199d043e0878cdd03ae33f2087c1cf041233aa041c083021d103e6ca810e86330c64087416f82de043a147c28f021d0946128810e85430a8408742a7854e043a163c2c7021d04a6094810e85530aa408744098baa043a139c273021d017602e810e817302e4087414b8296043a1f8d1b1021d0fbe385810e87cf1b3c08743e39da2043a1f0d183021d03f607e810e87bf43fc08740cf819e043a1eec4d1021d0f6e248810e82cf059c08743d7a32e043a1c5c38b021d0ade15b810e807700ec08743d58ad6043a1e9c749021d0f2e379810e878f3a8c08743c5a31a043a1e1cfe9021d0efe811810e8777387c08743b99de6043a1d7d0fb021d0eae7b9810e87533dd408743a19d7e043a1cece05021d0e5e709810e8727365c08743918932043a1c4c45f021d0e0622e810e86f7118c08743758936043a1b8c49d021d0da61ef810e86cb0f6c08743618976043a1afc4b7021d0d7625a810e86a712cc087434d890a043a162c483021d0aae1558c85048e2eb2156c2ad021d0aae0e282aa83eb12c4087411982f207d408c429b85360b121a5c34b069a2f841048bee869b091c1068d048697335c5e281bf199504561a58f0902290d2e5bd8635158d0436086810e863712e408740ef863603bc0454347821e040c1d682a88113152c1868542809714041cc804b01110c9e29b8326868313b405f433f97ea34240f38cf884d331940af8ba6849f0ac4885408984d2093a041c0890106365a022c0451c490c3e1f684451e2503be077830e855b0ab419f856b048e344a19fc1c504963362156c2ad17d10ce610081dd03022ee217dc54b061a360a16ec2fb05b9043625c804c8117022c086918f113109fe464862d1199097e7118e468283344c8698cf081b3215c141884901b2216412f8eaf0f7e1cac0ca862904fe050442d427f811639f413f8f6081b30a0c42480d90016215c69786e50e46454c42d8653108e0c7419c884481b303641418848858b1044186854a81b3215c162885904be0362162c2c5108a215c0458279067e211c8df8f0910b50cfe42b82c5108a0ce442d86031dc90ce614e81a8858b0f3c42b42af812a024c4cd409b917e026c42c4143855e0b12037c06f0285056647b859d1ae904be497867f025e2eb208dc11b02b10c6e109823903110c061808bdc85bb0b74666431986320abe15781ef049632fa18cc5d50ad6076467842878a0a0a1a096c04b02590c4e1898cc1177607bc65a43138626092c0ec8cdc86272f240e98bd686030c04663430d89ce05dc29d8313061a320c16e84c1062f388c6d44313862605dc29d812f194d0c4e25c8312862b064c5be43138a6e267a162c2c519190c462128eb8861f062411c8016861b0c342738c88861b14ec0e7820d09820c341068e59176d0c360bb8ba8861708345fa4309a31e261a129c62d04a50c1e2f2812300990c166668be3048e341a181cc47041a3112180c1d9041a338a17fc5fd026d0bf600c90171f96160c2ae84be85f70bec0e781e7178d0bee5ea820d197d0be6104824717bd0bde17b8cd1038a335217bc24704963442037c06f09010bd64c580d9131d0a0614086a685e7344c0df8d0085bf0b7c6698d01041a2fa216fc2df199a08045e342df8302092c5f140e99b5e03a46d440f980d603e216dc2b11fa9042622a810885530aa416d81ef03f6344a16ecbe303b233a216dcbd519d233dc25c81c519e10b3615e81ef17fd048613e8120858f118c7b942c5975a076464242c3849a38f2158c3e1021d08762d782b0831b08740c642b59242181449142438382090a157cbc703a62f52156cbf1055709045e342a997d22fc40f48bd4852f0a5c09b42a7858a16bc8a842a1931e3afc580412f854239d40978bb68543324c0f78bb68523014c71f428f81fa3152143c04904061bf2134c74d04d10a1600182d482530f84094407580ea02fa141c10d0115094672e86cf026a1c2a04bc097016d090e2d88f6c83c705fc036894482df118c8c1412988ba43fa082c5ef03c502660b78899126e022c082812908860a0c13c809882df022c082812902de09e413d8871078621220b7c08b053a3d52082c08b0ca6220c12184850cc6041474885ef074205bc30d8866820b2264748808b0ca6220c12184850cc617bc082816f0d2a186c13d887104a22122082c5ef0c9e022c346856d1c5647244248017020a2182121c08b090a126c34781370d2621c4126827b0d4e212412182450ca60e8444182511131090e04584850d26) (ReplayFast.packedGroup 6 0xac408f80b3011a00441f8808b01fe1b9c36f86e30a7a013c09188eb1196125c1a8871d00aa0fe416080fb00c202fa091c11f016600441f8808b050603fc37287230dc6289c88688a51136125c1a8871d07f6015208fc0b30022023402c80c70236450408f88948237220c0bd88a28167004404680590166228c8b488ea8167016400880b3114a461c44a40b3a2d2013c1b883ab01160164441826f02021b8c3768d470e8a1efc0eb80b30b360b6a059c49706a20a2402782b101fa1a841c5862906ce1a2c1e140a594fe2aa46f48aa68023029400880b305b60a6460c81bd01bf38ec03e40b3814a0044059839f0a7a013c15886bd0ac23f9c14b40b38a7a013c15883c30166037c7f390c1009e023406382b1049e0e1c16d814d0246046a0a6c0bb064a046a06fc53d011a0ac426485b501be177c7a08371058d02ce29e804f056215847df4011814a14f402782b1020e00448d18371075602cc1e190c10102053403a40b3873e0bdc35e4011820e14f402782b103ba00441788831068611841ce40118562013c07e853d0786380c17281f1017e0044275824e8023013c158801107e2023402c8299016608d431280730996093c0e18f2f030e165a0f8c04f05620f0c29e83f109e20fa48608211017502ce05981f903e238b2052c53d009e0ac40528271053e098c08142f7a3460a5a14fc3c309e20ac4027802f052f0e741c642718a7a013c158834304c7098c28982da84c714f415888aa814b14f415880a50c8622aa052c53d009e0ac41cf86bd06e20eac1f480a505ad092e0538c088407069c10141d383a633c2120c3ad055107a60e98cf1048232fa0e9c1d303d1053e1c8814e84070af406c41e983d2334a0d1d1690406075c02c837115b608e45768ee103462bba101c059075a45a40eb813915b608e40468aef0a7a46742af85e683af0a0c44d41a382720eb404683a102520f5c122843d092a075c56d81a304e1075e24a8f09164a068c8094163852e103a09cc059231e104a088c04f07ad035606a801700b2104c3be811081ab0164209811101aa0f344658ca51f3904460888059082504460c4808b07822c9c131829f0222058c7d0911f02722a7a0b1c18901160f045938ee1085104460c4841301160f04593826316522e6c85040d587660ed400b404f863619f433c867f06f60e2433181110b8e013c101877701aa0d2c12582f705f2075c18181bf048e31d40b182ee86070c445f142f98606080a17bc4d509a60be40df8cc885df13ec29187850091092e33f804f19b204441c4837b063619fc10180d5049619fc175c31b1a0d035602980d4840719fc027837b05dd013e18d837b0cfe0444027820303610a8e1b8810a809f013c2f34111863619fc1bd838902220bdc1758ed505460c141bd838902220bdc1758ed5054619fc19f820d03e90cfe19f838905ee0a8c33f8bf0867f0dec1c4811105ee0bac76a82a30cfe0c4610481f485d70dec1c4800305d50bde17b831b06f619fc0d842f782220c6c33f837b06210ba61f68e6301fd044618d867f06f60e2408882f7067e341c5f1824705d2333219fc24b05d207d2125c20d04122fc20facbc7037e3362088c31b0cfe12ac1bd831b0cfe06c41c481f502220c2c1ec802f098a01dc00b8e4d001e092c3f9431186d60442185c1b11be20442181c37b21f90bde1c482a285df0c6c08842d3807e32d2168c31b19d10a168d18de084970afc1c2420387120dec17441ef86ba12020eec39107020d8208ec7f507750446088811d039e082467b4111999a044468341d7885e0c0c12381bf188506c60eb81dd0362079c5f841d79a0e33a40fd8be28363077c0ee411d999a32fc0ef8cd88223075c67440d585de179200ec01d003e0cfa057c1a717fe0362011c01f003a008c5e78bdb03be2faa011c023037e079c67940239a0607ec670401f863600745fa8cf903de346200ec01d17ea008c125801e80470c2c684401f8636346200ec11d003e02bc3e48cdb0046007427a8470803b1f2463f80d521fa0aec6268d2700921bdc6d982e90722105c1c284f5181e3184310801d099e13040888da903ca035a06ac7c918fe0b1468882011a060dcc06e8d2701aa3a4c0b6840b1899035628283910902109c626820300921bec3b480d50f3e3482011c02319b504764098cda815f007c5e08beb0047139c1428dae803f007c5e080230f3e2fca011c02317ce06ec5ed80af1a4e037428b8da900060b4206ec2c506e60c42057c02317ce06ec5ed851d10260b141b987c9174602bc202839109ea1204238842700ca2e62057c16d1d26102c5cc402390260ba427a8b9d09ae10845cc841f1a4e105c1c48391080a14741c28b810f92008c5d1847100921bdc6d9811103ca01945f98d510239019633280dc803f007c0df831b1a11007e17b81c500d6019400f81bf19fe02bc3e48c7b0d620e4420281c5037e33fc036806b058a0dcc1b48481084a005c2138d27036e312c14385e90f3e345a057c77718f613fc74982d322be37ec625837f185e345460581b100fe02ba174c2eb05d2130414242f7837e147417b831b19890f6619b90f8832f14242718e31032e36b20eeccf7037e2f520a3c3d9046d044e0898d0117d2079c6784113822608040f78ce882272f540ee8be281bb17a414340af815e03740a340af8226)))) (q (q (ReplayFast.packedGroup 6 0x1760ae829102a601e4099809f00b902861b2803b0bca144c02f88aa80bb04cc0a983e100ba2ab203cc07902a60d9416282ed06460cb4050411d858a13340c18544814307748e1407982a60d9403c80a10a1a0cb408e40a182ba0a4403c813302a60d9405f809f870204f203cc15d00f204cc0a98323058a028404f8379026a04f6215892e826b0e4417383b082670574099815302d201e409e8578826704cc0ae84c1006d04ce0a9815d06ca05a409a84cd09de0e5c0ab83811b3e42ec0ae836509de0e5c0ab804f0266016411e415782d6055a09ac2c5026905a61b282c50a1a0c8c27484cd026b0d54696813507dd054e0ae807b02a61f242bc415382ba434c286839102a613a40b441538a92054c2a3416985da1f24556415b89da41ca03cc05300f1055e71f80be81f3088407c4153809e0eaa0a6c345062505061c0828e824b0d347d7410f879a0254368410586e63be424040e993fe2bbc5858ae3024a228a060c2fb08623eb2044c50d011102e61298aa50c6a2cfa01eca8115160e9c53f401980b200640878af1007a00ec074889b00d610f44a2825b04de405c577401981d2006401d803d0172198c01680a91d2214442d782bb01823f2c1d082fd020a0ae427287d10099030601e801900763a4415d862901723da421e8663005a119c329842310460e0c0a68261018239340358c9f0f5a077c5ea401981d2043c05c88cd00323b845ad4019821e02e41d0801913620cec53140e981723b84074810f02822d6c1d089b11f3e23320a0c0e9021e05041398b270eae232a0a0cf6901d202e433183a102a6050406c875712b5054e45a82af0c1505068bb8f9f10c903a6087802d15e22b6c01d80e915de0e844c4889b014e024c11c8c0881d3043c578803b007a10f405c802d0d0603a2087c02d02820e840a9810f03460abc125410f821e054e02c91691135043e0a0901704b600f40878381087a01ac4a2414180b202e48b48140821f016405c8245021e226c0a083cf074229044c481371e3617f4825410f9e1202e2074c6630c0a3ab412b87b90eaa100c1048ebd1a1900f601e8455017100f605c802d01d200ec08782c1007a055c1ef815316b618143a88f7682af00f405c802d02ae056c0d180c7089a34020adc02d06e20f5a0abc0e900762d2c05c803d089a03a401d8b29021e0b04466809505d1054e01681a31a01043e074803b005a02e41b883ab07ae11546808cd303462d6c1b18b2881d300b40878391075608bc208802d021e0e441d5822f07be02e416f866300a63a74074410f805a043c86981531c8a0c4a0a9c10f06e20eac1fb410f86e200b41d58097045e1e740c040b9821e023604680b90022013c016803d045d02e6008804f005a055a046c011009e00b41c883f1045e054c046815b012e01ec72c8e9d098208c405c415b9c4636ba0a9c011009e00b40a94157830a054e0c085070625043e087805915d9043e016826122d22d64054803b02fe078c49c81530ca608741e38b4708ce0c34087830e82a734bc372872304c23fb4558414d9ec2232a0a0cee115dd048e01d85c482430dc41f04117822e048461281d9184d04860f3820d1845045e5c58b89039e2e1a085c02d07c902ce01481408137026c0498122805b0ac4059802d06360904158802d01660c6c18c836905620fda016c0b306360da4158807b0f5e00b408581170bba1e2a08bc2b106d243e4219410b85620da43d782b100f60da408581a70bba045a085cd9302ea074a016c2b106d202cc18d8121005a364c08581d2824302cc18d8369056204842ed810b21f2074a091c09b012a2692090c059063602cc158807b06d21ebc08581210bba14fc18481530405048615885e1022f0ccc0e9410b856205fa059c0b300560e52059c2b106d2204c1af831b06e20da415880b3036a36c473a815b21a61434006800315d202dc2128359099619dc32c40b7a16210d2059c2b10341025e11780be811b13248e681688103434c0a140759e823d2432b403b9d2200ec008807500b2086a01dc03b0152175c2d985af053a3a4403a805906ea3da4158810b1ce602042668fa90bea023435e830706ba3eec04b408181520a747488f6906ea15f42c0827d010e0964107812080eb00ec1ba82b101020e0405482b30bae02cc153836d09da013405485af00563d5c858801500e902ce08b8375007600440ab8e910152175c2d9808107020acc14e843d1ed20ac47e8865d0166076c2fa82c50902082c20e8ee9009a096c7dd80b70706047e06d90f0822f0dd401d80111d2202a42d985af01020e0414e858704ee3b9c14085f5030e01d2059c375054e3d247a08c4f0cba3eb2046c20b05ad02061ba82b106c200ec04080a9100216cc2eb805481030f1415883bf00763d041ba83611ed202a414e85d7189e015423088d71eae02fa01dc03b06ea14d415385410022045a03ac37506b207ba01dc2b10bcd0046158804f0a7a004488f803b07a6093c02acfe71b6e3efa008c0110562013c07e82951e7a01541e1822b043201d202ac081002208ac02a40818a7a013c158801106e20eac07e8f3d0982020203ac53d009e0ac41b8810b0492111a02ac2b1009e03f429e808d06e23cf41b080551fce132432283c3044a189202ac39d00e90046008855f049d004600880b3011a0154638889280ab) (q (ReplayFast.packedGroup 6 0x4d2022c02d189e175c1a04021804600441ee8021006e0352010c049009e00840224049809e0a3a022c04f0f6d008e02780450092012c08180230301012e02780450092012c028c1e9094e007a025c3ad0092011402782a880930124749801e809301140258049089e013c0bf843a8097012c0298e4680970114027802d00960f92024c045009e0174024804b87220b141b0801f055a109c73d404987ca025a022c0490cf6014402580451c8a07f428e804f17d201b4059883880a30a0c028405d809e00b402040519c8a013c020810b009e3914020802d002e011445b83ad223e147401388411072056441b4045808a0126722804f00d60142022c53f045605cc1188e450cf6013c02e804500ca0f94162804906fe0dcc1be814b21361a3c0018daf059a0dba032c04f00810176722804f00a305fc5f44045809e19dc7228173045614fc119824521a60dc474881fd00a201ac02e83e5008a0b141bf837306fa12040d382bd07d6216c0e5884680bb013c1b0829b058a08ba028c05102720f9404f4051858a10241b04049809e39141c882c506c2011600f8e750631006e03980710035010e0d2807c80730fb422283fe805f0bd44c8402b8832007a012c01915d5008600f83251912329c1fe8e391961004e0298e43194e115400f832b006e0b9419880131a0e04e4816803b00223044699817103ee00aa009c15d003e0cac0ee834d019e00dc1728325066200846808cd30272171c03387870e6236cc0128c0d014e0644009817118bd008600f815d00fa40b40108ccd180e04e40b881f7046234cc01d802b8f1222aa010c4d50042149403384ff0b8e03547298c7880431e1c39883fd0042343433a8ebc804304e401280111d7a305200fc039005e008400f802b072a017201cce45003d00be00f807b02ee327c0108ca904123222010c01f0042008e03d844f02ee324c65481df193d008600f90f9003e00bc03b805100f60574726844f06360ccc1ad837f0042008c20283af05aa133c0bf8d1919e230cc63e8d13181a317c27e807f024e064c04e86ef0b861ccc022812c80470d7c1a9801f089e0c6c1998c4102da07f4678840d020a347a010c1ad003f007c18d801f1882008428e81b1004600e45f18209178e14740d8804f08ce13d4202841f17f61f246d4892f174a35440328bf88073310412381bf199a0aec68780390b26343201cc1bf048e333427a8c5d02ca013c23384050f92019463c4023804214740d8801f188213040118247037e188466640238a3a06c428b851b0a2613245f18bf7174a2fec10485cd178e008c5fc84d30cca0bbc0218d93125d008e26084c9009e3ca430e8467059e0d342078377083500865db801f0046341c713801f05ba0aec68787c918f236bc6668021188201b402480d70dee39e40f28db30ab63172011c0230072083464440399c4e007a011c20d03ea1ac410681f5003e013c620846703620e4420f8417070a13d4692820b1822318c3e480390045007e00f804182260b7c02080810112341c1008bf0811307140dd8be28103044c16f804105e62fa2020d0d307220d8416283f68073320426d81930081007e04082ab18821e7c01c817f055600b45f48d1d1a2607ec036806b19e2005c18f801f0b92346c8d483e51bf631f406e840500ca347a040c08105b245740a14081988202240518081000636c2044ccf121a6101401680890cc62fa4620806d0cee19ec68f8d1d0bd21f241438c7c810300b484d8143011202041c88677016d028e0788bd4806300c486280a2816b3a4441080a881433164629405d863607a2025c2450772031a00ec01d05c2079c18a8c5a804f009c090802700ba0284036804b0225027e5f08bd7080e2f22025c04b02ba028404f854b016a139c1d785470a1e04ba05ac027014201740a1409f804e028402e83468097009c050805d009600b4089404b804e048201bc3650265009e050805d004e043418d804305960284013815d006e02f2021c027014201740d840279c4e009c0ae804b00ba028401682dc804f0574027854b06ca097402c823b0086028404f811d1ba203140a98027042e03cc69b8562804f0d94050805d06b631a405a855f004d04760ae804f0a96097402c823b023a055a05acc5b085a172c05a411d842e0ea204fc15d009e016411d862907520574027854b0702016412283650086028402e809f18d236d461c840d1915027e062815302ba013c2a5838100b20914034827f02ba013c6e8854b06ca097402180a100ba316c0af809f01e634dc65785cb195503160508bb68087013c0ae804302ba028402e802d009613d416e404b805a0cd408e404384ba152c0628156804f171c1d6814d009a05a40ae804f0a96316c05a826909c22704013872f0e6610b469b84f900862ea45cf82c90095010e0af8c67013e010a0b4c04f02ba36ac6f78bb118da13a40f6415786ca0174050804d02ba2ab42748036816b02d462d415380d2005a09ec24521ae031a09ac04f08cd0476008852d0a6a0472099c2c503b902860ae87c2813f319c1cc8c6e80bb054c02e8321024101760a9805d02ba028409a8133013e0d9416281dd085504d6286832307260e5c1aa85311a6d028602e815306ca0284191832d067102860508152813f24bc1c9847d065e0f8203cc8a51142228c302862d0391) (ReplayFast.packedGroup 6 0x3c10f816100e9003e1b880050002001c1ae80a300060034487801d0076018404d809f22b60044007909f008e05e2007c00100c2026c05b808d0022033c1218155046d00361b88001016e000c0518061013e026c003835d000a0234008800f065e0174215800d058605e41ac84ef1abe120479c846f0be20f8c7a48df5027d003e00080190006001401d808d002200b400783a102c2031c32d8055006501061b885a68067000401d808d000a196c0018cfb018e000401d808d005a012401983b51915003e00080b70006028c003835d011a0044007846f009a058c7158041046d01361b880030002018404f80a3002200b42cb84ed009a011e03987d680830dc414683b904ea17c4746806e801f0004002803b011a014c32d400386e20004030809f0136001c1ae8005002200b405080c5027a000c16c80bd001e006402080b700da0154023848b1abd01b60008061007600440e0808722b601b419b811880830dc4000800f000a00ec030809b20ca0afc05180410032000c16c813d005a0154105806d80020184008802d009a020c00d400f80060004002813d00c2026c0168019001e14442da905b00ab31042068d0f073630d2007c371000a000c16c800100220314030809f000e0d7401d808d099a03541fa848100aa00ac32d40038002018404d80051926144c001800f1b3d000e1b880011926001c1ae806d00ba000c3eb406d8002018404d8513013e048a02fd065057d0156000805f0146160c030808d002200b41ab8377009a006c0f08599045a088c8ca4041800200ec046804080a70a541514041a0ca3aea015c22300f900761b884f2800f0dc4003802d06c2001400080610146026c009815b0a263efa009c00100c200b41a188311b6d001e1b884c9005a0d84000800500c20154051400586e200b4000838101fa10d400285f70c9a05041728129006e018401d808d014603547a48155207608da002c005000200b40a082e5006e0e04094806100221334051809b019e004c02240058002018404f400180820074003807901020224016807b06ba0014015847f06aa01fc029838f00da0dc405a85c5000203b4838405380f200642eb801d00a500ae1b8802d01a20f9a002c00500f60d740158040800b0dc403d835d008211fc03b806d1e76188c1ac800501a501de00c8227003a001c03c802d01623c5c4878553000a003403b8301022e02ec1d182d3011501ee00e8007005a1042020c01d000e00b409a8410803b01e40408e59005a0102003c0792136000c6d7837100f20fdc00381350755001e1b8801f00f20fdc84d90a3020e01ec0d684f50102023401680070176036400e80ae80f3097c06b404180f2010206bc0dd005a0c5c26080d70081037601681b081af04d400f842106360c2a06ac02d1155033e0168326818b00b40d94001811a000205ec365033902e602787e4816f00b42b040b382a20042058c5d7032d028e15b801081430cf4008409f805a46b204ec34d0dad026e01685e4812f004448f4091869a4492044c53700210206297801080ff0d24008407b8b0e3fec0084079a1fa007a01ac035047e0652034c069021d01c61f0801e80cf07fc09b40618a82004202bd17108020bfc1db404b814208fc76e404981720a92008c05900c2012c01b82450092015c008823d04760a4c033807100f241f48c782b5014101e6030804b006e012402b8011047a08ec149806700e201e483e918f005d01e6030804b006e09140168079004e13240248057002208f411d829300ce006478d80930dc630141d290bb03720d3c6cf804d04a230f44978215054501e61b88061009600dc12283ab087a012402b8011047a08ec149806700e23da406c918f00f1018603880490096015c008823d04760a4c033802d0bce38740538c05196232a4699866500c101c6024804b002208f4016856102c5019e0168f8d0ac246b47b64061813627a4699405780c2019c457839100ae012c19685350a5a0044024802d06c20a6408387fb0476366c3268e110ae5019e0258061065a01240088331005a0a64151825515d208ea030c04900ce01840de829901bd01b601685e280cf0064029c02d00a501962c183e3033e378a030c019005a024202ec02d03ba02c2029cc9f195e0e64649404980b2012402e8053231e2492029c05d00a60064030918f11fd018624b8eb5015a16b43c0405da31e0174024805308aa019202ec371005a01841eb80670092463c583826f00b9019e008804a80c3463c029806100ce3b8449183a111e2024c0188c0480cf01848c7843d00a60124032c0691dc22514659825b04d61b6c36e8d470dca03fc0328b0b00ce27fa032c3a1202e0f22030d18f009e171c024805d04de09ac1508b0680bb04040cd86e280a70124025801100a60184032843d0702091402e88a510c222841458ec512521f1a032c04b002201241b8802d07ae0194036854e80a7012c024805300da00b4008837107ae153c032406d80920172033ceb50031014e02580110092014c032c05d1141014e024804b0702014c06d824501c200b402e88a510c2220c1458eab052a081c28e82a305820c1a02ec3d10289014e0258381048a10f4008804900a644bc452826d10c1014e89788a0809701ec0168041003e013c09a80ed04750126016803b1d2201ec020801f0846))) (q (q (ReplayFast.packedGroup 6 0xe0435c875508020fac8378626800b001c3aa870908aa00040c8801901f603dc1339085079e0c743048415005a07440f580e30db20172000d18f000e115403c80ff0dce1b7c3aa800107da091400d80050702029c606401b800e088400d401f800e01b40db82eb1a2500562048be2800b001c01b80150009006e03580fa802b036c03d401380ca1d0c37680fe8013004457189870012012a005c991039a003a003c059231e0034576800700262b8400580150dce1d54371824518a6006c2fe8d69160e411c2af801e80170d94005401ba31e01640068007048a1114576801b002e263c1358049015600fc4fe811f0081005602c918f001a004c5708f77216a2c1c2c7898e8027003402c918f00362bb40298012800f01648c7800d15da006c0038ae109ee004e132804d160e263c374873f002a0192003c037000e00348c7805900b6042c570806b15da006c00b817f0262004a003d18f00b200340358aed0036005c003800517c603ac723400780b2463c0068aed0036001c0028b0901b603b45448b6d0f8e1b7c035817f01e900368c780590042008c0358029001a00e40bf825f081100e602780388053009456d810b08ae01cc577400d8046016412281fd001a2bc41f68f0b00862a045778eeb0079008e02c8029048a008c006806115e22bbc785900d150200f61128a408047016401180248053009401b802395b6115c0218aee8043463c0148021006e008a01cc25f1c4600e40658df907e6053a01cc14d1b5e02fa010c023007201cc03a804f00b234048168021181233342aa81988043032c010403980fa00e411281a5009e01648168e230f861de401e80b9031a24bc04b891908ae248a01ec04f065219dc21b810700a900e6118807c805300e402c82450926463c02b80290d06014c8068f77147e1b8c6a3875b044a00f40e380e11f4d00a6021802915c5015e02c918f00ae0914005800d00c22c2c78580851515015e7bb86ed0f7e3d442af86e70eaa1b8c02c824500160d9400fc01f074900e602c8245001600a40378010803f0d3c00f80388053013423686e2801701dc005400786360d94003401f85820f9a005c01f048a3a4c01482d10015001e0388006800701a400140018002015a03dc0f9000500f601e800280f3000421c800280ef00041144075800204e2039c371022101c600080c080df0dc40b7406d8426000a035c06b0005019609d800280c70324001406186e20f6a02fc00102cd0176102800280b7205400140559836000a029c3a7000501466598002809b1e6c001404b9e86000a024c76d0005011e000877e808b024c001403f815a000a01dc095000500d60008b04806700042ca402d80c6000a015c001150d007600089fa80370004580401980020eda00bc3c1000500460008188801f00045814007800e003a001c001231e016400d88a100321a64001808b002e11542a78011003a09141c0889b0b3a099403e8d1b109204dc0f988190b81007602c918f0032006c450854f079e21c409b85fd009500468c78059003622842a780030021006e0008003011601648c7801708ae010c4514011824a004200cc059231e229400080030116463c00c88a308ae005a00cd18f013a2124000918f0006022c00b8265113500460008003011603bc01f817f002100562af8090802700fc008c3d51999001e2568006801f01441a3400b805207f4678400786e201c2001d18f00b2226c0008059000e2294001800b001e228431680171ae61f14372854f216a0ef2007c371000605bc027800b00b2226c01481fd003e3a4c6784003806e000c076801e800f000c329800b000601647d088a10132030c451400380b2000c4528007114200361e58022800f198c00188a5053a001c45181a9046d001e003800b110618c40708034800f000c452911f1142001c1b28381077e153a003c003114a000488f88a1002e06dc04c82571145000e0008003002e016444d859d092e220c011837105120f6c4518da70d3d000e000801700b2226c2ce849711060a2434f87c70d72000c01b8f0b0015000e45082210005001601b801e800700044418017114206dc0ea400180020184008802d00060014051809b016e00340b18299020e02cc0038381006e07740738045014e11e48d0801a801b01640468237000a0004030809b000600440168149020e03b40728e9500b6062c510801b017a0b8a002c005000f000c008802b05090016016800103ba0e04030803b0146004c17280d480070dc40008061000a005404f800306b2001c1ae80cd090100161b8800f001a000c00080610136001c1ae80050076014c403805f0901003e00680010146157c002803b011a003c1d080c700b206bc08a8005018e000401d808d0006028c2af8c4101c2029400e801913d611d4544401d800200ec0d788931fee2a2a00cc005018e000c000803b18820384051855f014a00648ce811a8033001c21e8486801f003400180010146018404d803b0aa20234007824d07c601648ca400f8546000c00080610136003404f800706ba00140468fb5100e007412c827904ea08da006c371000600040518061013e026c003835d0076023405b800d0382243c8ad800f02c615f471580651abe09d40a3400f80020014003835d0146000c006890f003a00ec030809b013e456c0e0808d0022) (ReplayFast.packedGroup 3 0x343a004ce45002900168c78001001e001401980a7008a05f40058008800b003c0228004801f001c8c78ee113210016006918f20fa0004002806d002e00dc017817d15dd001683e806300d60d940188c088003463c00380011dc2003a000c0070002463c04e8035000a1b74372804d1f0e004400c8d690bfa184c01381090042025a002c007231e000404e803508aa014404b80050f8e1b9c07f8f87011e006409580251d6a0072002c007231e115402880970002027401a875d000a008c122801b01ee036c0094023831e0086111802a8027001c000918f08aa09ec01085fd0d2235a42af80110076004c0124021800e)) (q (ReplayFast.packedGroup 2 0x1c0068b0b048a18b457780170b3a002a001c00f00222c2c002800103322b8c07f80030dc6248c6a38aef01d205845b68a8a8023001c22a800900220e046534011800e0914007829d000a02a4748851100be00441e78a46802300340d54009800e0004110806b00da002400f400f9dc2001a005cd0b008e) (ReplayFast.packedGroup 0 0xb20004033807c8003463c0088009001e0004001803706ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23469 : (runProg 6 (evenMask 217) (s23469,get4 s23469 0) p23469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u74 := (R (R (R (R (R Z7237 u10 10) u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s23469 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4539,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1374,Z5541,Z1374,Z1374⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R Z6974 u24 24) u88 88),(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,(R u42 Z2949 42)⟩,⟨⟨(R Z218 u13 13),(R Z4837 u72 72),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1554 29),(R Z5655 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7622 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),Z5334,(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1825,Z5747,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3531⟩,⟨⟨(R u29 Z1056 29),Z5451,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1965,Z6726,Z1965,Z1965⟩,Z2773,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4643 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1440 92),Z5577,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2224,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2224,Z2224⟩,(R Z2995 u106 106)⟩,⟨⟨Z292,(R Z4856 u72 72),Z292,Z292⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5674,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7667 u24 24) u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3237 u61 61)⟩,⟨⟨Z883,Z5370,Z883,Z883⟩,⟨Z1846,(R Z5790 u103 103),Z1846,Z1846⟩,⟨Z2646,Z7834,Z2646,Z2646⟩,Z3614⟩,⟨⟨Z1140,Z5477,Z1140,Z1140⟩,⟨Z1990,Z6810,Z1990,Z1990⟩,Z2797,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4798 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1469 29),(R Z5600 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u42 Z2244 42),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3032⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4875 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z7741,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3341⟩,⟨⟨Z954,Z5406,Z954,Z954⟩,⟨Z1864,Z5816,Z1864,Z1864⟩,Z2673,Z3677⟩,⟨⟨Z1194,Z5502,Z1194,Z1194⟩,⟨Z2040,Z6843,Z2040,Z2040⟩,(R Z2837 u103 103),Z3880⟩⟩,⟨⟨⟨Z141,(R Z4815 u72 72),Z141,Z141⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5630 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2276,Z7552,Z2276,Z2276⟩,Z3051⟩,⟨⟨(R u12 Z522 12),(R Z4898 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1789,Z5722,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z7771,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3439⟩,⟨⟨Z993,Z5428,Z993,Z993⟩,⟨Z1931,Z5856,Z1931,Z1931⟩,Z2743,Z3722⟩,⟨⟨(R u93 Z1299 93),Z5521,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2073,Z6861,Z2073,Z2073⟩,(R (R Z2888 u88 88) u128 128),(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4555,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1384 u28 28),Z5553,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2198,(R (R Z7015 u64 64) u128 128),Z2198,Z2198⟩,(R u42 Z2962 42)⟩,⟨⟨(R u65 Z233 65),(R (R Z4841 u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1566 29),Z5660,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z5346,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1829,Z5751,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3566⟩,⟨⟨(R u93 Z1077 93),(R Z5456 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1970,Z6739,Z1970,Z1970⟩,Z2777,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4689,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1446 92),Z5582,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2231,Z7138,Z2231,Z2231⟩,Z2999⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4860 u72 72) u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5679,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z907,Z5377,Z907,Z907⟩,⟨Z1850,(R Z5795 u103 103),Z1850,Z1850⟩,⟨Z2654,(R (R Z7852 u64 64) u128 128),Z2654,Z2654⟩,Z3618⟩,⟨⟨(R Z1145 u88 88),(R Z5482 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,(R (R Z6820 u24 24) u88 88),Z2001,Z2001⟩,Z2804,Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4802 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1477 29),Z5612,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2249 12),(R (R Z7376 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3037⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4880 u72 72) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1735,Z5707,Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z7745,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨Z967,Z5410,Z967,Z967⟩,⟨Z1868,(R Z5826 u103 103),Z1868,Z1868⟩,Z2678,Z3684⟩,⟨⟨(R Z1198 u88 88),Z5506,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2044,Z6848,Z2044,Z2044⟩,Z2841,Z3884⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4822 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u29 Z1507 29),Z5641,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2293 u76 76),(R (R Z7570 u24 24) u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3060⟩,⟨⟨(R u79 Z555 79),(R Z4902 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1812 u103 103),(R Z5727 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3455⟩,⟨⟨(R u92 Z1017 92),(R Z5435 u103 103),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1943,Z5861,Z1943,Z1943⟩,Z2752,Z3739⟩,⟨⟨(R (R Z1330 u10 10) u28 28),Z5527,(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6868 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u49 Z2895 49),Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1391 92),(R Z5563 u103 103),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2211,(R (R Z7026 u64 64) u128 128),Z2211,Z2211⟩,Z2976⟩,⟨⟨(R u14 Z255 14),(R Z4846 u72 72),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1583 93),(R Z5664 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),(R (R Z7658 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5358,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z5765 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7818,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨Z1095,Z5462,Z1095,Z1095⟩,⟨Z1974,(R (R Z6767 u24 24) u88 88),Z1974,Z1974⟩,Z2781,Z3826⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4723,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u92 Z1454 92),Z5586,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨Z2236,Z7154,Z2236,Z2236⟩,Z3009⟩,⟨⟨Z323,(R Z4865 u72 72),Z323,Z323⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5684 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2468 80),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3320⟩,⟨⟨Z926,Z5387,Z926,Z926⟩,⟨Z1854,Z5806,Z1854,Z1854⟩,Z2662,Z3633⟩,⟨⟨Z1167,(R Z5487 u103 103),Z1167,Z1167⟩,⟨Z2032,(R (R Z6824 u24 24) u88 88),Z2032,Z2032⟩,Z2817,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4807 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1486 93),Z5619,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R (R Z7489 u24 24) u88 88),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z3043⟩,⟨⟨(R u65 Z447 65),(R Z4890 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1760 u106 106),Z5712,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),Z7749,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨Z980,Z5417,Z980,Z980⟩,⟨(R u45 Z1873 45),(R Z5832 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2708 113),Z3707⟩,⟨⟨(R u29 Z1260 29),Z5510,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2048,Z6853,Z2048,Z2048⟩,(R (R Z2864 u24 24) u64 64),(R Z4007 u72 72)⟩⟩,⟨⟨⟨Z177,(R Z4827 u72 72),Z177,Z177⟩,⟨(R u93 Z1527 93),Z5645,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),(R (R Z7575 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u12 Z574 12),Z5316,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1817 u103 103),(R Z5731 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩,⟨⟨(R u92 Z1029 92),Z5441,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1949 u46 46),Z5866,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2762,Z3759⟩,⟨⟨(R u92 Z1337 92),Z5532,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2121 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2927 113),Z4475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1396 92),Z5573,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2219,(R (R Z7095 u24 24) u88 88),Z2219,Z2219⟩,Z2987⟩,⟨⟨(R u14 Z264 14),(R Z4850 u72 72),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5669,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2409 109),(R (R Z7662 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5364,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5783,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3593⟩,⟨⟨Z1127,Z5470,Z1127,Z1127⟩,⟨Z1983,Z6774,Z1983,Z1983⟩,Z2786,Z3831⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4791 u72 72) u103 103),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5592,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨Z2240,(R (R Z7335 u24 24) u88 88),Z2240,Z2240⟩,Z3026⟩,⟨⟨Z354,(R Z4871 u72 72),Z354,Z354⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5695,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2479 80),Z7735,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3333⟩,⟨⟨Z934,(R Z5394 u103 103),Z934,Z934⟩,⟨Z1860,Z5812,Z1860,Z1860⟩,Z2668,Z3652⟩,⟨⟨(R Z1173 u24 24),Z5498,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2036,Z6839,Z2036,Z2036⟩,Z2828,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4811 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5624,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u12 Z2261 12),(R (R Z7506 u24 24) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3047⟩,⟨⟨(R (R (R (R u74 Z511 74) u76 76) u78 78) u106 106),(R Z4894 u72 72),(R (R (R (R u74 Z511 74) u76 76) u78 78) u106 106),(R (R (R (R u74 Z511 74) u76 76) u78 78) u106 106)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3422⟩,⟨⟨Z986,Z5422,Z986,Z986⟩,⟨(R Z1920 u103 103),(R Z5836 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2720 113),Z3715⟩,⟨⟨(R u93 Z1286 93),Z5517,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2054,Z6857,Z2054,Z2054⟩,Z2869,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4833 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1533 93),Z5651,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u92 Z3088 92)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5324,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨Z2575,(R (R Z7790 u64 64) u128 128),Z2575,Z2575⟩,Z3501⟩,⟨⟨(R Z1038 u88 88),Z5445,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1957,Z5871,Z1957,Z1957⟩,Z2769,Z3763⟩,⟨⟨(R u92 Z1346 92),Z5537,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u42 Z2138 42),(R (R Z6882 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u113 Z2939 113),Z4515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1380,Z5545,Z1380,Z1380⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R Z6975 u24 24) u88 88),(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,Z2953⟩,⟨⟨(R u65 Z221 65),(R Z4838 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1555 29),Z5657,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R (R Z7644 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3158⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5335,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1826,Z5748,Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z7803,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3536⟩,⟨⟨(R u29 Z1057 29),Z5452,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1967,Z6729,Z1967,Z1967⟩,Z2774,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4647 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1441 92),Z5578,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2225,Z7128,Z2225,Z2225⟩,(R Z2996 u106 106)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4857 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5676,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7668 u24 24) u88 88),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z894,Z5371,Z894,Z894⟩,⟨Z1847,(R Z5792 u103 103),Z1847,Z1847⟩,⟨Z2650,(R (R Z7841 u64 64) u128 128),Z2650,Z2650⟩,Z3615⟩,⟨⟨(R Z1142 u88 88),Z5478,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,Z6813,Z1996,Z1996⟩,Z2801,Z3857⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4799 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1470 29),Z5602,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u42 Z2245 42),Z7354,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3033⟩,⟨⟨(R Z375 u16 16),(R (R Z4877 u72 72) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u42 Z1723 42),Z5700,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2507 113),Z7742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩,⟨⟨Z959,Z5407,Z959,Z959⟩,⟨Z1865,(R Z5823 u103 103),Z1865,Z1865⟩,Z2675,Z3679⟩,⟨⟨(R Z1195 u88 88),Z5503,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2041,Z6845,Z2041,Z2041⟩,(R Z2838 u103 103),Z3881⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4817 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1504 29),(R Z5631 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2285,(R (R Z7556 u64 64) u128 128),Z2285,Z2285⟩,Z3052⟩,⟨⟨(R Z538 u15 15),(R Z4899 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1791,Z5723,Z1791,Z1791⟩,⟨(R u113 Z2549 113),Z7772,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩,⟨⟨Z999,Z5429,Z999,Z999⟩,⟨Z1936,Z5858,Z1936,Z1936⟩,Z2748,Z3733⟩,⟨⟨Z1304,Z5522,Z1304,Z1304⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6862 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R Z2890 u88 88) u128 128),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4559 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1385 u28 28),Z5554,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2199,Z7017,Z2199,Z2199⟩,Z2964⟩,⟨⟨(R u65 Z239 65),(R Z4843 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1568 29),Z5661,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R (R Z7652 u24 24) u88 88),Z2382,Z2382⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5350,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1830,Z5752,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3570⟩,⟨⟨(R u93 Z1082 93),Z5458,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,Z6740,Z1971,Z1971⟩,Z2778,Z3811⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4704,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u92 Z1448 92),Z5583,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2232,Z7143,Z2232,Z2232⟩,Z3003⟩,⟨⟨Z300,(R Z4862 u72 72),Z300,Z300⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5681 u103 103),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,(R Z3263 u125 125)⟩,⟨⟨Z920,(R Z5382 u103 103),Z920,Z920⟩,⟨Z1851,Z5802,Z1851,Z1851⟩,Z2659,Z3619⟩,⟨⟨Z1146,(R Z5484 u103 103),Z1146,Z1146⟩,⟨Z2002,(R (R Z6821 u24 24) u88 88),Z2002,Z2002⟩,Z2805,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4803 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5614,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u12 Z2251 12),Z7378,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3038⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4881 u72 72) u103 103),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1750,Z5708,Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z7746,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3384⟩,⟨⟨Z968,Z5411,Z968,Z968⟩,⟨Z1869,(R Z5827 u103 103),Z1869,Z1869⟩,Z2679,Z3688⟩,⟨⟨(R Z1199 u88 88),Z5507,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2045,Z6849,Z2045,Z2045⟩,Z2843,Z3885⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4823 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5642,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7572 u24 24) u88 88),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3066⟩,⟨⟨(R u79 Z556 79),(R Z4903 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1813 u103 103),(R Z5728 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z7776,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3456⟩,⟨⟨Z1019,Z5437,Z1019,Z1019⟩,⟨(R Z1945 u46 46),Z5862,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2754,Z3741⟩,⟨⟨(R (R Z1333 u10 10) u28 28),Z5529,(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨Z2083,Z6869,Z2083,Z2083⟩,(R u49 Z2907 49),Z4333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4583,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1393 92),(R Z5564 u103 103),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2212,(R (R Z7030 u64 64) u128 128),Z2212,Z2212⟩,Z2979⟩,⟨⟨(R u14 Z261 14),(R Z4847 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1590 93),Z5666,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5361,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨Z1114,Z5463,Z1114,Z1114⟩,⟨Z1975,Z6769,Z1975,Z1975⟩,Z2782,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4727,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1457 92),Z5588,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨Z2237,(R (R Z7157 u64 64) u128 128),Z2237,Z2237⟩,Z3011⟩,⟨⟨(R u79 Z340 79),(R Z4867 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2470 80),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3325⟩,⟨⟨Z927,Z5389,Z927,Z927⟩,⟨Z1857,Z5807,Z1857,Z1857⟩,Z2665,Z3642⟩,⟨⟨(R Z1169 u24 24),Z5495,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2033,(R (R Z6825 u24 24) u88 88),Z2033,Z2033⟩,Z2818,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4808 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1489 93),Z5621,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z7496,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,Z3044⟩,⟨⟨(R (R (R (R u74 Z507 74) u76 76) u78 78) u106 106),(R Z4891 u72 72),(R (R (R (R u74 Z507 74) u76 76) u78 78) u106 106),(R (R (R (R u74 Z507 74) u76 76) u78 78) u106 106)⟩,⟨Z1761,Z5713,Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z983,Z5418,Z983,Z983⟩,⟨(R u45 Z1885 45),(R Z5833 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u113 Z2713 113),Z3708⟩,⟨⟨(R u29 Z1266 29),Z5512,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2049,Z6854,Z2049,Z2049⟩,(R (R Z2865 u24 24) u64 64),(R Z4011 u72 72)⟩⟩,⟨⟨⟨Z183,(R Z4829 u72 72),Z183,Z183⟩,⟨(R u93 Z1528 93),Z5648,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3081⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z5318,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z7782,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩,⟨⟨(R u92 Z1030 92),Z5442,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1951,Z5867,Z1951,Z1951⟩,Z2763,Z3760⟩,⟨⟨(R u74 Z1343 74),Z5533,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2122 109),Z6875,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2928 113),(R Z4483 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4625 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1402,Z5574,Z1402,Z1402⟩,⟨Z2220,(R (R Z7110 u24 24) u88 88),Z2220,Z2220⟩,Z2990⟩,⟨⟨(R u14 Z267 14),(R (R Z4851 u72 72) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1594 93),Z5670,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R (R Z7663 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5367,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z5784,Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩,⟨⟨Z1128,(R Z5473 u103 103),Z1128,Z1128⟩,⟨Z1984,(R (R Z6794 u24 24) u88 88),Z1984,Z1984⟩,Z2787,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4794 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5596,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨Z2241,(R (R Z7336 u24 24) u88 88),Z2241,Z2241⟩,Z3028⟩,⟨⟨Z357,(R Z4872 u72 72),Z357,Z357⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5696,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u128 128),Z7738,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3335⟩,⟨⟨Z936,(R Z5396 u103 103),Z936,Z936⟩,⟨Z1861,Z5813,Z1861,Z1861⟩,Z2670,Z3656⟩,⟨⟨Z1187,Z5499,Z1187,Z1187⟩,⟨Z2037,Z6840,Z2037,Z2037⟩,Z2831,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4812 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1500,(R Z5626 u103 103),Z1500,Z1500⟩,⟨(R u12 Z2262 12),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3048⟩,⟨⟨Z512,(R Z4895 u72 72),Z512,Z512⟩,⟨Z1770,(R Z5717 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩,⟨⟨Z988,(R Z5423 u103 103),Z988,Z988⟩,⟨Z1924,(R Z5837 u103 103),Z1924,Z1924⟩,(R u113 Z2726 113),Z3716⟩,⟨⟨(R u93 Z1287 93),Z5518,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6858,Z2067,Z2067⟩,Z2872,(R Z4029 u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4834 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1535 93),Z5652,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),Z7613,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u92 Z3093 92)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z5325,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨Z1822,Z5744,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3503⟩,⟨⟨Z1042,(R Z5446 u103 103),Z1042,Z1042⟩,⟨Z1960,Z5872,Z1960,Z1960⟩,Z2770,Z3764⟩,⟨⟨(R u92 (R u74 Z1347 74) 92),Z5538,(R u92 (R u74 Z1347 74) 92),(R u92 (R u74 Z1347 74) 92)⟩,⟨(R u42 Z2144 42),(R (R Z6883 u64 64) u128 128),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R Z2942 u125 125),Z4519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1382 u28 28),Z5548,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2189,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2189,Z2189⟩,(R u42 Z2958 42)⟩,⟨⟨(R u65 Z227 65),(R Z4839 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1557 29),Z5658,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),(R (R Z7645 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z5337,(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨Z1827,Z5749,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z7806,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3540⟩,⟨⟨(R u93 Z1070 93),Z5454,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R (R Z6736 u24 24) u88 88),Z1968,Z1968⟩,Z2775,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1443 92),Z5579,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2229,Z7129,Z2229,Z2229⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4858 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5677,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2435,(R (R Z7671 u24 24) u88 88),Z2435,Z2435⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z897,Z5372,Z897,Z897⟩,⟨Z1848,(R Z5793 u103 103),Z1848,Z1848⟩,⟨Z2652,(R (R Z7842 u64 64) u128 128),Z2652,Z2652⟩,Z3616⟩,⟨⟨(R Z1143 u88 88),Z5479,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1998,(R (R Z6817 u64 64) u128 128),Z1998,Z1998⟩,Z2802,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4800 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1473 29),Z5604,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z7356,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3034⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4878 u72 72) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u42 Z1729 42),Z5701,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2508 113),Z7743,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3361⟩,⟨⟨Z960,Z5408,Z960,Z960⟩,⟨Z1866,(R Z5824 u103 103),Z1866,Z1866⟩,Z2676,Z3680⟩,⟨⟨(R Z1196 u88 88),Z5504,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2042,Z6846,Z2042,Z2042⟩,(R Z2839 u103 103),Z3882⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4818 u72 72) u103 103),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1505 29),Z5639,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7568 u24 24) u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3054⟩,⟨⟨(R u79 Z550 79),(R Z4900 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1799,Z5724,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z7773,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩,⟨⟨Z1005,Z5430,Z1005,Z1005⟩,⟨Z1937,Z5859,Z1937,Z1937⟩,Z2749,Z3735⟩,⟨⟨Z1307,(R Z5524 u103 103),Z1307,Z1307⟩,⟨(R (R Z2079 u72 72) u103 103),Z6863,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R (R Z2891 u88 88) u128 128),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4567,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1388 92),(R Z5560 u103 103),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2209,(R (R Z7021 u64 64) u128 128),Z2209,Z2209⟩,(R u42 Z2965 42)⟩,⟨⟨(R Z244 u77 77),(R Z4844 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1581 93),Z5662,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z7653 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3202⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5354,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1831,(R Z5753 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩,⟨⟨(R u93 Z1083 93),Z5460,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,Z6744,Z1972,Z1972⟩,Z2779,Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1450 92),Z5584,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2233,Z7150,Z2233,Z2233⟩,Z3005⟩,⟨⟨Z310,(R Z4863 u72 72),Z310,Z310⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5682 u103 103),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7683 u24 24) u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3318⟩,⟨⟨Z921,Z5384,Z921,Z921⟩,⟨Z1852,Z5803,Z1852,Z1852⟩,Z2660,Z3620⟩,⟨⟨(R Z1147 u88 88),(R Z5485 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,(R (R Z6822 u24 24) u88 88),Z2030,Z2030⟩,Z2807,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4804 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1484 93),Z5615,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2252 12),Z7383,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3041⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4882 u72 72) u103 103),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1751,(R Z5709 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2521 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3385⟩,⟨⟨Z969,Z5415,Z969,Z969⟩,⟨Z1870,(R Z5829 u103 103),Z1870,Z1870⟩,Z2680,Z3689⟩,⟨⟨Z1254,Z5508,Z1254,Z1254⟩,⟨Z2046,Z6850,Z2046,Z2046⟩,Z2846,Z3886⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4824 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1509 29),Z5643,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2302 45),(R (R Z7573 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u79 Z557 79),Z5314,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1814 u103 103),(R Z5729 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z7778,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3458⟩,⟨⟨(R u92 Z1023 92),Z5439,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1946 u46 46),Z5863,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2757,Z3756⟩,⟨⟨(R u92 Z1335 92),Z5530,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6871,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R Z2916 u61 61),Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4587,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1394 92),(R Z5565 u103 103),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2215,(R (R Z7035 u64 64) u128 128),Z2215,Z2215⟩,Z2983⟩,⟨⟨(R u14 Z262 14),(R Z4848 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5667,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2394 45),(R (R Z7660 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5362,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1835,Z5778,Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z7823,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩,⟨⟨(R Z1116 u24 24),Z5464,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,Z6771,Z1976,Z1976⟩,Z2784,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4731,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5589,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨Z2238,(R (R Z7172 u64 64) u128 128),Z2238,Z2238⟩,Z3018⟩,⟨⟨(R u79 Z343 79),(R (R Z4868 u72 72) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),Z7733,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3327⟩,⟨⟨Z932,(R Z5391 u103 103),Z932,Z932⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,Z2666,Z3644⟩,⟨⟨(R Z1170 u24 24),Z5496,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2034,(R (R Z6827 u24 24) u88 88),Z2034,Z2034⟩,Z2820,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4809 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1490 93),Z5622,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R (R Z7503 u24 24) u88 88),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3045⟩,⟨⟨(R (R (R (R u74 Z508 74) u76 76) u78 78) u106 106),(R Z4892 u72 72),(R (R (R (R u74 Z508 74) u76 76) u78 78) u106 106),(R (R (R (R u74 Z508 74) u76 76) u78 78) u106 106)⟩,⟨(R Z1762 u106 106),Z5714,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),Z7754,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3397⟩,⟨⟨Z984,Z5419,Z984,Z984⟩,⟨(R u109 Z1905 109),(R Z5834 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2714 113),Z3710⟩,⟨⟨(R u29 Z1267 29),(R Z5513 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2050,(R (R Z6855 u64 64) u128 128),Z2050,Z2050⟩,(R (R Z2866 u24 24) u64 64),(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4830 u72 72) u103 103),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1530 93),Z5649,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2313 109),Z7589,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u92 Z3082 92)⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z5321,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨Z1819,Z5740,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z7785,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩,⟨⟨Z1031,Z5443,Z1031,Z1031⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,Z2764,Z3761⟩,⟨⟨(R u92 Z1344 92),(R Z5534 u103 103),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2128 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2933 113),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4627 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1406,Z5575,Z1406,Z1406⟩,⟨Z2222,(R (R Z7111 u24 24) u88 88),Z2222,Z2222⟩,(R Z2993 u106 106)⟩,⟨⟨Z270,(R Z4853 u72 72),Z270,Z270⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5671,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z7665 u24 24) u88 88),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1840,Z5786,Z1840,Z1840⟩,⟨Z2628,(R (R Z7831 u64 64) u128 128),Z2628,Z2628⟩,Z3595⟩,⟨⟨Z1131,Z5475,Z1131,Z1131⟩,⟨Z1987,Z6801,Z1987,Z1987⟩,Z2795,Z3840⟩⟩,⟨⟨⟨Z88,(R Z4796 u72 72),Z88,Z88⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5598,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨Z2242,(R (R Z7340 u24 24) u88 88),Z2242,Z2242⟩,Z3030⟩,⟨⟨Z360,(R Z4873 u72 72),Z360,Z360⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5697,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z7739,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3337⟩,⟨⟨Z941,Z5403,Z941,Z941⟩,⟨Z1862,Z5814,Z1862,Z1862⟩,Z2671,Z3672⟩,⟨⟨Z1190,Z5500,Z1190,Z1190⟩,⟨Z2038,Z6841,Z2038,Z2038⟩,(R Z2834 u103 103),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4813 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1501 29),(R Z5628 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,(R (R Z7545 u64 64) u128 128),Z2273,Z2273⟩,Z3049⟩,⟨⟨(R u12 Z515 12),(R Z4896 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1774,Z5719,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7769,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩,⟨⟨Z989,Z5425,Z989,Z989⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,(R Z2731 u125 125),Z3719⟩,⟨⟨(R u93 Z1292 93),Z5519,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z6859,Z2068,Z2068⟩,Z2878,(R Z4031 u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4835 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1552 u78 78),Z5653,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2319 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u92 Z3094 92)⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),Z5326,(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z7797,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩,⟨⟨(R u29 Z1044 29),Z5448,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R (R Z6719 u24 24) u88 88),Z1962,Z1962⟩,Z2771,Z3765⟩,⟨⟨(R u92 Z1348 92),Z5539,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u42 Z2150 42),(R (R Z6889 u24 24) u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z2946,(R Z4523 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1383 u28 28),(R Z5551 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,(R (R Z7000 u64 64) u128 128),Z2197,Z2197⟩,Z2959⟩,⟨⟨(R u65 Z232 65),(R Z4840 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1564 29),Z5659,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),(R (R Z7646 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5338,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1828,Z5750,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3543⟩,⟨⟨(R u93 Z1076 93),Z5455,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6738,Z1969,Z1969⟩,Z2776,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4687,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1444 92),Z5580,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2230,Z7137,Z2230,Z2230⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4859 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5678,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z906,Z5376,Z906,Z906⟩,⟨Z1849,(R Z5794 u103 103),Z1849,Z1849⟩,⟨Z2653,(R (R Z7848 u64 64) u128 128),Z2653,Z2653⟩,Z3617⟩,⟨⟨(R Z1144 u88 88),Z5480,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1999,(R (R Z6819 u24 24) u88 88),Z1999,Z1999⟩,Z2803,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4801 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1474 29),Z5606,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2248,Z7371,Z2248,Z2248⟩,Z3035⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4879 u72 72) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u42 Z1730 42),Z5705,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2511 113),Z7744,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3366⟩,⟨⟨Z962,Z5409,Z962,Z962⟩,⟨Z1867,(R Z5825 u103 103),Z1867,Z1867⟩,Z2677,Z3682⟩,⟨⟨(R Z1197 u88 88),Z5505,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2043,(R (R Z6847 u64 64) u128 128),Z2043,Z2043⟩,Z2840,Z3883⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4820 u72 72),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5640,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7569 u24 24) u88 88),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3055⟩,⟨⟨(R u79 Z551 79),(R Z4901 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1800,(R Z5726 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z7774,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5434,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1940,Z5860,Z1940,Z1940⟩,Z2750,Z3738⟩,⟨⟨(R (R Z1328 u10 10) u28 28),Z5526,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6864,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R (R Z2892 u88 88) u128 128),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1390 92),(R Z5562 u103 103),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2210,Z7022,Z2210,Z2210⟩,Z2973⟩,⟨⟨Z247,(R Z4845 u72 72),Z247,Z247⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5663,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2384 45),(R (R Z7655 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5355 u103 103),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1832,Z5758,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3574⟩,⟨⟨Z1091,Z5461,Z1091,Z1091⟩,⟨Z1973,Z6746,Z1973,Z1973⟩,Z2780,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1452 92),Z5585,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨Z2235,Z7153,Z2235,Z2235⟩,Z3006⟩,⟨⟨(R Z321 u15 15),(R Z4864 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5683 u103 103),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3319⟩,⟨⟨Z922,Z5385,Z922,Z922⟩,⟨Z1853,Z5804,Z1853,Z1853⟩,Z2661,Z3632⟩,⟨⟨Z1148,(R Z5486 u103 103),Z1148,Z1148⟩,⟨Z2031,(R (R Z6823 u24 24) u88 88),Z2031,Z2031⟩,Z2815,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4805 u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1485 93),(R Z5617 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2254 42),(R (R Z7397 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3042⟩,⟨⟨(R u65 Z446 65),(R Z4889 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1759 u106 106),Z5711,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,Z7748,Z2522,Z2522⟩,Z3390⟩,⟨⟨Z979,Z5416,Z979,Z979⟩,⟨Z1871,(R Z5830 u103 103),Z1871,Z1871⟩,(R u49 Z2682 49),Z3696⟩,⟨⟨(R u29 Z1255 29),Z5509,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6851,Z2047,Z2047⟩,Z2852,(R Z4003 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z4825 u72 72),Z164,Z164⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5644,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2303 45),(R (R Z7574 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z562 u76 76),Z5315,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1815,(R Z5730 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z7780,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩,⟨⟨(R u92 Z1024 92),Z5440,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1948 u46 46),Z5864,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2759,Z3758⟩,⟨⟨(R u92 (R u74 Z1336 74) 92),Z5531,(R u92 (R u74 Z1336 74) 92),(R u92 (R u74 Z1336 74) 92)⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6872,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,(R u113 Z2921 113),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4591 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1395 92),Z5572,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2217,(R (R Z7036 u64 64) u128 128),Z2217,Z2217⟩,Z2985⟩,⟨⟨Z263,(R Z4849 u72 72),Z263,Z263⟩,⟨(R u93 Z1592 93),Z5668,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2396 45),(R (R Z7661 u24 24) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5363,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1836,Z5780,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z7824,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩,⟨⟨(R Z1119 u24 24),Z5467,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1980,Z6773,Z1980,Z1980⟩,Z2785,Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4788 u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R Z5590 u103 103),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨Z2239,(R (R Z7334 u24 24) u88 88),Z2239,Z2239⟩,Z3023⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4870 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2476 80),Z7734,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3331⟩,⟨⟨Z933,(R Z5392 u103 103),Z933,Z933⟩,⟨Z1859,Z5811,Z1859,Z1859⟩,Z2667,Z3647⟩,⟨⟨(R Z1172 u24 24),Z5497,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2035,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2035,Z2035⟩,Z2822,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4810 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1493 93),Z5623,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2260 12),(R (R Z7505 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3046⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u106 106),(R Z4893 u72 72),(R (R (R u74 Z509 74) u76 76) u106 106),(R (R (R u74 Z509 74) u76 76) u106 106)⟩,⟨(R Z1763 u106 106),Z5715,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),Z7757,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩,⟨⟨Z985,Z5420,Z985,Z985⟩,⟨(R u109 Z1906 109),(R Z5835 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2719 113),Z3712⟩,⟨⟨(R u93 Z1281 93),Z5515,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2052,Z6856,Z2052,Z2052⟩,Z2867,(R (R Z4019 u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4832 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1531 93),Z5650,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z7603,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u92 Z3087 92)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z5322,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨Z2574,(R (R Z7786 u64 64) u128 128),Z2574,Z2574⟩,Z3500⟩,⟨⟨(R u92 Z1035 92),Z5444,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1956,Z5870,Z1956,Z1956⟩,Z2768,Z3762⟩,⟨⟨(R u92 (R u74 Z1345 74) 92),Z5536,(R u92 (R u74 Z1345 74) 92),(R u92 (R u74 Z1345 74) 92)⟩,⟨(R Z2133 u106 106),(R (R Z6880 u64 64) u128 128),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u113 Z2934 113),Z4503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4639 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1412,Z5576,Z1412,Z1412⟩,⟨Z2223,(R (R Z7112 u24 24) u88 88),Z2223,Z2223⟩,Z2994⟩,⟨⟨Z283,(R Z4855 u72 72),Z283,Z283⟩,⟨Z1606,(R Z5672 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2420 109),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5369,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1845,Z5787,Z1845,Z1845⟩,⟨Z2645,(R (R Z7832 u64 64) u128 128),Z2645,Z2645⟩,Z3613⟩,⟨⟨Z1138,Z5476,Z1138,Z1138⟩,⟨Z1989,(R (R Z6806 u24 24) u88 88),Z1989,Z1989⟩,Z2796,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4797 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1468 29),Z5599,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u42 Z2243 42),(R (R Z7341 u24 24) u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3031⟩,⟨⟨Z366,(R Z4874 u72 72),Z366,Z366⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5698,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3339⟩,⟨⟨Z953,Z5404,Z953,Z953⟩,⟨Z1863,Z5815,Z1863,Z1863⟩,Z2672,Z3675⟩,⟨⟨Z1193,Z5501,Z1193,Z1193⟩,⟨Z2039,Z6842,Z2039,Z2039⟩,(R Z2836 u103 103),Z3879⟩⟩,⟨⟨⟨Z139,(R Z4814 u72 72),Z139,Z139⟩,⟨(R u29 Z1502 29),(R Z5629 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2274,(R (R Z7551 u64 64) u128 128),Z2274,Z2274⟩,Z3050⟩,⟨⟨(R u12 Z520 12),(R Z4897 u72 72),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1788,Z5721,Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z7770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩,⟨⟨Z992,Z5426,Z992,Z992⟩,⟨Z1930,Z5854,Z1930,Z1930⟩,Z2734,Z3721⟩,⟨⟨(R u93 Z1293 93),Z5520,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z6860,Z2070,Z2070⟩,(R Z2887 u128 128),(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4836 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z7618,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u92 Z3098 92)⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),Z5329,(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1824,Z5746,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z7798,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3512⟩,⟨⟨(R u29 Z1050 29),Z5449,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,Z6723,Z1963,Z1963⟩,Z2772,Z3769⟩,⟨⟨(R u92 (R u74 Z1349 74) 92),Z5540,(R u92 (R u74 Z1349 74) 92),(R u92 (R u74 Z1349 74) 92)⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R Z6973 u24 24) u88 88),(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,Z2947,Z4531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23469 ok23469)
