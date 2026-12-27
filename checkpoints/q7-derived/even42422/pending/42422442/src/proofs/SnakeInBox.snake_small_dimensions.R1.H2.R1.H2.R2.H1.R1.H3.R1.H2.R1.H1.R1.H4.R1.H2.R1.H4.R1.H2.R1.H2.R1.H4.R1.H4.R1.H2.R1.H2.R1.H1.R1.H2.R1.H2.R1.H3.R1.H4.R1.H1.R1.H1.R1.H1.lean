import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 972885282792177702) (lf 57349)) (node (lf 105014031999119) (lf 1008918479804039244) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 13690847308) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 1153049057083326472) (lf 15101321375) (lf 15101321375))) (node (node (lf 13356032135) (lf 3391835) (lf 1153051260133146692) (lf 13356032135)) (node (lf 31339370061833) (lf 900803493592891416) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 936833944040112140) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 108861583835156) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222795) (lf 1008913529116033048) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 7527055295275178770462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 891802890870751259) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 1153052356557783062) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 918841537910636588) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532782744) (lf 105564659515436) (lf 105565532782744) (lf 105565532782744)) (node (lf 135804250415315) (lf 6051198663690790535176) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753999085758) (lf 129756331606096) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1597575) (lf 3359031) (lf 1062950674377408560) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 6346391613663047041048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 918834384776822838) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441489) (lf 135249326424076) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 92919001325701) (lf 3178857) (lf 1071975472529522768) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 92369446043676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7181262859) (lf 936833944174329870) (lf 7181262859) (lf 7181262859)) (node (lf 16577847527) (lf 8560172037099036901396) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 954848888547205148) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 864777995108745246) (lf 16308953267) (lf 16308953267)) (node (lf 7718232147) (lf 1071947981182058534) (lf 7718232147) (lf 7718232147)) (node (lf 140753327947984) (lf 107763280150566) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 13745439023113) (lf 107214061289518) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 918828887218683948) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061472918) (lf 17180983304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 1099005860212703280) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 7084324427007554584600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 1008918473160114252) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 6051207674188580175886) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888517) (lf 3252619) (lf 1153056760107286632) (lf 24740957888517)) (node (lf 59926672416781) (lf 100066027552796) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124496039062568972) (lf 10403102742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 1153049057888632852) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496389) (lf 900809546275553310) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 95668786282536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 891820488761327684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16443654372) (lf 16375513136) (lf 16443654372) (lf 16443654372))) (node (node (lf 119309428007049) (lf 15033172003) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 819750794927980590) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905540248) (lf 936823494652854280) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293453) (lf 118758262046756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 7674737355146901635140) (lf 2617319431)) (node (lf 26940786663461) (lf 112160387203096) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 936833943771676680) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 7231862345302922264590) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758603405) (lf 702645109250031640) (lf 13758603405) (lf 13758603405)) (node (lf 26941189316623) (lf 918820091125661724) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 13288128539) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 8560027923010472411158) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848893111279748) (lf 92369916117032) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 31339772715033) (lf 8265006128515753967656) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 1044949473161969744) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 127556503011396) (lf 7986815033) (lf 7986815033))) (node (node (lf 10478020865789331144716) (lf 1008913531800387648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 112162400469046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 1062968270321975332) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3326247) (lf 1062968270456193062) (lf 90119)) (node (lf 999903581552459918) (lf 117660831105102) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 14227767374) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1153055654153191432) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 8560226107782356140102) (lf 9740205143286557491204)) (node (lf 101716168335525) (lf 8265096191712208519192) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668971721) (lf 1071941932861472780) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 135249863294996) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365801) (lf 105563719991326) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791060552) (lf 1062939682415673380) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040960209) (lf 107763145932836) (lf 16040960209) (lf 16040960209))) (node (node (lf 100615985488019) (lf 1008900880973979692) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 116559775957036) (lf 516123) (lf 516123)) (node (lf 135804250415303) (lf 90169080578056) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105569) (lf 17181573200) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335443) (lf 3506491) (lf 118760409694256) (lf 1335443)) (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 118756651433996) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379454317793297612932) (lf 3539307) (lf 1153049061915164752) (lf 7379454317793297612932)) (node (lf 3154468875) (lf 6420241642551826022428) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 1071941932995690510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 8560181044298291658772) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 878294296917508126) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 900806792127774750) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 107762541953072) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 129753513033766) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261038683667218452) (lf 13087801408) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575901) (lf 1008900880974069804) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764505) (lf 9002749773083725561864) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 135256305746036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 96218610196615) (lf 7895981166252251250712) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 1008923970718318670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 9529851918) (lf 1892515) (lf 1892515))) (node (node (lf 9887797112474035109892) (lf 3539321) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915460010125) (lf 10469621788) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 882790749182656534) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 101165136543766) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 86866653634590) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 8264925063722461151272) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 1062957274601717828) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 100060793167926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 900815588220796974) (lf 12953575607) (lf 12953575607)) (node (lf 1558297153620230170) (lf 140746615554056) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326223) (lf 7305739405685070168100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 1153030369411907652) (lf 4764852231)) (node (lf 31339370061863) (lf 123155503644696) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614661) (lf 1107970729612066824) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 9002749776382260445198) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 10200834072) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637770711055) (lf 92369580261406) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1769627) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 7305739397988488773654) (lf 1957999) (lf 1957999))) (node (node (lf 47830433718279) (lf 783720904101576748) (lf 47830433718279) (lf 47830433718279)) (node (lf 4362543145) (lf 7896107275837910876200) (lf 4362543145) (lf 4362543145)) (node (lf 9002984002601856041108) (lf 127557845606504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206715971502136) (lf 135253084520516) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 103914386137229) (lf 109956397858883) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187618913452080) (lf 123157516910646) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14832803997) (lf 9002902895471056437256) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 1153049058962374692) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 9003056034351061729318) (lf 1106053)) (node (lf 352291) (lf 5829873772398985314328) (lf 352291) (lf 352291)) (node (lf 42336097181701) (lf 123159530176596) (lf 42336097181701) (lf 42336097181701)) (node (lf 193520556818512) (lf 90169349013516) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9740205152083657170948) (lf 3473761) (lf 1044953874094161990) (lf 9740205152083657170948)) (node (lf 128105521160359) (lf 6420178592157042720796) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 698139315632504846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 7231871355800711905300) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026924169) (lf 13087506460) (lf 14026924169) (lf 14026924169)) (node (lf 1369121227842879528) (lf 116558836432926) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101206733) (lf 140748495478820) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 127554355527716) (lf 17248919785) (lf 17248919785))) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 819749695416352812) (lf 1548467) (lf 1548467)) (node (lf 118211661586583) (lf 107761266884616) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 16510550134) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3408193) (lf 118761215098928) (lf 872488965)) (node (lf 8412490009117514285188) (lf 6715371531134182948888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 963875879145553984) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1153022669072302092) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3309933) (lf 1062977069904658536) (lf 9597722763)) (node (lf 15772000427) (lf 7527046286976412385308) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 738675560972320788) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047028777) (lf 8707800032884510294036) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 963857187447881758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309182611) (lf 127553751547952) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 12348489776) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 13691805772) (lf 101715094462613) (lf 101715094462613)) (node (lf 499741) (lf 105564793733166) (lf 499741) (lf 499741)) (node (lf 123709622493385) (lf 7674593206973476683784) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 6789149506826970382372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 7674737348549831868472) (lf 13221601413)) (node (lf 100617059360903) (lf 7084333434206809341976) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 698140414741495816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 127552879132686) (lf 1990851) (lf 1990851))) (node (node (lf 11610988683) (lf 3391869) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674276) (lf 7084369465202851627036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 1071941933532561430) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 134150485868566) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525703317) (lf 1008893184392585246) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 112161460944936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237829) (lf 936857584546742342) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880247) (lf 129754720993336) (lf 16577880247) (lf 16577880247))) (node (node (lf 253979) (lf 918839888039215168) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 8265060175009817395246) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 1153022668803866632) (lf 1810587) (lf 1810587)) (node (lf 3326229) (lf 7305793448880598712356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 9002947964452679057476) (lf 10134560903)) (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013063) (lf 698140415009931276) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241477) (lf 828740400520232974) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 819738699561877528) (lf 43432789794827) (lf 43432789794827)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 16375832692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 972886381230080022) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47832446984211) (lf 819749693805658147) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 8265105207707556298792) (lf 106115288719513) (lf 106115288719513)) (node (lf 47834326425623) (lf 140753058881640) (lf 47834326425623) (lf 47834326425623)) (node (lf 25502253116) (lf 127556637229126) (lf 25502253116) (lf 25502253116))) (node (node (lf 990895282651873428) (lf 112155421147203) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338135) (lf 8707800026287440527368) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 936839987327270950) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 882806686598234160) (lf 1597573)) (node (lf 1400995) (lf 7084252369413516525592) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 108861046964236) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 92919001325703) (lf 3162467) (lf 1153049061244076102) (lf 92919001325703)) (node (lf 128104447385737) (lf 7379409283991684235292) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 747682759824424974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 1044916484390125588) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358739894408) (lf 900827138327379996) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466419) (lf 819741998834958366) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 936839992360697894) (lf 15101206729) (lf 15101206729)) (node (lf 140753462198504) (lf 135250937036836) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7896026202252887867526) (lf 900827139535339566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 127552476479496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 134155988795496) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 134154915053616) (lf 1409392645)) (node (lf 30239724216359) (lf 8264898033328603856920) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 918844280381472840) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1062968268711362572) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 140753327816812) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 6715398554930970476572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 936833944576983060) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 1098997066267262996) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 94569274638376) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 882806692436803640) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679253) (lf 1769520) (lf 7852679253) (lf 7852679253))) (node (node (lf 119309428007063) (lf 14227767363) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565801250972) (lf 116559910174766) (lf 105565801250972) (lf 105565801250972)) (node (lf 1008925627905638600) (lf 9002758780282980319240) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3522827) (lf 9002758795676143108132) (lf 3522827) (lf 3522827)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 1044953873154637880) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 8264925054926368129048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 85221278351368) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 135249460641806) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537246853) (lf 3506557) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1269808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 738672805482364950) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822122132367603810436) (lf 878297596123529256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 7084369471799921393704) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1071965573368102982) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 17181376568) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 105558351306816) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 8265096203806836424750) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 8560172030501967134728) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 972886382169604132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 1071975471724216388) (lf 11208351879)) (node (lf 57727649128485) (lf 7822284261949826400280) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 85221546786828) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 1062968268845580302) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879698046982) (lf 107212584894488) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458746023) (lf 774706002561171486) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 747687708499165220) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1062968269382451222) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 900814494413422636) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897448) (lf 783720898397323308) (lf 105565532897448) (lf 105565532897448)) (node (lf 12618104422856248672278) (lf 1099009161364930670) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248936127) (lf 135253218738246) (lf 17248936127) (lf 17248936127))) (node (node (lf 10551960965571011592206) (lf 963882476215304259) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441906360) (lf 13422411848) (lf 140750441906360) (lf 140750441906360)) (node (lf 6376054815) (lf 1062968268442927112) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 7231952430489609371686) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 1153029267886997542) (lf 90117)) (node (lf 855771350710796430) (lf 116553870327875) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 116561923440716) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 8781713103371979554824) (lf 1827031) (lf 1827031))) (node (node (lf 1122313) (lf 3440987) (lf 1153055658179723332) (lf 1122313)) (node (lf 57728186064937) (lf 918817892102406168) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 118757658820620) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 14496727060) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 711654507528044572) (lf 10671480967) (lf 10671480967)) (node (lf 1071952929991475342) (lf 7895990176750040891422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513254010252525640) (lf 891802896575283236) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040911023) (lf 91270471270436) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834823) (lf 94568939372588) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 109962706092076) (lf 516157) (lf 516157)) (node (lf 119311441748119) (lf 666607514862911496) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753998954686) (lf 130855843250256) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1071957873766367280) (lf 1204363)) (node (lf 10773348921001831055364) (lf 6420178589958019465240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377247941) (lf 8265060179407863906358) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191888) (lf 6789140486433576091660) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11342651529) (lf 3211625) (lf 1098997070293794896) (lf 11342651529)) (node (lf 1044936279962468488) (lf 7527028272577902870556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 118757658837006) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 9002893894868871446548) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 954870333855924252) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 7822284265248361283614) (lf 16308920467) (lf 16308920467)) (node (lf 5839151123) (lf 1098969578946330662) (lf 5839151123) (lf 5839151123)) (node (lf 1990771) (lf 108862791794726) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301653) (lf 12215148598) (lf 31337759301653) (lf 31337759301653)) (node (lf 855787295240175770) (lf 7896125292435443646508) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798001593970114710) (lf 6789140484234552836104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 17181802604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 140753058463792) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 7527046284777389129752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 8265096220299510841420) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 6789077437138304417806) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932933) (lf 3408249) (lf 9003083094431732973676) (lf 42333143932933)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 738675561106538518) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 9003074038853966594068) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190542357) (lf 918823944785068062) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 7379481348182792060968) (lf 135801968418983) (lf 135801968418983)) (node (lf 1531287650685304852) (lf 936856485035114564) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443654356) (lf 16509747248) (lf 16443654356) (lf 16443654356))) (node (node (lf 828746454143238280) (lf 15033720928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627771322520) (lf 118756382998536) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326221) (lf 1044925280483147812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 972886384317087812) (lf 4764803079)) (node (lf 31338833174565) (lf 10201186328) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532530700077023300) (lf 1044920334828765192) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693637) (lf 7305649321597894688782) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 711652308504789016) (lf 13758734477) (lf 13758734477)) (node (lf 61026184060967) (lf 7896125283639350624284) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 13288824902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 8781388851895389683734) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 107213658636328) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 7527172394363048755240) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1062963871671484496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597305) (lf 129755526299716) (lf 7852597305) (lf 7852597305))) (node (node (lf 1279038238836817932) (lf 918844286085726280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047702584) (lf 12214452278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 972886380290555912) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 1098997067341004836) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 1098997067475222566) (lf 548871)) (node (lf 8191210140077751713934) (lf 963886874261880899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 14362001486) (lf 1728707) (lf 1728707)) (node (lf 193520556818512) (lf 1153056753664835592) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9740205152082650513412) (lf 3375457) (lf 8707800060372300988486) (lf 9740205152082650513412)) (node (lf 92919941079177) (lf 8265105198911463276568) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013001) (lf 1098963530625744908) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 17181081620) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622125) (lf 109961766567966) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 1071946881670430756) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936169) (lf 108862657576996) (lf 17248936169) (lf 17248936169))) (node (node (lf 118208171532435) (lf 11677319203) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 117659287601196) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 91268592222216) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105537) (lf 15571026024) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1098986069003108400) (lf 1597587)) (node (lf 125905424130181) (lf 7526983234382605828120) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412634141899923931268) (lf 7896125303430559924288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909264) (lf 972878683977482252) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1006739467) (lf 3178861) (lf 9003074071839315427408) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 94568469331996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 140747891392526) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 9002902902068126203924) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570224147) (lf 774706000279396382) (lf 5570224147) (lf 5570224147)) (node (lf 31339772698647) (lf 918821190637289502) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 108862053597232) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 130853024677926) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683667218440) (lf 13423108168) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 532541) (lf 8265096202707324796972) (lf 532541) (lf 532541)) (node (lf 123709622509769) (lf 1153011673687425032) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 17181868148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 8707746009480191049784) (lf 13221568645)) (node (lf 127005338443943) (lf 8264916047727113371672) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 8265105231896812109908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 101164599672846) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 116558702215196) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 891797948437413910) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 108861718052886) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 107212987547678) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530389) (lf 1071964473856475204) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 114361557975096) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684850651272) (lf 107214598160438) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 918829986730311726) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 7674674271766769500168) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3375445) (lf 972891881875308612) (lf 2617434119)) (node (lf 26940786663433) (lf 7084369463003828371480) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125765) (lf 140747891343368) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 9076536752677232869390) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 10939990040) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 7379454321087469649950) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232238784527) (lf 15570526312) (lf 52232238784527) (lf 52232238784527)) (node (lf 61029808201775) (lf 972878684648570902) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 47832447000599) (lf 878297596391964716) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 8265042157312772997160) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 130856380489838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502318700) (lf 17181474884) (lf 25502318700) (lf 25502318700))) (node (node (lf 121508719730829) (lf 109964249645128) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197744825) (lf 109964048269376) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832738461) (lf 1153030365385375752) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 9003074047650059616292) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1153049059096592422) (lf 1138821)) (node (lf 417827) (lf 6346382606463792283672) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 123159664394326) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 23623114832) (lf 91268860657676) (lf 23623114832) (lf 23623114832))) (node (node (lf 10268778631) (lf 3490145) (lf 1098997069622706246) (lf 10268778631)) (node (lf 128104447402121) (lf 86871887822876) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 698140415144149006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798663) (lf 882786895388868628) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026907785) (lf 819740898585133084) (lf 14026907785) (lf 14026907785)) (node (lf 1369129474381430828) (lf 117658348077086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206733) (lf 91269867372582) (lf 15101206733) (lf 15101206733)) (node (lf 15906709713) (lf 129753378816036) (lf 15906709713) (lf 15906709713))) (node (node (lf 6715326495144419672198) (lf 864786796906020910) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 7896026213243641315372) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 108860778528776) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 2097368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1098992666072973360) (lf 1409359877)) (node (lf 1026913085091496068) (lf 7084306412609045069848) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 47834058006599) (lf 1008911876090347584) (lf 47834058006599) (lf 47834058006599)) (node (lf 827427) (lf 972885281047347212) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3342701) (lf 1071984269159415912) (lf 13624254603)) (node (lf 11745452171) (lf 774704903049543708) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 747682760227078164) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 9002947938064399990804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8265096195010743402526) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 129752774836272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1108019665060905138) (lf 13153894448) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 119307280507029) (lf 639043) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559213) (lf 109962840309806) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493337) (lf 972868788104249352) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 7305658340891777351716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 9002902921859335503928) (lf 11074183301)) (node (lf 127005875364007) (lf 7527055291976643887128) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 10402988040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 129751902421006) (lf 1990819) (lf 1990819))) (node (node (lf 13758472331) (lf 3416479) (lf 13758472331) (lf 13758472331)) (node (lf 1062944631225090188) (lf 7379562406379015110684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1098963531296833558) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742765) (lf 135249997512726) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235077) (lf 774711505823563816) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 11274928168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007239381) (lf 118760544624710) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805995245751) (lf 130854232637496) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 221195) (lf 918839882200670272) (lf 221195) (lf 221195)) (node (lf 12819292319) (lf 954858784151945262) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 7305793433487435923464) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 972885282657959972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 1153035866970128452) (lf 11208302727)) (node (lf 57727112241161) (lf 7379562404179991855128) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 10403020812) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 140747018207246) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 864774695835664408) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218744414351) (lf 6715389548831227346974) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 16509747227) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648378493627121710) (lf 972891878788300822) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 47832447049751) (lf 864785690750451747) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107875993) (lf 95669054717996) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426780905495) (lf 1071986464089030764) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994790460) (lf 129755660517446) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 990895282651873420) (lf 112163272900684) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 117660629778496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338127) (lf 9002947931467330224136) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 1044926379994775590) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 891813885987192880) (lf 1138823)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890961617) (lf 14496661516) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10268778629) (lf 3195235) (lf 1153055658313941062) (lf 10268778629)) (node (lf 128105521160329) (lf 7526983236581629083676) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 85221681004558) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 9002839851673342902292) (lf 16577798375) (lf 16577798375))) (node (node (lf 13959807116) (lf 918820090991370268) (lf 13959807116) (lf 13959807116)) (node (lf 3691405331) (lf 8264961087021922041886) (lf 3691405331) (lf 3691405331)) (node (lf 1712329) (lf 118758397141030) (lf 1712329) (lf 1712329)) (node (lf 130857723298000) (lf 17181212708) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7896026205551489900678) (lf 918829992434565166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 129751499767816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 135255500439656) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 135254426697776) (lf 2483134469)) (node (lf 30239724199943) (lf 6420241640352802766872) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 963880277192065096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 1153049057351761932) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3285391) (lf 140753462034542) (lf 1155085)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 118757658886164) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638241449) (lf 140751985082388) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 7527046293573482151976) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 891813891691561016) (lf 64327135158293) (lf 64327135158293)) (node (lf 958565) (lf 15570108464) (lf 958565) (lf 958565))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 8265118743802991411352) (lf 1153012773199069192) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3178765) (lf 1153012775078117412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1098997068683182136) (lf 1105927)) (node (lf 8486322021408760414342) (lf 100065759117336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 828747552714588168) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 6125057700878335901710) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 26941189349415) (lf 8265006121918684200988) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 12349300792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7231862349700968775702) (lf 15906726093) (lf 15906726093))) (node (node (lf 954848893111279762) (lf 11275624488) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35737953558569) (lf 7379517376979811090472) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771093) (lf 1098987171132375110) (lf 134704738771093) (lf 134704738771093)) (node (lf 1112522164304265398) (lf 108864805060676) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 107215269249088) (lf 1269899) (lf 1269899)) (node (lf 1564831) (lf 8265105211006091182126) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 8707745983091911983112) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 8560181053094384680996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 1098997069488488516) (lf 13355835527)) (node (lf 31338833158153) (lf 7896071238244798824472) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 828747552983023628) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1153052356020912142) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105863866925062) (lf 954846689523949592) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 90170355744804) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958119) (lf 140751985098774) (lf 1958119) (lf 1958119))) (node (node (lf 118207768879251) (lf 900827139401121836) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532897432) (lf 7895990184446622285868) (lf 105565532897432) (lf 105565532897432)) (node (lf 12618104419007622332438) (lf 1108016360619688046) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577847487) (lf 17181491270) (lf 16577847487) (lf 16577847487))) (node (node (lf 10551960982613777399830) (lf 963882483530252364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 116561655005256) (lf 1597507) (lf 1597507)) (node (lf 6375989279) (lf 1098997065461956616) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 972878685722312742) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 8707800042780114944038) (lf 155653)) (node (lf 999886538786652302) (lf 116561319460942) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 117661435084876) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 9003074032256896827400) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926082057) (lf 3473755) (lf 1153056757691367492) (lf 40134926082057)) (node (lf 57727649128457) (lf 7822338305145354944536) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 1044920335097200652) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 129752305074196) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 774704902311346204) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 8264925058224903012382) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076940) (lf 118758262923300) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040960233) (lf 11006246948) (lf 16040960233) (lf 16040960233))) (node (node (lf 118207768879239) (lf 107213927071788) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 112161729380396) (lf 499739) (lf 499739)) (node (lf 122610110881991) (lf 8707529810309797806088) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753462083774) (lf 134154378182736) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1098979471933243440) (lf 1335435)) (node (lf 10773348923200854310916) (lf 86871619387416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764496) (lf 7305649320498383061004) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490135177) (lf 3309929) (lf 140751985573968) (lf 13490135177)) (node (lf 1044936279962452104) (lf 756690504540028956) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 1044920335231418382) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 1153029266679037972) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 963856087936163868) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177395601554) (lf 7896071241543333707806) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438002440724053245970) (lf 1107976778201088038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 114360350015526) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 12886237248) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 972867688592605192) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 135255903092846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 1099008059235991600) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 774702704026288152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 8265105227498765598796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990887) (lf 90169483231246) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 109961632350236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 747682760361295894) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535279146) (lf 90170020102166) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46731190509573) (lf 918821190502998046) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968418967) (lf 7527055300772736909352) (lf 135801968418967) (lf 135801968418967)) (node (lf 1531287650685190164) (lf 118760410406980) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 134706416615636) (lf 2097200) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972861642219094152) (lf 15033172035) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309023) (lf 8265006131814288850990) (lf 4228309023) (lf 4228309023)) (node (lf 778315) (lf 1044909887320358920) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 1098968476816900132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101424440460528091144) (lf 1062934733338279944) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315693605) (lf 8560027918612425900046) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 954848888547295260) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523139599) (lf 13959913552) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307497500845) (lf 828744798566744086) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650343447) (lf 1008913530189774888) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 900812289685913640) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 1071971070926241872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206716105818168) (lf 130855037943876) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1279055281468424212) (lf 918844288233209928) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1441187619047702576) (lf 116560447045686) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 8560181037701221892104) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 140751985213476) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 140751985229862) (lf 155659)) (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 15033172046) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 6051171644292049518604) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 9002947965552190685254) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 6198817663272125448220) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1107970729880502284) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986864231) (lf 7305649324896429572116) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722761) (lf 10940022812) (lf 9597722761) (lf 9597722761)) (node (lf 35737416622121) (lf 112160789856286) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432137) (lf 1098968479434702884) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 114360215797796) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615985488007) (lf 11678277678) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 123156845821996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804250415255) (lf 9127198728) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248821441) (lf 15839461484) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 140750642249776) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 8264852997332330070040) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 8265060184905422045248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214430691536) (lf 8707691942095406694412) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5033271307) (lf 3195245) (lf 1153055658985029712) (lf 5033271307)) (node (lf 11745468587) (lf 6715389547731715719196) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 698140415546802196) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 1153030366190682132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 774708756708950046) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7896125284738862252062) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 114359611818032) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683667202056) (lf 13423370312) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509721) (lf 747672308155727880) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 17181884534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 9002893914660080746552) (lf 10000375941)) (node (lf 100616656707719) (lf 95667712540696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 698134917183275016) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121271134789636) (lf 3219847) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 130303739076749) (lf 117658213859356) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 936833944711200790) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458493610) (lf 14496743446) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525670547) (lf 954849988058832926) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 105564391079976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 1098986071620747332) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 14497022008) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 954863182198366262) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 7822338317239982850094) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 8707691955289546227748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 8560226106682844512324) (lf 4765048839)) (node (lf 57727649128487) (lf 7527091320773662916632) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 698136016963354636) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 6789149494732342476814) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 13087473688) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 8264898036627138740254) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806735) (lf 15838961772) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318350) (lf 9002839852772854530070) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 30238650327059) (lf 11544059948) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825541145) (lf 8265060171711282511912) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834291348) (lf 1062977065811017832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208914994790460) (lf 114362497499206) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 846763051944411276) (lf 963880277192015939) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728441) (lf 112163071557696) (lf 141300197728441) (lf 141300197728441)) (node (lf 1008927826794610844) (lf 972891877848776712) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3473695) (lf 828753594659766310) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 9003074048749571244070) (lf 1204357)) (node (lf 1351843) (lf 6420169582758764707864) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 7527136373262611120182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179345) (lf 9395634188) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11342520455) (lf 3514795) (lf 140751985492038) (lf 11342520455)) (node (lf 101716168319113) (lf 6715326497336932417564) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 10403037198) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 891794094777827348) (lf 7986798631) (lf 7986798631))) (node (node (lf 9530605704) (lf 864776894858919964) (lf 9530605704) (lf 9530605704)) (node (lf 1369129474381430824) (lf 123155906297886) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1712333) (lf 882796796832153638) (lf 1712333) (lf 1712333)) (node (lf 17248919761) (lf 130852890460196) (lf 17248919761) (lf 17248919761))) (node (node (lf 7895918115861830975622) (lf 864786790463569966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 8264961094718503436332) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 114358336749576) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 129757942218856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 127557845188656) (lf 2483101701)) (node (lf 1026915284114751620) (lf 7379454317788934766616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 8265096213702441074752) (lf 56630687948871) (lf 56630687948871)) (node (lf 876647) (lf 972891878117212172) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3162479) (lf 1099005866923688040) (lf 11476787339)) (node (lf 15772016811) (lf 7895981168451274506268) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 882790749048438804) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 1153035863748902932) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 10603487262) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 8265105202209998159902) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 130852286480432) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 13288128560) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 1597518) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 112161863598126) (lf 12953559197) (lf 12953559197)) (node (lf 119311307448473) (lf 8560036922513145774088) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293449) (lf 972868789983297572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 9002947957855609290808) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 783709903281045528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 738675560167014408) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3441021) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 7527136358968959959068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 11007123492) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 17181098006) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670533) (lf 878296496611885096) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 116559507521576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 1044943975603830854) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 134152767569976) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 918841539252813888) (lf 1286299) (lf 1286299)) (node (lf 1564855) (lf 963865983540903982) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 7674728314962298044424) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 8560172045895129923620) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 1044953873959944260) (lf 13355786375)) (node (lf 31339370061861) (lf 7527136356769936703512) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 738675560435449868) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1153029266276384782) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536647) (lf 918841536568459288) (lf 43433863536647) (lf 43433863536647)) (node (lf 131403384971431) (lf 7084324430306089467934) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 16510050422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493358686254) (lf 8707800033984021921814) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288604825) (lf 6715398563727063498796) (lf 106115288604825) (lf 106115288604825)) (node (lf 12618104422856248672326) (lf 1108015261108060268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001711) (lf 130855172161606) (lf 17249001711) (lf 17249001711))) (node (node (lf 8117414155484147122316) (lf 954875276826345539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 123158187999296) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510338079) (lf 1153035862943596552) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 1098969576328527910) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 936849882931986480) (lf 1204359)) (node (lf 1351717) (lf 702645109988229144) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 8265006136212335362102) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345474265) (lf 127552744914956) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11342520453) (lf 3260771) (lf 1044953874765250640) (lf 11342520453)) (node (lf 828755251310133384) (lf 711654508266242076) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7181295691) (lf 882790748645785614) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863))) (node (node (lf 13959807112) (lf 85767142006812) (lf 13959807112) (lf 13959807112)) (node (lf 11289920813158002606098) (lf 7379562407478526738462) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843409) (lf 1044926383417786406) (lf 1843409) (lf 1843409)) (node (lf 140753462198480) (lf 11140464678) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7896026205551422750854) (lf 918841538044854318) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 7527172396562072010796) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 134149546344456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 17181769832) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 17181638704) (lf 4630618117)) (node (lf 56628540203047) (lf 94568200896536) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 6051198666989325418510) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3342703) (lf 140753864687732) (lf 24740957888523)) (node (lf 26941055082509) (lf 783712102304301084) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 1044920335634071572) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638012073) (lf 8707908119275567382548) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944596496403) (lf 878301993499017246) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 774711500119310376) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 1062950677531951160) (lf 64327135043605) (lf 64327135043605)) (node (lf 958549) (lf 15838576688) (lf 958549) (lf 958549))) (node (node (lf 119307280490633) (lf 14362632278) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592311) (lf 123156980039726) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905638552) (lf 828737101985349640) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195149) (lf 828752495148138532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 9003056044246666379320) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 882790748243132424) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 738668407435853838) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 26941189349391) (lf 7527172387765978988572) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 13153894427) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 7305649325995941199894) (lf 15906726061) (lf 15906726061))) (node (node (lf 954846693886673028) (lf 878301994170105896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 819747496393097256) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 1107994370387132486) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 114362363281476) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286173) (lf 954868679756505152) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 9002893888271801679880) (lf 1663131) (lf 1663131)) (node (lf 3522841) (lf 9076689887159191650340) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 140751985475652) (lf 11208417415)) (node (lf 57728185999397) (lf 8265006119719660945432) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013061) (lf 882790748511567884) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 90169885884436) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598982) (lf 963853888912908312) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458745999) (lf 8264916051025648255006) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 828752501791981604) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 8707908120375079010326) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301511) (lf 918828887084204067) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717040758936) (lf 8264925065921484406828) (lf 101717040758936) (lf 101717040758936)) (node (lf 12618104422856248573974) (lf 8707493781512778776584) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16040845503) (lf 14497218640) (lf 16040845503) (lf 16040845503))) (node (node (lf 10551960982613777399822) (lf 1008918477656555596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 117661166649416) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 140751984984072) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 8560118003799113007142) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1044953871946678310) (lf 286725)) (node (lf 999903581552459926) (lf 117653516173379) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 123158993305676) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 1153051256106614792) (lf 1826975) (lf 1826975))) (node (node (lf 9740061028098481635332) (lf 3490139) (lf 972891882009526342) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 7896125281440327368728) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 1062934733606715404) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 134150351650836) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745353871) (lf 878296495806578716) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 100066161770526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 1044925283906158628) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17248936173) (lf 101166076067876) (lf 17248936173) (lf 17248936173))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 11543363628) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 972859992011096072) (lf 122610110881943) (lf 122610110881943)) (node (lf 135255903944894) (lf 135253889826896) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597579) (lf 3391803) (lf 140749836845104) (lf 1597579)) (node (lf 95119098552453) (lf 6715326495137909162008) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 8265042170506912530496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 972867688861040652) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13490266249) (lf 3342697) (lf 8707908152260916215888) (lf 13490266249)) (node (lf 3154485291) (lf 8264898035527627112476) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 1062934733740933134) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 7674737328758622568468) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 1008892084880957468) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8265006123018195828766) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 101158828245019) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 12885450816) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 963864884029276204) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 8707601867903835865096) (lf 119311441764553) (lf 119311441764553)) (node (lf 3482023) (lf 17181818990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 140753461166128) (lf 10000343173)) (node (lf 100617059377319) (lf 7822194189957278826520) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 1008922871206674510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892547) (lf 91268994875406) (lf 1892547) (lf 1892547))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125925) (lf 112160655638556) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 85222217875478) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 10066722838) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981044251920580612) (lf 918841536971112478) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 783718699374067752) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1044942876092203076) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443539668) (lf 107764488110136) (lf 16443539668) (lf 16443539668))) (node (node (lf 972878684850667668) (lf 15033983072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228243487) (lf 7527172397661583638574) (lf 4228243487) (lf 4228243487)) (node (lf 680011) (lf 1098953083654111240) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 140748494602276) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 9002902928456405270596) (lf 2617368583)) (node (lf 57727112241189) (lf 117657945423896) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077006856) (lf 1071941932593037320) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7852564549) (lf 8781388847497343172622) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 878297595049787416) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841409253391) (lf 963856087936253980) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806791) (lf 1769499) (lf 61028331806791) (lf 61028331806791)) (node (lf 1067481769849749676) (lf 118757322522646) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836387863) (lf 783720896249823267) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953443865) (lf 7822320299542938452008) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 140751448268880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716105719864) (lf 134153572876356) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1279055281468424204) (lf 109962102161480) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047669808) (lf 117659958689846) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 8707754990291166740488) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 9003056033251550101540) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8707908129171172032550) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1008922877850550356) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 23623114846) (lf 9002677717688710758412) (lf 23623114846) (lf 23623114846))) (node (node (lf 9740205152083657170950) (lf 3440993) (lf 1153035867104346182) (lf 9740205152083657170950)) (node (lf 101716168335497) (lf 6346391615862070296604) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906121) (lf 140747891376140) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 8707601874500905631764) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026924173) (lf 10469531676) (lf 14026924173) (lf 14026924173)) (node (lf 35737416605737) (lf 10603839518) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432137) (lf 1107975678689460260) (lf 14027432137) (lf 14027432137)) (node (lf 17248936145) (lf 14496858148) (lf 17248936145) (lf 17248936145))) (node (node (lf 118208171532423) (lf 13087653934) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 7084369473998944649260) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 101164197019656) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248821441) (lf 16376332404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3375425) (lf 118760543928368) (lf 1089541)) (node (lf 1026915284316102818) (lf 92369177608216) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 954868679756595264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 9002839847275296391180) (lf 843877) (lf 843877))) (node (node (lf 80396297311661228071944203) (lf 3244397) (lf 1153056758496673872) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 7084324429206577840156) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 9932333076) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 8560226080294565445652) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 774706001822973982) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 8265060166213724373022) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 14496784432) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 17181229094) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 13690830915) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 100067235512366) (lf 499757) (lf 499757)) (node (lf 119311441666201) (lf 6789149491433807593480) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211529) (lf 747687701318516772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1153029269094957112) (lf 11074117765)) (node (lf 127005875314855) (lf 6715398552731947221016) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 698136016694919176) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 108861181181966) (lf 1925283) (lf 1925283))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 846771849111306380) (lf 123155772080156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 1044920335768289302) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 129752439291926) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 963857187447791646) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 109962437656616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 140750642962500) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 127555697705016) (lf 16577880279) (lf 16577880279))) (node (node (lf 237595) (lf 1008906378532118582) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 7896125293534955274286) (lf 1581247) (lf 1581247)) (node (lf 1810635) (lf 8707691939896383438856) (lf 1810635) (lf 1810635)) (node (lf 3293461) (lf 9002839860469435924516) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 8707800059272789360708) (lf 9597689991)) (node (lf 31338833174537) (lf 819738700300075032) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 698139315498287116) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1153012773601722382) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 819744752580083736) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 6420241643651337650206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 15973179502) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648378493627318318) (lf 1153022669743390742) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830836371475) (lf 11543273516) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719529) (lf 1008898681950814248) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761367) (lf 1071984265065775208) (lf 1761367) (lf 1761367)) (node (lf 25502318652) (lf 14497136710) (lf 25502318652) (lf 25502318652))) (node (node (lf 990878240020267148) (lf 112161125417036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 12885540928) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826911) (lf 8560226073697495678984) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 891803990382477350) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1153052357631524902) (lf 1335429)) (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 864791189248278582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 107761535320076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490004103) (lf 3539297) (lf 8707908146763358076998) (lf 13490004103)) (node (lf 128105521160357) (lf 7084261378811794538524) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 738675560569667598) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 936830091722620948) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358739894408) (lf 900805692213452828) (lf 114358739894408) (lf 114358739894408)) (node (lf 1369129474381414440) (lf 7527091324072197799966) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206729) (lf 891803996086911014) (lf 15101206729) (lf 15101206729)) (node (lf 17248886993) (lf 134151425392676) (lf 17248886993) (lf 17248886993))) (node (node (lf 7896026205551489900690) (lf 900815593925050414) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 864785691690139692) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 14496628744) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 130857453863016) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 129756868476976) (lf 4630585349)) (node (lf 1368103) (lf 7895963151853741735960) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 1153035863212032012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3211631) (lf 140753059381352) (lf 13624270987)) (node (lf 15771984011) (lf 95667980976156) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162573) (lf 891797948303196180) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 1062968269248233492) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161436819) (lf 10940039198) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091751) (lf 6420241649148895789096) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 135250333057072) (lf 64327135158341) (lf 64327135158341)) (node (lf 958579) (lf 13959299120) (lf 958579) (lf 958579))) (node (node (lf 119307280507017) (lf 14228414548) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 11677581358) (lf 12684992669) (lf 12684992669)) (node (lf 123709622395033) (lf 8707610875103090622472) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 1153035866164822072) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 7895990173451506008088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 747682759421771784) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 134149948997646) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3473789) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763625100) (lf 864776895597117468) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 11141341222) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 6125057705276382412822) (lf 7315497005) (lf 7315497005))) (node (node (lf 702645114753925252) (lf 783718705078321192) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 1062958374113345606) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 135252279214136) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 105558351282211) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 1008901980485697582) (lf 12819226783) (lf 12819226783)) (node (lf 1826971) (lf 972885280778911752) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 9002893903664964468772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 1062968272469459012) (lf 10134610055)) (node (lf 26940786647049) (lf 864774696573861912) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 747682759690207244) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 1044953870336065550) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 83568118751256) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971407) (lf 7527046288075924013086) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 2097307) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958123) (lf 1153035863883120662) (lf 1958123) (lf 1958123))) (node (node (lf 87421443301523) (lf 864785690951942188) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495894168) (lf 7527055302971760164908) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12617996332616565440534) (lf 140753327317100) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001695) (lf 134153707094086) (lf 17249001695) (lf 17249001695))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 112163608428616) (lf 140750441922744) (lf 140750441922744)) (node (lf 6376054863) (lf 1044953869933412360) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 140748628820006) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 1044936275599491120) (lf 1335431)) (node (lf 10773096719422698307588) (lf 6198817661073102192664) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907840344261) (lf 900819986267308086) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474257) (lf 129751768203276) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490004101) (lf 3309923) (lf 1062968273274765392) (lf 13490004101)) (node (lf 1044936279962468516) (lf 6420223628153316507676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302214667) (lf 891797947900542990) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 7674728321559367811092) (lf 15638257831) (lf 15638257831))) (node (node (lf 13959790728) (lf 107212853329948) (lf 13959790728) (lf 13959790728)) (node (lf 12282388627) (lf 7527136360068471586846) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1062940781927301158) (lf 5839167571) (lf 5839167571)) (node (lf 140753462165712) (lf 101166210285606) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1253401) (lf 95668451000366) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 900814488709169196) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 135249057988616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 1062977062656868400) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 6715389545532692463640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 963882476215320652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 9002677718788222386190) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3482023) (lf 1153051262549065832) (lf 42333143932939)) (node (lf 59926672416805) (lf 7895990175650529263644) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531386380) (lf 1071941933398343700) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1049465172316979368) (lf 9003056024455457079316) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190509587) (lf 864777994370547742) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 8264916056523206393896) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531287650685304900) (lf 1071957876786708536) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 134706416615636) (lf 15972810800) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007061) (lf 14362001475) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 7527091332868290822190) (lf 4362592303) (lf 4362592303)) (node (lf 977398781112287384) (lf 882780298319101960) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 891802890870849572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 9003074058645175894072) (lf 1543577607)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 891797947497889800) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 6789140487533087719438) (lf 7047258149) (lf 7047258149))) (node (node (lf 11611119757) (lf 112163272884259) (lf 11611119757) (lf 11611119757)) (node (lf 61026184060971) (lf 900805692616146972) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132620) (lf 13154607172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 972867689532129302) (lf 15906676941) (lf 15906676941))) (node (node (lf 954848892909928580) (lf 918841537642201128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 8264961092519480180776) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 140750777180230) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913337) (lf 14497120324) (lf 7986913337) (lf 7986913337))) (node (node (lf 33537050976269) (lf 1008911876090257472) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568176) (lf 109963377180726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 999920077649821850) (lf 1153029265873731592) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3375389) (lf 1044953871812460580) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 1153049061109858372) (lf 13355901063)) (node (lf 57727112224777) (lf 7527172385566955733016) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 891797947766325260) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 101165002326036) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 1008889885857701912) (lf 10671480971) (lf 10671480971)) (node (lf 855780147877691534) (lf 95668115193886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412361) (lf 882795697320525860) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958063) (lf 1153049058022850582) (lf 1958063) (lf 1958063))) (node (node (lf 100615985504407) (lf 918828892922937388) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495894168) (lf 100067101294636) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441748167) (lf 8707502788712033533960) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999085790) (lf 127557308317776) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 86441664369572064459407374) (lf 1008918473160097859) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 8707908112678497615880) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 1153022670817132582) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p31899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e6385923787b6181c3c15235890610b28e1c20f034a0cac8e1808ea4670b84120523185b2042a917c84d0b0e0902916c04d231548ae45086b2a4530f6c913c607040d489600880210cf6155c21648a78f6e20b445386b2a447444442445879112201a2c1c5870b06177a910d1991141487e17182408b43192c39f459f8b3e174c2d0521d81021fc290dc5a92433149c2ce52178cf6155c8d350db880a436a903c32d240d485634985730879484e04687b591121ed2908c1b7072f01c405443558d4e01d4224435386a60e5c1aa520f8cde1afa8c6c20d2319481e1079206a41b200c3e3c8c10f8d482e2c58448a41300540088192a40f1a2c03582428887101c2215205841e048c0d1832b048605d4402920391761f5a900c07b088d47fe2f091fd8bfa1892887c081221d47ee0c086050b3947e60a885e90acd47de2c48442a3eb0eac1d78b80a3e7172c741c3d50f05066e7a681a71d05065e0cd801d032d47c68f891f31e2209ec7a751f384fe0a1c78351f19b32363c13e8d88a3df0854027822ca3db0f042fa9178a3d70db41b48a5ca3d304b40ab47478bc216c431247438e8e18f43a150df8046035c86f51e7858a235c406c8bf1019479615382f0a3c719fc11a454f8a9e177a8f0c7270e81477e393867b0e8108261ca838f0c02082219cc62d23bd0cd619c8335074509761e983d704b9477e2ff8624a3bb0f441a651db825a065242ec7890c55215642a88d310b9476641688a68443083401d82c30441475e096815ca3ab1b1c37351d38f160fd2876c1d721da177a8e6c14d2399474610b91cf8d520972316c4050bc2178c217462b8c5a172c315482b871a20e44154823918e208a8e6c5e907d107ce0ea81f28a5314a439951cb84320abc01651b180c646c28e4c69708770ffc21d51c787fe01b421e51c5842e1a9432a51c38486470644c87aca37f0a3c352807304b146f604587f58fea46ee46687ae902f230440b45478a8e177a8dcc6b3048246de44c88a0a36b232c40951b3a33221828d8c3ff087646be0458847908e232c3d651ad8e7a2d528d5c53f23532354437c8c710dd469e2028485009610b28d2c6550e5a177a8d1c3651ead23461df83e08f4723443d191a1911a183a8cfc3a907c5231646a87650f4b1e94462519d87561db220bc3fd082d466e3f991999196211a8cbd19723323c9c1308f10a33309e41368f02a32f3c1479d82671e3946562e885dd09b5464e1068220a3230ff432e845b082d0336066918f8f7e1fda8c6c65f007e088a8c5c12d02b1462630383db0f0943761e990dca2f345e430751878bce107426d51858c061d643c151838f020cf4183518183a20f140b281faa2ff07441e380f703f9458e1df9162a2fb0ebc36b8770a2f718448bcc3e522ef224c44a8834840f075c10341618bfe1e340adc3cf0f0903260ad801502c100160068005096a03221fcc215009219f414a823287ef0fe41c783f68f2f01542144795801e1e5c3ca51758d9612a2225c07f08951f6e46387da8897101c2cb86a7089545ce1ec8786a2e319c4213516f842e0cec148825aa2db197c1105147880e451a3e7c3d50f011e7e3cf87ce8abb1624224454d8a9a15742ef516b8e4e0cfc3ad516986420e8a8b3c5e709bd459602a815ca2c70eac1f25161804606528afc12d033111162038444a2bb101410a80570059456e29385dea2b311b48a451578cee134c2175155855a0b3a45ac8cb1169454e65485dea2a319fc02b842a90872224421514f919a1fd28a6c7270eb511162c584710889452e23991498d3a450a8a3c58b08e21122097c12f07451ff6029815c8f431e843fe47d18f421f4205cc1db017145162038444a287101c22351418d4644d635583008fe3101c89a47ab8fe218443d58896a27f17d42fd8ba8a25b008c0ce47e9a25a1fa289ec4f322771e9c3f6513984ba1a9489bc6a90f0d44d63558446a2671aa412d5131842e0972897c3b703e1216e2f984f30c22216c896c8dd111544ae0aa814d005944a60a581530059449e156830483e317a40f851258bce1592891c4070895448620386ab0895441e0ea9106a23f085c355825ca23b0ed41fa511b8a4e15aa88cc83f0f7f23043df510583aa441288bc8dd10b5210642087cd91761f32457c8c1115d4456393873ea227178c26d5111919a20f2887c6ab04b5002e00580010cc61b6420b88af118220fa43ac8dd10e9217e3f0888c8f4f1e9c42f510da1a22232885c87511ba233a43ec89510f944263d28878a20f17ac882c3b503e5440e42188890ff51f962f587e4a20320f446688a2a1ff0ab418050fd8f52236287dc3b307dd43e61ba83eea1ef086410d83a2a1eb0ab416a50f38eba3e2a878d0e307c543be41887e191a61f82876c135040d43ae204840b0bbd43a628f8578a1cf0d8c7a650e582761cd42b341e5839e0792871d0d1106143861b58a5ea1bf05740f750dd83ae05fc10350db8cf610b286cc7f31133232c3ff48378f5620da3c9c793113218da407c8dd101d435e096802ca1ab075c10450d38a4e159a868c8d311a1433e41790cd91ba1fa23f7c8950fdd1f960ea80eb076e07ca3d4c7a90fc907c60ea815103e1432e325864303ae081c0c0817f0eb50fa60ea81f087cf0fa41c183e6a193073c1d481e4a18f07442fa83c103f5431636683a10bbd) (ReplayFast.packedGroup 6 0x116c730527b8d1248ce21d91b30a0d234e0388f0d228a234c787921111130a4c12f8f0d1c8a3c2c782811b1e0601a427482e10d2e48cc120844f10063c2493b924f1e26222478a870b1e3548ce12f82932419234e038914524663c3c0db88d2a4c312d48c848d39c8a3c2c27488d2a46701c4917d14523053f5622a844f1fa948367228f0b1e063c1403491c38d2e0b84404c809239146e633b842a91a739147888f0b00d21a2446951839e221154785516d819e00b289cd2b10d2e0b844044fd98c0243527e1c78d07ed3ede2f281ee9ccf13a42738e66909f03ec90682409013213c40482409f5f3ebc7e182691f6d3ebe13882831f5d3f4e352825891bb3f642278fd291a710ec4258865119b141c30485c091971f3400748c18d56112245fc69d089122ee037914281fb019c07e48a984de470a44fc3d52305227634591b8912b196494a48938d1e48ba444c68f24f5221e10b9138910b1014954488380ba4a0a440c061246518ce03586328b0f01b42c3487f80da4982434c3dd23d520e6106916c83fb07440fe4225841a089210fc20d043d088e106822283cf073c0f341e1839e07820f1c1cf03c5104e1fe8412882b0ff420a441b87fa106a0ffc1d103fd07ee0e881fa83f307440fc423f841e08fa21ec3ff08790906107824088730ffc21c443f87fe10fa057c839015d1f9e41c87e68fbb20e43ee481f912a207a42cc895112520b644a8858903720b440d47c3905a1f0a3dbc82d0f6d1e76444879c909b222442647c191121f0242bc8bf10ad214645f8850903b234c40e47b991a61ee2413c8dd104d208646e8820901722ec4054865918221923cdc8cd0f350aae46682aa8f7b23343de479191961e42362c8a90d8918de44f863690cf227431b45c991061722414c8850b91209e43f85c8903f221c2e4481d91021722292c8690a49202e4338524871b20a41c647b9904e0e3218ec81f06391e6e40e831c8557202c15540af8f7202ba007c79b001d1e663cc800e8f231e44007479d8f3a003a958c69700da13a421d51b583aa46d2957c6a30885498e0349262a3ff16948ff523b80da48ea1aac40706a94806203920084bb085c12e51e3842a478a8dfc217237d08863328220a39301b48e45175881245d28bfc5fb22fd463613e918c8f2f10143cb444580fe11128abc40522ad45c62029170a28f01fc8a3413983b204e215cc2190571096610b825884af085c12b44a9881212a20f6c1d503d907be0ea81ee83eb07540fa4235842a08d2119c215046508be10a822e846308541184255842e0952214c405085110be202842e8893101c224432584360c92299c40b0a6508b610a822c840b075c102420b83ae082a101c1d704054ab61d8876e885710142154427880a109a899c07d226522f635388bca2df01f48b7518587aa461288fc081223d45462029150a55701a40368e5aa553133c21552a7873a0e641a752a58a4e1662951c17700594a8607f802c85af17a40ae42d385a60e4c16b529f88de450a94ec07522450bd62e4838d05ea221a8dcc26d23714a6e03a92998d46450a927c677249d0be630085c085eb2254414425b851e01cc10b91bf0d4a0bd417c825aa52f01cc1479240901320b4404529585061aca949c4a509bd096e12d833386660e8a8dcc20f05c646e2948d1b70d6521e62e488790af144ce10b834b22654a3e91086b2a1bf17ac86f5241842e49028fbc6a723ed21b6469886ca51b43bc1ef528b8d520cf48a6528980fe44822afc0812241153e2af854e88330ff420c4243841e090a943c65d0d6548be107926305d648ba8e7c07d042e0d2c8e752858cea4452887c217221d487e107921e918f172443cc879118e220a887c33b221d4a0e3459232a50301ec891527f8cba49f634286b2a48b1c9c33d9244a4831aa492051d9a3b21eda905c1bb24d916568e080868b1f16542c7520580fe482a2a5c54b0bbd22f6203807f0b2e112245cc06b24091f262f38566888f1a74122c40700ea111a07ec2e10d2e083c1ff84ef24f622e445e88c1105a212c40187c9087e09140b980fca4f713bc93cc6c10de122b646688ac8f8b232c3e25277918222e293ac2c10cc612e492952738ffe0c4292ac1b924a949c6011810aa4df06f4936c047015149ae3788809105a22f2412c671104949a63c492678bfe18a291ac2c10972032a412c55924691f5e46e882507191ece3eb88bb0f65474e1e791d2a467083c1359232a4cb14f40a352638d1e13bc21d5261865648ea92fc4070d3a11ec223456d842e443a2b4c5690b9a15b2216c4050859497621d925b81f61f1c42551b58bd207ba3ffd1b50ffd49663c583f6a4af1a7c1499247890e491a3e9c8cb0fa518ce319862f0656090a927c40500a2493a92ac58d067e065a929c6c10db149460918174a4171a7420384772415485632386490059161e1ff832d242a48ec2c3884ca49f135c215524d89aa13242ef458f8b1e177a2aec4070d3611dc2ae43498c061e121a1c34306920e8a44dc8cd113618da925c21704b5492634e846d248f19c435f52458ac21d12921c02301d902461ec83a2811f023c0008090a4830cf412d523f87fa00dc20c515f8362457a91ac405246946ee3f087ea907b46ec41e415f83d2057a91ec20f0d2a0cb4121523580aa48d291dc20f0d2e090a8b7c69f22dd)) (q (ReplayFast.packedGroup 6 0x1aca76ec65f0d0a3b7493d527d8cbe49f2977c03125db017404552eb8512443a974c58b08d62302973c05708594b96018868525c7229c04552e18b0a15fc2ef47cd8f9a088a96fc4ab082d4b762348884a5b715643cb47c78d0a139c3e352d98ce211fc44252d780ae4b4246ec05511b922160288884a5ab106420b851f097e215c41452d3809e4b461468fd2a43f1a4490f52cf852e3f4a37ac08122b11bce37986350de94b3603f9148a59719ac20b44738d3a11ca174c66b05d14b26347803109ce46c2963c4a30d991f363e68146a58b19c424186bea5871a74236920ea583022c95fd1c104814af634f86730d7d11ce2399200a5731a7423b86bea56f1a7c35f52a18d56096294ac68f00c600c4273929508754a5e02e9263252b211c044528f80e602a2941c4550d652d8e25a8b62a4f700ec15e9192a4c301041115211891e012414c9210a4b701ac1958242a45f19f411952238b961672906c6392285470e13682e1168546de14c80491fa5460e3398230a2734a648a4871aa2331aac94f5101908a1e8411142c9859208b286dcedd10713f4e33982329e2b19fc1194f1187320b52787c67f04613b86024822c9dbf197c76ed14f11461aca3fcc07524bd1f363e687f89db717ac1f448b98d1622e2271c68b04e6090226ec4dd0b9e138a404c69700da0b8c27388089db30bec35291309d8b04b495091da9c8b0bec7e94555a20223322a5c5550a9500160028e449cfb0dc41f741df807a12d40ef4e658c1e207444641df8a06218c43091112332077a731c06924c60b9492d4e3d864214a2425c2b50ca9001673180051e1a38f44258e6509d201a422692971e321a4c21d884922223c443ae8f0f1e2e12140e08f090cba49ec30485bd0a6a156c20c80411cf9212e71e80691e1a13a473180051cca3c1c039844d1e221a243b08f0f08763c6478d84851096466435487751e1249dc4508f150cba1acc37a825f05b20962735d22324c515862b0842e9cd30f341fa4e639c8a3c0c0028e631ccb123c7874e63800a113471e8f0d1e0a28d41368f109cbf38344664e5b8cc602ac01e82c10196446420b4e3d9c7a0012720c4b3232138f678784791e1530ee3f090c8983f0e4c0f94b698cee10ba432c83f10ca140a594c6a3224528d60339138917346dc95447c7a51e10ea317c3db09d7181c86a40f98bc61362002ce4509d601cc76d87c71e1a001476d80f909d622e403988c10c5e3c2a466c03d24c122e6770807311823b74344806909d210ec4258865119a3b7a275ce4509d63b6c00280f91d8a18be78684e90c5e2a02444c667083113ae27587c51e1518be61d816b02ce307c3178b2889d713ac72247998ab210b2275cf0d000a03e446988891db622e48cb84eb0c5e1e6245cc8d301f23c3495e825f2419222676e84e91db11e6651a8b6902ce2baa275ca3516d205ac5ad435585c2090207ccedb1e1a13ac1aa8e5b00e6230407c929500960a4c0544355800a13ac7208f0f1db63c3403583550f8a398c07c86970ce23b8c25587991faa17049238e6b0c121a642b98e67087e46cc2824799800a13ac7208f0d1db63c3c1aa87c501f2209471e8e630d2e097c14d8e5f034622e42198a6286ab4a54732928306aa485c735875d1cd113ae76d84eb0f3201cc3e3c2930152011408d479989d601cc78688c1230503ee3cc80fa89d73b6c44484eb11a63c3c0028f0d0b82182486d87c71e06046c7868e8d1e0a491c92786991e2603f478a4ee380963b5e338842a8f8f13a43e38ed7009619c4923869708561a642558ee30a0a0bac43088b50de9436e4698f0a9113234c44484ea9fbb17543144fdba3063c327eac69b0d7d3b6e72288d31db63c3478584e917f13f461da83e89f970f341014ed99dae019c76e8ee11db209b48e14edb9e1a3b6c72288d3000a3c3478781c109d6495c7628f0b1e0e3c0c274832b17c60d4c34d80a3248d3f2618f81389f5f3ebc7e58fb104da3ef27d9c5eb03dd3b6e4698e8d9e16113c78447c79dba113c76d47998f8e1e62730c5651cbb176426d4e258c0e0812706c865107d340630082049873048c01c80ab0f2923762b090da91a701d48a247c580ea22fa317c3d3040513ae786922f00ea460a272c4a501710be668185de85eb0e741ab42e9896a105a0efc4170c5e10ea002c005257e01c44698015033206541e981df008a012c7868e4509d230e2002c00500e222fc78541df80e2001445f88d30096005478688dd036e06540cc83d305f2435207cce63089e3982002c8d3008a012c017801500e23c3495c8fd5256e4afc0ca819925820014899833b01f239947318e0d1cc2397c3449261222239744518283250d03e62748fdb1fba1d847e4400583ee011c022804b005e3c3472284e909ca13ac7ed8d011c4a3f447468fb301560ff4930820f00ce20ec41f87910f8a1efc0938125000a03e40ef82e705d20bd2960d2bf00e2234c00a8199032a0f4c786804b008a3f5461ccf0d21aa172c2ea84db18723c2425a8e10a57f026c46952bd89d23c2a7eac0711fa94aee4519286a573027446952b780e24512880d101250d46de8db92869fab45147ea8fdb08b63f42919c68909d248ca95ad2870cba01044519111083148be9178f0ca5670e4c1f452b18d1210ea954c06705c21a2c12052959cca115473152839cca) (ReplayFast.packedGroup 6 0xaf44a986490bba1744206932f09c21fcc4bf8899096a358c6538d572286452c918c0a70541329e0ed81d70d2e01b46534d75872a0e8416a8d3d1a3e321c0ed81d7080a101c6a48d57007a1a5c0368d771a120af43358261232635d43f94d778c7e08d26bac899194f0d541209231194d34f62ee81d90ba2076c10b802d080a18fc2709425190e50bc684823105120a3469e8d6d0ec235dc3ba8d74a85f10146a4803d057a260425a8d63285650b63868d6ca84f10146a4866b057a00f42038d5712aa0a4c6328453284d50ae2038d57080a35242288279107225ec4aa87fb014e1ed4632942980c6022aa12c5d10bba10142708407283a0afc3328981284a31f463f804328523214344845121b709e486d54298ba2177420284e1057e2604a128c7d09661c346405425880a12e425b94251a85509e0319322a84b10143878d4ea83b18fc2038405284a0b044c084b9096e350c67f8d4104620a2c1468c5d1a8e1164a0e542583b2075463e8c7f18ea198c118825f05120a2c1468c7b189a321401b845f00c61a2435988a3114a44443da8419011a14d40cf81a702b231baa0fc39507420b5464386af18f2322438d941f284732246438659072a0e8416a8c7903b20e6c0ed8c7706020b8c4b582bf18ea08548ae802d18fa101c63f806d08a222724b5c1d903b625ac4b4802ca83f19640ec81db042e00b42028c7d256a507ca10c2bf18e94ad610b81d903b64ad412f8285189a0124016863f04614ad60ed81d922ba31f434282170cfa00b4203863f18fe08c4228828b0d663134452803700c61ed4045467d83b607648ae8c7d0092014c6268c6f08be4ad4359853d114a322c3da867d011e069c63d8289045d507e2038c7f08a2507628d897aa837059c0fc5419818a079aa0bc24706e60a8aa0ac6bd05420854016822b0ca9504e36d86df0ca9504620584070b35503e33b86750ac520ce87887709047208c419540d8432085c17f540b8316063c01654098b3e168c29385c2a80f149c2d38564a80b0acc1825403880a102426c540187a618140c882068e8b191431c8744a7ff1264249869d22454ff61e9817f04054fee302818104094fe63d3887aa7ef18140c08206a7eb0f4c0c68202a7e7217c30753dd83fa42263f4860ea0db16a49ee4defa0da37bc2299088a7e3091c18153ef8c72190c373871aa7db025408e42c5874e0c2c162538787260e3c1249386a7d7028c08f53e98a2a1372183c67d04690c0e183839906054f9e0a891b4a6c74d8c8be53e586120b1615382c4a7c71e249f0c6ff27b54f7e016864f09514f760a88564a54f091c9538300a7b70f643c253d981c207ba9ebc10f06094f561b89258a7a71aa412b452f8a5e04e29e8c78b269943e61e590f8a72717941da83e9079e1e342ff939307e54f3e03c82548c4f17fc31353cd8c06056a933c8c525591fbe3c6926685e31fbc17853cb80fa09529e4c679045d1fbe3f7881085db08e417653c7876a474a9e2c5110bc649a29a5c5e126954f0e25f85c50c154f061238300a20f038488353bf8dae1dca9dec49b097d4eee2fe8628a77317949d653b78bc24eb29dac25123b94ece3ce8636a7631d443ab93af8dc21b7432a53ad8a3a49a273ec3c91cf94eae46d935aa7530f3c1f753a7876e037c0f68149029e024c05191cb26f94e8e06d93a2a74b0ab41ec8304a747034401653a18baa137a9cfc4a509be136c9cec6770859207e40f88d8a7031cf49c0539b87c24e668718770a72f176426f539581c6047a9c9c1bf0c4d4e4633d842aa71f1a9412b538d8dfe0f64180807906094dfe1db937ea717147408f53898a5604e29c3c10505fd4e1641b88c8a707147442e5381a1a21dba9bfc5e526794df606f81ed05aa0b3c0a7937883ff17ec07b81fea6f70b3c9bcc67904654dde3c5937587660fd29b9c5270b354dc606f81eca6df1474315536d893613d29b5c07900594da639e8bfaa6cf01bc08553658766474a9b1c8d910b2182a9a3c11b023e0b3c0378295268d44ee89d84f4a6a70f5c9a953618d4e110a9afc5fb02e610cc89e81fea6bb1cf43b7535b8e7a4ab29acc86f0a7d4d5e1e583f48a9315242ef5355886615f27e8c5e51fa14d2e2fe934aa6a7041c7ec53518b664d3e2f08626a69b0dd41fb534b8b4a189a9a4c69f04ad4d1e02480a8a68b1a9c12253438cfa08ba9a0c8d50f4a1da299fc8d710ae12fa99ec0df03e54cee02a91b8a673014c1165337848e0bfa99ac673045d4cce2f281f2a66301fc8a2532f8cd649ea8edc1af23b54cb6339932b809208c23e2c47b0f894ca602e8086a64f069c93087f5011d435e03b90d6a64b1a5c1205323a37a49ea76cc23501d603223fec0791db1156e2ad87fca4e301dc938819ca64300d48de9300a63f1a2c98ec65f0d654c6e03d9298a633013c08f48898a7a2222414c7b5114a4a0a24fc061041e00dc3ca849f09ea1e9c4144e4580f23912988c65f006a4c4298bd14f0445135602884d508554b9e33f92e6a62b09dc3349313810e4c463fa8222a61f014c967530d8c0a43520afc04d02bd4c2e33f805704654c2603e833b24954c1e029922ea60b21dc2ba530380a210a23ccc46b0f314c0632f927aa5ff19fc02b842ea5fb02cc8ba52fb90620f8a97cc68908b200d497bc65f25c54bd615c83a2a5e700dc04652f18d12))) (q (q (ReplayFast.packedGroup 6 0x15763608c750cca00bc13b9193229e228c3f987d3041a005c00c8c65190a1a7c8988c8718fa0ff42ae87930e461aec32a455d8d1a1a3c6468c7f0aba320a643cc75041a005c00c86710caa1c8c4b787930d1a1d446464c658d0a1acc226845f08b231f463f8c8300aa4ba4460911f18de31c42b783271677017c0d0925093070e541d082d503b6075ca128b368fff31cc2e885dd120e012c270839507420b542228cef0d8250843ff89830cca08843fb88af102e49d436c942f1332044464e499985ca0c424c1c04b19fe242e25c809d16751ffe025825f0ffe33fc25c8b7705c6260c67c47ff84be012c13c82610ffe12e46a3867d1a291ffe33286c1005e1b6445987a1044911162228cee8cfb1a7c12c44458ba217740ed81d922ba13844838053009200bc1ca83a105aa1b043ff890b18fa31346378663088a31dc12c86830d3e3214142867c888b09ac222490b83b6075c160890b09722ddc4c1810b1a65260e2eb839b226e0962485c2c118ba242c68a82590d561a7c6a08d4700c6116432c828525c9242e171826b166d1ffe029804903b607648ae825f12160b044b58c5d196a260c68a82e30d22018418887ff0481260e12f81db03b24574144828d1a72351c0d38685130622548ec808e93070e6c1cf844d08b211846a08d431a8a447c46086ab228e16241a8496b858212e45c2490b84be1b04029804903b607648ae802f18fa31346378663088a31dc1468c850d0a19f2222c1db03ae0b8c34880610482200c40392770f6a1bc4641810b18da13bc99484ed18fe0684640844518e1241e1ca83a105aa17740ec839b0ba2076c4c18907042a08748ae8d3d285200b4270840712d6242c160941d191231f463f8c7728460c041718c8505321af462684531331242e20385d10bba13841d081d50736321c6b98d491aae31941808d1f05c62674062890a98cb1a3c01e825f05160a346328d6d08a6018c62cc08b23b24a1a4b5cced072a0e8416a85d10bba076c0ec890722ba138410a802d285208744c1839b283a0c04a16490793060e541d082d503b20e6c0ed8c59282a50844bf896b060a0c0410b802d080a241ca178d09283e321438b8c8e9a13101425c8cde920f50840ea8907080a321c6848d49018612d4a158d631ada0444a13827718c925aea1081d903b625aca1b942d1ae63424171803b1a3e085c0168647285609646b6825f284d50b64b581db03ae042c0ec81db1a66085c0168405285950de4b581db03ae3224a12c2e5021631b2a10d4252842321aa0acc5913060e541d082d50bba07641cd85d103b61384202802d042e0c046538d3312d65094a0a8c86a84b0af41608d089a6734cc17282e11a4134ce2ee85d70ba2176c64c82e322a5329e0ed81d7021531664c1839507420b542ee81d9073617440ed81d71a6631e469a8cfb18b20b0c2708405005a085c1808d1312d60bac0858c9a93070e541d082d50bba07642e881db03ae329c6998c79285233ec1618c5909be1384202802d042e19244968d13286e097ca1282211a561fcc34b806d1132090416c810b130603dc64d5437842e344c4a982670e1a34c262cccfb058607640ed897f096e12e46968d29080a00b410b86411a2610ac240847f18b20a841328952a85331e4699839507420b542ee81d90ba2076c10a915d1a7a00b42708d2904be101c25c8663007a34aca1b89e5082e029c4228c590f6e50a2a1bc45108a634c414c8c58a86334541708c9ca82b31dc6368c7505c20afc4b54d3d83b2076ca184cab84be31dc130826d18ea460c6424ca7994e0e541d082d51a7a17740ec85d103b632ac15f82c118ea08548ae802d09c231f4203863f18fe08c412f9415285e320422789e5286b029ca19c6bd09295056160840718fe076c0ec82bf18ea457463e85d10bba138463b83a10736505417f8c6d05c21b5c4ce541580da1a5c0888c4d006e114c960c1db03ae042c16c92c09aef47040454cab994e0e541d082d51a7a17740ec85d103b632ac270941512fe50bc6bb811104be315ca18c231042a18fc0164d77872a0e8416a8d3d194e32ac2e885dd09c250544bf942f03b2076c4c29431042a35dc016543183b2076ca19802d28622552a19c95328631c34150498187820f8a4bfc1d903b625fc4c0802ca85f50bc25b84b318f950be64084b91a8526160ec81db02225034a18802d130a2604a17897aa863260c4bf8979285f13ec6725415874207641cd81db03ae0bfc4b5942d005a260c496941512fd50b60eb8985130224c4a0ac0f7193a12e4636540d83b2076ca06802d014e2552a06c0a712a532ae1ca83a105aa34f40ec81db080a45740168cab2296254c05389530c9e192432981d903b650528a5cd75090e315e8a5826104ee315a8a5ccf904d631526bacd7504f209b467c4d759a0e098468e4cab872a0e8416a81db03b2101401686411a7a17742e8842b09be35d4655827904c21c3468e4d7583b607648ae8cd49957076c0ec8405005a254c0eb892d130645741cd870d05420444a06896b0e1e03dc6554ca7872a0e8416a8d3d0bba07642e881db190e347c6ba802d042a19043248d09057a09844a9914b1a9250946ab942f0856137c6538801229e4c04a16542f8c9e192432981d903b6029ca0a5425a28611bc23682a0a2970e541d082d51a3e08546848261190e) (ReplayFast.packedGroup 6 0xa148e28d4b1ab21a2489b51c583b607648ae82850d0a337c89bc031250e22943da91218116018c67150c599d2002c3848cd908e2075c1d0839b03b6450c3558301021634cc5d94e638016047c72dc71518d535ce036889c9adb13bc7314d6380d249726afc2792601355e2c4928a9a93018c21e4d1f8d8e4712687c26719f5342633b8c68997b07640eb858b0329323e12f827f046633ea63dc67708fa31a6266842a98c7116c2aa4c5b8bae0e6c38887050f09315e0ec81db2429314632186e697471c4c0054ab18ce2120c95b496b8fea021a005ccd9001633b2483c471253114e602f81a1010d031e05580ca80170e541d082d5120e002c0638c530a72012c66f85d10bba012c270896a9033338c2288cea8a7300bc2ee85d1189a012c02484e118fa508463a85391032321229cc66304f220e43fd914f1086228c7208c811906122c94c8c7f08a24bc2063cc730016241c017839507420b5429c89831562018c0638b85194a329c16c82fb1a3a09ac34b824125822004229914f1a8e088402b8d06970b018c32c828508b2229e34492e2818f018c1ff82c1005e02ac4538b851a8e015c02a8d07197a083413b82210fe61fdc3fd87910f7e1ed4063813d010d2e162298312914f196414284590d12229c9774ab1805e2ac41608d55050a2e143d78801102a0c4416c8ba300aa32dc6538c9f25524ca468b81a1034e1a948988ccb067634ea5d1c5dd0ba213846a084b908be146c5ce4b858cb217740ec85d70ba2176c0ed9111229e088417c915d1a8212e422f841695631a8c28d91429307020c08f45398582002c483802f072a0e8416a85dd03aa174429c820d0cca09dc93d87f30ff61ed44c184df15620ffc0319323010e114c22b8d4300aa32e45558b85017e04f43c84ab1810600bc558844d02324c6c3858d5e956309dc332927b0ff61ed43fb87bf05824c8c9778009019612dca178ca11aa211b498d49838e1a002a29cc00b05820e541d082d50bba07642e881db0a724574270881990322e124bec417103720f404548198e1a50ba29cc70b1a2111160ed81d705f6042a189c4b91cb5002e1ca83a105aa002c12f853904ee0a1422283131a164cd46b7444598ea4cd464243138ba2177448385d70bb643141d0839b088a0c04005825f0a7209dc142828110321384182802f002e00641ca82d5103633ac18984b9285e11cc6a043138bae176c1898cff1a72350433992eb2482448495c859c86270b040eb8af703aa2ac40e6866324ea22c418988b29037206c6a3866324ea12e4229890b9162210c20b481b8d1e0ffc16086c10d3e206c67e8d390ce6198c93a84b90caa22ac4be87230f25206e8b79241266a175c21885db0b4633fc6618d0f097215cc5d14819802e00641cf85db00ae015463a8d0719fa32c434f86712482157432a8733241e4b0c226847f1a064a5478645398016097c1d0839b088a0c042e885d70bba176c8628907002e00641ca82d5073e33bc40c8c4d058214e4206898304f209d46318c5b0d3e19c48b792410caa31446348733241e4b0c23f848318be166c630857309ce2e9a29cc819189a0b041ca83a105aa241c1cd8445060a33bc01785dd039a07542e881d709c231743319275097222c44598ab115ee0c4e3e088431036106c07782d901960c4c5d080ad07820ea42fd81fd0fd61f8440e853903c920661ca83a105aa241c1cd8445060a33bc2ee85d1009601242709421013e0444a178ba10e36452467284e719c5002e1d0844505b2241c1ca82d5001600bc4858c57189a012c0248c7d284231d4331881898cf453c40a4c5785820c4440a88ad229e49d411089839306015c0258c54930731740248cfe921717742e88c8918ce0b0402584e11216352a005c3a107361114180830505b2241c017800b2842260c3328819a3261ec63fb88170621002e1d0839b088a0c041828907072a0b542ee81d90ba2076c8ae84e100a6076c0ec915d05b200bc0eb800b18ae1ec463d82c10622205440c88ad0f6a49d40438cb5033e06840d38cc91a72321e19d920898f731f42298c8e8f63076c0ec915d01161ebc3d89111102e0c441608c7d18de198c44484171906322ca1792b5190a0a3434f8489241d315e644896b1a95002e0ed81d922ba002462b8c7b011e1ebc3d891110f7a205c0058c89246a352a005c05f00c6002c18882c118fa31fc33186ab082e320c8a3942e98f7017c03181db03b245740eb819f190e002c0ca819318f60cec65b81a71a7531ee02f800b25d631ec2c581a71975002e3608c710016332263dc6c118f634e4005c2c10972002a643c05f00c632fc6ac8cd1034e4bac69f4c5780c611346478c8718ae3562647c44d18ae31fa643c2c10622205445692751a82315e3559200930700bc2ee85d70ba2176ca108c751a16260c1888815103222b43da927519fe0154658855d011e021c226806318ad15760ec81d7033e069c0d08cfd19860cec0c94445888a157466a4c658bea4f7262bd20105f1260e34186ab0d3e340c68380630cb2116497147ffa3b2022a2aec7ff088a157412f8c5704ee09e412c869f18c515762ae844519de508411087f7102e26640ed81d7021632522aec7ff072a0e8416a8907088a33bca1085d10bae17742ed90c5005e31d4626866504ee464c3f988991306157463b8061243d)) (q (ReplayFast.packedGroup 6 0x27c0164955857a12d46838d0b1cbe328a45dc7f110c6336414988bb05764cb44aa499799020af47864985934231f245dc3a10736218c34f87f1052609641828217133e22ec4bfcce518e6338c6778cdf0013139c25a800892a7335413a8cda917711ec45d486390c6254c4c2495593c231ca4a9c86312a61fc44aa8ce312d711bc98d495599b21fc4672896b072a0e841678953190617742e884db12aa31cc66f8ceb08b62d8a4b4c5dd0bae17442ed8c7f057a0be2484ccd705c633ba431c953072a0e844b582cf19ca1fc466c800b12fe242469987051aea257c01d82bd12d2357c3fb87fb0f7e210c43188cd2861218e33b804b10c6029c21584ab018e327c0258c57253d25a665282e11a39257e67c82e1192d242666c897f07360e8417f8953072a25ac16787f103aa257c324896912120af40628d0313364a7c8ca495f99ca33644bf839b07420bfc4a9839512d60b3c3f881d903b6267c4cb8955089a00b44af8d75133a0af467f845b1a0d267604e8b3692bf17742eb85d10bb6257c8a4899c933f07640ed8405009600b24cbccd912fe0e6c1d082ff12a60e544b582cf0fe217740ec85d70ba2176c0ed84db12aa00b44cb8d75133e11ec4cec99d1a2d267e6ba85dd0bae17442ed91491746267613082f8932f027c04e8b4292ff0e6c1d082ff12a625ac67287f119b231fc63b8c6d18ea0984170840703b2076c4af8c57005a450c053895692bf17742e8804b09b6027c04e8b47168613ec5a2495392d633943f88cd9074207641cd81db12be318417f895318ee31b463a826109d20b845a3899f12f30274016495387360e8463082ff0bba257c1ca896b059e33943f88cd9001617444ce895309b632ac25a897912fe0af404f8b9c92ff33e49558c970d2e13a405582e124b925e60ec81db005a25fc68889ee92a70e6c1d082ff133a07640ed804b005a265c69987051aea254c05389791a22279a6a7c4e91929254e4a989611a230af42748c96932f265c053914b12ad26760ec81db089e32ac025802d133a1c146998969133e0af47334cab99fe327468a82bd09d20b845bc4c6192be0e541d0896b059e33943f88cd90bba17446398985190632ac26d8b6308aa113c6a34b639aea318404f809d16c6337a630cd7503b2076c630802c995735d40ec81db009600b44ce8c6198c2335415e940c98c325e44f0c2bd19a9267622a8d07057a25b24c2c3a1073631824afc395074225ac1678ce519b2002c2eb839b0ba2101400c895f18fa31dc63a8cab089e01b434b8043101232243828707190a4a1c45188a12222453c44c9199232220e412091c9061613f41fa862913c1257e4ce8395074225ac167800b0bba174420284db003233943f88cd90736329c18087051aea26144af89a1857a33fa4afc4b5089e2794053895e933b0e844b5800b0bba174420284db19ca33641cd82ff1a22267469987051aea268468e8d150d1211542aa49a18d2e0b8464e844f194a09b42aa499d933a268425a84e91939344663b8c6d09d20b844d0496b99ca076c0ec915d0bba174426d82150fe20124016895519b231cc0ed81d9042a0124016915d19be12d422789e5014e257c66b826d19d6123c6744955880e338a431c1d903b6254c4aa802c8a071c1c6b3421f92d6087a0efcd1118fd0026227803d0a06077c43180090f7a032a688c4e71911328e27385028fe31fc408f4c918116470490f4c838e0a002a2cac0610b2a487a5d1cd191a2a33e425a82bd17391fc63f88ba319d5319e34d878698c30c046534c5f806200dc63e4c5d8d1e46c262ad18f0195313e86c921e989b014c18347f180161fc43848c4c920f113494c8c4f08be11644834c4f98be114462e4c4d80161fc43638d11089a33641d081d9072a076c54f867722ba0b3c6338c4d18aa318415e803b04f24c0422a87f718be1efc98d8c4f018e12ac3734c679a221fc4226846108b2354498d8118953f2a7c22f84611a852a7e630845b18b91fc608f8d11089a336400583a1072a353c1678e5b08be11643f88c8318ea31f463f80350cee133499d8427226a31bc2ab8c6d1916017498a819f0342398a3f8cd5b19de44d41428c670fe2341454f8ca298cf33fc54f8c9c8fe344d41428c7b099a01543f88cb119222a7e15e930118ce26623f8c3a1073644d418282850d5e07546ae82bd192e0b943f880c517691fc63f88a9e9abb0a146ae914f1abe325c1728b729abb00c43d788150a7226641888c9325d234ca6adc031050a17742eb85d10bb60be46a08d591aa60af4980867718f6133402a84270fee1fec65b8557102e1ed46ad83110a721d7416c82e3199635748e78d169cb7396c0054d4f9a22002c72d81db03b24574005845f0e2a353a89ac3a10736076c0eb810b226a480294ac7af010d32a66548cbf19a2220c09181a11a4205d41939130a51735ac93f8d44a28f017402f8ca3228e324a483cd45120e3502928d1af1a911fc63f882a0a46b16a42245215997a3322904c33b054944de6a091c519fd43163db808e9a23344408f4edd8c961b9a731ccbd18e1344673190c500161c543848cd9050a17742eb85d10bb644dc9048d1105f23b746ac4d11850a4714688520998ea31fc8e2c06325f144de005870919b20a140ec81db22ba44dc63e8c8918fe00dc93f80630ffd44de0ed81d922ba) (ReplayFast.packedGroup 6 0x1f1c6a1499b8bba07542eb85d10bb6076c17c89ef1a81260e0ea81db1a9627bc685489383aa076c64e89ef192d18c62c38171000a33b40ea81db1a5634d43448631198600bc59e46319a56085c03c8631133646c2318c1d903b600bc01b802d080a34a22c3c171000a33b40ea81db0b0e018434586311a5634d44498c9b1306266c8d88b3d806e00d46948cfb13df135c16680ec9337043c5a3498380c2004401792c08c63161c0b88cef0d1601840028ced03aa076c171921f113a218c40188070c62197415d92770f6a1bc4045802f01da134426b899b1a85161e0b8800519da345c8e28cf9093f19e4166804f046905c60028ced0016004402d8c5713de01e44c18b3d02e231dc68b8d2100624b240458d190f6a22946478c7b1a3505c6002800b13de01e44c18ced18ae2cf4638807702e2317c018803318f231fc2c38c8918de35cc32d9245191505c6345800b00b600440028ced01161eb43da8899114a138c0b882e31a5646c45a38d2f18f64a1c69441718016016c002868b01161eb444c824323321ebc03b80ef0022020c67681cd1ab233446b583ff236210f42fb857102e2047c27c8c7b093e352a638c00b00b634c46428d1d1ade00c46484b3d8016004459e8c71198e3552638c45919a9161e6428c7118ee323422c8586930733b4384898299ab11846a8844d08be26746a04cd38cba105a667c69711012cf60058011167a333c22c8cc7998e115c6b04ccf889a355463f846108be35443848d5a998f11642298d6918f6351a661cb3d1a56326c6988d350d0a13bc8d84cc18e1233b2655c4691a11329e698845f1a51324e1758c9a991f3474690927f1a29315e005807b13df020c08a499d899a45424a9cd1905c23282002cced12a600124c2c7091a5900160028c5292a7316c12f8953050a09dc6838679073e002c008823292a7316c12f8d3104fe33ec33c839f00160044647439f809e0e7a3f8c10b022d15ce3ac8356873f19e41668230800b15cc66b8073000a097c66c800b073e254a2b9c00519b609a466c4005800a070467441df821a002a002c25f07420e6c2e885db000a077c037807300ea01c417f8cc5198e324c665826d04c20b846678cc30e0a4cb498783f919a232ac6568cd30ad613bc664853d17a5077e002825f03b2075c00580450152315c1cf8573198206540c9833f03bd15ce12f8cd52612330c6638279199d0e7e166898483bf175c2ed847b091e1662002c005008a097c3f84005994e26740b1825f072a0e6c1cf81df00de01cc03a8cd50cda15cc002848f1faa0d5c38883f506fd00160b185d70bb6166c68d8261000915ce382866d00ea01cc0378573012e3f520efcca7133a058c12f85d70bb602a40ef810d13de335423d848f0b36346c00282611a5d27be62b816304be0e840ec85d70736176c0ed8217248209640168305080e168c0028cd904f21c1467545738bae058c2ed85a307360e8417f8d2d193634ac6898d351a6e27bc175857317a933566ba8d311a1e344a653c99d04be19e465382309957121c3718ee2994f0b34005809707420e549a3499d8226002c039871313391f3633487cc994b0a5c95c423f84d60b840d2832b2652470411f4ca3a1b2464a641c1d903b6085c040802c98fb19ac0218c75a37a464a639c673257131b614381a5011d31a6132808a909f0bac34884ed109d31862db85ad0885316613284610d164bda5d1cc5722852e8603d8ca6973b00440854b659c1a105a4bcc0790215242654f8c591a851fc63f8897912112d8e1d88770968f34b42738d2a968b45fc4cbd0cf07c52426005806f023e0e841cd800b00f20c040378c5300f61c4c4cb8b450a362d0c4848cd8968b002c0088ceb08be11646a08c7b1aa52cf669884591a551fc63f8811a966f117c6a24aeb96ca2d0c07b8aea93df13b42748d5893c3020495049a18736175c3c2499f88aa48ca4ceccd919d609b466b4997932e344c1428d1c932f09ac1398d3092f31c1c67b48cb8f62357a44ad1d9112922ee22b92c890c70b8c939921e9033232c0a344af895e209a3d0c0430cd61e84997400b8016077c3f8c71519ed155633b804b090231a2281c81919bd077e2aa81df0a06002a2aac7f110c6085c4cf8cd903b2076c63988bb04be0a4c1458555080e25e22aac5551a8e341c6aa84b5007a0af43359193089e1e8688184168aab17742eb85d10bb625544cb88cd0aaa211434487a11abe0be24cbcd4119fe1a244bfcedf1abd255622a845b1a8122ee43181df1c8a046a0efc5dd0fe2218c2e88217133e136c0ef839507420a2c167800b013a265a0efcce519b21fc443188bb12aa085c4cf81d903b6077c024802d080e25fa0efccd90fe2218c45d89550bba174410b899f09b6002c1d08395059e265c0ef86ab013e450a0efc5dd0ba2136c0ef8ba1167a267425a8c7504f232124cecd4704f233fa0efc1df133612d404f8b9d089e116c6aa499b9a82139c6a5499783b2076c016863f0c9a1b9a4aac2bb130a25544cb4985809234f24aac217133e26144aa845b190a0af46834955842e267c4c281d90bae176c0ed895512d2101c355802d005e266c15e8d071a161a142aa828319fa443c9209123228611e42ce499b98ea3214644866b04f249fc98b88a292ab267c4c281d903b610c44aa8c75190a077c13c896316ca)))) (q (q (q (ReplayFast.packedGroup 6 0x353c4b0896300591f4e4a98d2c8d0f00140ec81db042e18c4039848b0016011401680a703be258c6728d4f19c518c60178c528bb7010c33591928b0f316c676455d83b2076c4ab895900591346146839e805f33b462d802e888b07340d392130ff50c562738c5c860f19ac99341cd8cd649820b8d0c5108900be041800519da05c40e6844d249e329c675845908c2117c54f8b3713de35041838011005e01340278907196a33fc89a865f193a0174989819f03424852183c407000a33b40ea81db190603b468a810f05760b343458c9d19fe220401a90d9107107360e68cea85f3444496f80ec839b05c467681d503b607341838315005e00dc01a89ef05f203b42ed8b3c862b0c1c0e6817119da0c5422284d10c6233b42038c8300a21c246a144d182e2073418a8407000a13446418051009a013c4c144d182e207341838315088a001467681d903b613448ae85db1e1a35946968d190cbe161a268cd150aba0184268808a8bb719dc96e44d19a5234cc2ed444599da27bc00281d503b6004402d808100f603b434382cd195633fc988808a862b0c1c0e68171000a33b40ea81db081a111418a801100b601ec34384d10e1203b415d82cd011631f467d895f0bb51a1e69686871a310c56222830719da0c54318c7091a32018431880050d1633049608687994235dc4414631930a33b218ac4450cba103418381cd080e05c4041800507420e6c18083151a2634b469a80610c62013c1508d2f08e244d46498b428c6333b4268800503b207540ed802d01da085415d8c7d19f50c562ae8d33062a017404585db8f5a1ed444c88a509c6323a18acc99062a161e030889c8abb020c0778315021e1a1468c80611211111600281cd080e320c0b8804d009e19742ae8081060e020c31887af0f5a453c44c87d30b0e1114660811c8b0f101c641804f0cba013404183a10736176c18289e1223e0a9419d8587044633ea2c3c6ab0b0e0204206927f2516359465484710ade23022edc0ef0bb518c62038c83009a013c32e855d0d560204045805d0b0e11142edd27f0629161e02e914719410c562ee85d70ba2176c8a9810f1ac90c1e0e68171000a18c4183801100a20134027858719b2224c22289830cba157493f92871a1632fc34393271af634fc19e91d105b2266c41f8845102e1edc18a808f07ba067c1bd499ba4fe22246bc8d572515157600888a3114a453c3da808b011e017c0cf855d195a32f465d455d844615724c1c1d719fe32d432f8d4b0d0a1acc45188a5229e1ed48c6808f0a7234e40cf8c871991224e27c8829810604722c3c307002218c40e680050b0e022c047806100be067c6628cbd1a35161e0b88307009e013402880170c62073400287b5114a161c414806118b120a63da88a50f5e4444203800519da34546478cb30d8e1a8c44492871a461a1c33a8d250e4e19522c3ccff19f2197434586b2860f18c40e6840702e2001467681d903b6320c18384ab09ae20a44c1808b0f5e1eb488888990b0e464467f8d15042a220c016807b1125260e0ec81db00b60184016821519f120a60b88631060e07342038c83000a20a467684d7095600143d787b5222222948c8931f1a290c1e0e68407190618c40b8800503aa076c07682bb060e20e43fd87b51053022c0308cd6860f33b40ed81d501da0b342038c83000a33ec67c80610d16022c3d687b51132229444184e3250e0c1a318c1cd02e233b40ea81db005e00dc01a82f909ae493c076846b059a3412183c89305b22e8217cccff0cf20b3411a41cd82e2020c6768307039a00bc01b803500660be427c863109ae337a318c1d503b603b41668cff196219dc927842f0ab2125a17ccced03aa076c4f780ed059a3c3467f8c7b1a0907360e68631000a33b417c806301161ebc88888290956334c4f74829800a018c04587af229e33b40ea81db01da0aec16688390e123c3217cc00519da07540ed8d5109a2043c0768c9f05760b3402e8d0301161fd441c41cd8c6200140e687af2241073605d800519da17740ea85d70ba2176c0ed9111229e20a466f9191095603b415d82cd1072073417c482989f2020c0028ced0bba07542eb85d10bb6076c33b84d7249e10bc07684970aae0aec166883905f2343403186890cb620a40454631809e013402880bb000a075c31887af0116023c031806100be067c6a08cb71a06345c665865d264e321c69d4631800a44dc8a79111000a19740e682231a05073600281cd00c61a2404591b10f5a1ed48cc88a518ae10f22c3c4ab09a2135c69691911a510c1e0b8800503b207540eb8587042e18c418389831ab21a144cd927f0cba228c45291110f6a1064045808f0a6a016c02f819f1996064c19d8d3b034e48b465b499b800a33b40ec81db1a821014028802d1336016c97b49838176001467681cd03aa076c03186892362022c3d787ad0f6a44448a79199114a10f45a38c5f18ae352c4c184d710720aec0764c578bee1a2432e928318ae105a62fc5f70d1202ec00281cd00a2013c6a58d0b0cba4b2c9418c5789364b525a3c00519da13bc273927f238a2d1c028804f226d2d1e4f781d503b6224c076810f167b0b3478649ef89a2135c6a14307842e001467681d903aa076c000802f000600dc01a8983133635b44498079005a101489b82cd060e03b46a684d10cb6) (ReplayFast.packedGroup 6 0x1e043018e678d521d6a731c07d0605397e10c82170601396e30187869c93092c181418d831a06240164de19bc201f417f4de1860a0bfc6bdc6a5249535e62f3915a9aef0e9c1f24d758fb606a26b7c9fd140200b26b6c8cf26b90ae614f82a500e644c211ec2b9074508ee11e823b276535ae03b81929a0b0f0c6824d698c0a082a2e3c5f7222e21d427a85c70af1359e87183e49acb0dac6c74d61a1c64ab26aec4b318ad356e0a18d349ab318140c8820a9aaf1d3428f81730af134be11c8d2e9aab09f47f94d3f8fce34fa36dc6f70db5354e2e585649aa3181c8754c678d32319a51cd0ef07c50d8e51c836316c1353e1d48d4d828607926a5c183276929c66e48ff704ca3f1a1b1c36306da29c267ec23906c633f26a3c281050a09ac7fe4d4588a237826a1cdbb1b9209b47004d418fb606aa687c3b11a1d34c605d8d309a7f236c3b94d3d840e01dc86a4d3b9e3a39241758f3e8d6f1adc32a4d3984720d8c7f64d259a4a36ea69bc6a900f2096234dc69b0f0134d61d881e50fce4eaa699cd3304f609bc7814d339b16098c6c44d318f523162697c36319fd34b69c793d30f0134ae039924a9a5312dc3b84d259b56099c7004b5f877a0d741f14a3994720d9c1ae8b5e947329c41ad8a3889d7181c1ed84ea9a470eac3b74d218eb21e1a36dc6db258d1c0e38191729a3b1b8c1694d1b9fda4d2480f4d198dee329a68bc5b90395345615683d90dfe134c66486a921fd344e37f91889a23094c87f4d0f8ee243f462c4d0d8b964e82685c17d2545330e1d58cc307c933360758ccc9a1305dc9c44d078b52149c8fc4d0586321f5a681c3c703f933ee1d88cfb03c933fe73893cf1fd933f672593cf1e3d33ee87e92ac99f3181c86e4cef8bda177a675c5fb2301336e20e84dc99b3433c0fe4cd7877e0f045824887a816081a275c88700f213aa66ac16b035133461ce83930742212a516ca8b02e628b2612c20721da066258dca71184a059c58d44d98bce107426c856285e345fc1e382f0999b17ac0fa4c9f8eae327a665ccab0022012c891849699930c0466083048573128c25282b8909743dc42583a2998f0f041de8b1a998b013c8c14cbd877e32f2661c83121a22202660c079249532fe87783e6997b0ef45e14cbb8c7a18e43ad4cb9915e1fda65bc07d110d32d64cb918087bf433c1ef4cb380a210ba658c023033132b639f8faa9957126494e8490995301cc12a4ca7816a0ae2650c60707b61e1a64fc7510ca925a62f48968993b174c3c34c9b877a43c264cd2ad192f04ec39a8568992b1bfc35e871a992717e40fe4c91878207f2647c3b701d60b52380c701258d323637f8718858b2034162489b82e617e40fd44d98bb2136239cc73911351be637c86fd0ca9322e1e2935e991309dc9914c87809a3b624cdc03f26291a864cd86a08b2b09ac2ca484f80ce213a11fc061047d20ce1d58832990b10249ef4c8384f24c823e3c4550f8d320634492829173116c45c48a980c222a263fc01321bd31e62f890e898ef19a41114c718a4e41b2637c10527d9317e27e93bc98bb17e4a0d4539806614e2405c27f23890ba601d82e886ab019c1aa45258806202a18ec4030a49074e109831c815f074c057479b84261e6a155c2110555316e1d6941898b30ec40f34c5780864b2a629c06d264922260208888987301c48ed4ba3875e4efa5d0c3b726791e6602a87988593013c1644b4780fe4ba25a1c26d25512cf620391f6966f0f347ec4aeb89de1a3c1729278953f0ed40f845618cf615824f7c0571e1d27ae2438ee29183020446049e780ae478a350c607231248dc86e86a10eb5266e1e693f6930b4a34a0c4983a2a2493c167496987d207cc058912a92c7050c4b0c3b103c9257e12391dc92b317fc74145118bc61444311415b8f16056a4abc0e127cd25562f8860e92a70e641c782d0903302ac01c8818921317e40b381fa920f1e3c314489387a24cda441c301060a02c49b5488187564d723e9c399071e1b8c16a468780f24742318c5eb03e5134e1ec86ff0f01131e2fd87830efe0eec374913b03f90cc626384d30bbd0cbe1988387065d097612e820682bf01340f4924302bd138e03084e28ac301542b045878902012c0544447890e111a2aec0430cd610621cdc01122850906912914283bf4a44120405b80ee042a002c00519d100be33580430d0d0016318800500ea11e43e98ba2800b00bc62988810aba33b43e98587000a002c927805b19c633941cd84e903be32521cdc1d903b6279c4f5802c80b725546a884511a8500162c387d3110215740028ced07420e6c0eb807300de0bfc449805b1a2e354464f92a905c2200c441881712aa0c4433b924f057608d44b4405b80de3254002855d1102161c449839b00e60e8403782ff00e2016c0eb888307fe0014676845108aa350c68c8ccd0cee469c927820f255215646408801187232e2449c39b00e60e8403782ff03ae34ac6968c9b08aa220e04a8aea8b0f22042ae858719da0e841cd85550226002c039806f05fe224c4418cd8912701bc64a488380e6140c66b8095238522062c38cea8fa70044022800a8d0f4404444455d805e314c343844d0b0e0014242848b0fa615746aa8d2b1a2e350408688b9193d1f4e04b800a8abb00141d081d90736076c02280a7021a025c17f855d0fa6)) (q (ReplayFast.packedGroup 6 0x18962f08624a8f3197c13c8c8091531a5c22b88a8a8ef0afc13a9192a1e30ec48788b62a3b309cc34591d8a8eb070405441df84e601840ef52bf84d6018495f9446a56301a427492b0a8c700f4a315473893621e2a38c0630066069c046546f80a608caa36c0371c8110e64238438a8d7197422f923ea8d31d747d051d98d664764a2354678aae11ac97354658062022aa31c4b9082d4bce22f92f2a8c3162c9984b658966198c5b28508a8bf1a5c130835521b2176aa2ec2bf2325389e15f8e26a8b719ec869425d86760972a2cc3b503d9515e34c86a50541000622784b30cc610ec0008416a8ab1a7435f4e5d8bce39742b541df8d16077a8bdc3c10bea45ea6e2c3d11b89514e1af9134a8a318041e68206883300dc3318418844b00fc33482248feb0afc13b87f4a89b513484a544f86aa031c3df8802a897512c84a544d9bfa114c83e544ba0fa113c852544981c21372a22c031288931a601a8c68a88f0184a22c26b0115471e34b91c6921712e401e890b24e9510e7838f1f04ca363aa20c5e10ac550fe2ec85cf0ac550f62e98622a87701cc12c50c5803a4312443c3cd110d50e60b283c51fe5434e2f085a521a550de305876ba21a4ab2256c8c51a450e1639e851f0be2182c445888d10da434429f876f0ed60e142568826a8630f8c8bb8612a85f0f643c0542d8d3a110aa15c0f7227539a603c867c9aaf17e46ab499f80d2267a45cc26d117131fe0ea8c7e92bf0dcc4af4d0982963422380c2b50e0131de01f8c768a630ecc7344323864614c272fc3a1000a1b3c1ca82d49107397c441537d876e4df2762c0771d8926161d68984a83b0ea4a0e54298b165062a13cdd708b637daa12c3af0edd508e1d681e6955f45f4557542180360044076541f98b62e3aa0eca3903cd3fc66e082651fe14ed633893b492471cf449150fda1fa45f2a0dc3c11211467e1e0919ea83301fc22447e98fd21842a0ac051085532ce26b8cb2856f0adc366540fa6d64e82a06c3a922f54e866eb93a11bed4fb62ec85cf0acd4f7e1d681e49b63098413b8db0a75708549d553cf8b6a125a9e4d11f05454efe6c68f3b04e63c729dec45f20d536d6028856884e336d413853b580a210b29d9c3a903cd4dae9b5907508a642429d5c21905a14e862288de2a6d7116422f9062a6bf4b9c26e4fb58d9e00122d0c6750b421b9a76ec671085937368678d769b6b351c6da826d050636ba6dacd471b6a09a46e64db38c7a3b726d2cfb51b6609846d24fb584ee09ac7da53478756260299ec1631fe54c4635491cf04b91eae10a931083f317d43d581f8a66f3b8c65d86e6a65b2bd462d8a96a6572bec36b8b2ca64f0374016532587aa0d32991c6410c9e1b9a990c6792655314631c8c50a63f065c09c53178bea42240fc4553a81e1b9a2a4c5530a914c5633b871a917b32841ed88bd040d46360bc918ca62722045e65311842e0a724a1d087213a11646f64941928214044a151c58cee109a659c677196544561ea875123891fa63f481fa9fe717d484481fa99b30f0466c4dc5993e1e1a6d6ccbb22290a1e2c6820684e309c47f68ff3050e36b2138d3111b8a09c46de531184e609bc80f53098c8a14ca980c1810b5e166a97cc6731fa94bde1318f04a5e3031469fc73d1a7d4bbe03a811c9e570b941708f2a9acf0eac6b38d228c6303843184fc191020eac8784e299c520b0c7e052e98bea0f04972c6110fd207f296fc5f525bb0f049ee52d590b2184a965c3bd0dae20ca964c5f10ae932c600d8cb0a2171944323875a98f3442c63c52c78bd22e82877cc5b21de35da961c0a302394b061e79374a56b27bc9e491ef09b94aae1b883f6a3c70ec43f090d118b21dc405d91e2a5530da481352a3a3de4ce40f652a182a207d258dc24f054528b65168b1aa53b10ac2b44c718bd231c2222c03708891fd604687f523253c0e1a283a2945b3c0c5165103a2062d5a948c0e5251b053c0f65279867e0dea1a2c34524f14a2e0da8206a34b43ac8d25283845e465a93cc13324ef1cbc192522f84aa32a403e81c2a1c717ac0a7922e92bf05e44af48d1a1c62342939c51f103d221e3028886999b0edc666526184e63fda92ec4b70ee549163029218a4871cf4608523385d63fda917c0e703dd48b61d58770a42b0ed47344c8f8dc6323a909c013004605721f9c3c906de0fca411d13510460cba8fcc22905a51ade35d86b6a3ef1d343b251e38d9e0b4a8edc72b0e811b9611486e505a547463ac921a9ab335645fa51c586420d3a8e1c70905a546f612383d121fd14c62988732a31b14c409c438b8d9e1cd43b9429f842a085c14f431987160c648c640e9844e03a416941a982ce06a28d3c6ff060146562868d758d7a1c82690c3d51a4135661af8be89a330f4c6ac47e39aea1f8a4afc31f12bd0bde17b8d18a3230dbc1fb518f86020e4c1f7518d869e08dc177514b8cf2452a8aec2ad21ea456e1689153809e3f4a8a5c0490465451e33982d299b7143466d5137906244d61de83e291370f1444d51258c721d02890d3d3271e1e1a887c1770649440e5f4835b17e934fe1d88d3f18b14406027922ea1db102c2028562a1bf1af415250c580220562270c5e709c217642b5506d80961372787c44d18ad3c0e0b5816516693b8e32586430eb53b7e2d385271db310748924e83a7b6) (ReplayFast.packedGroup 6 0x39dc858866311da1c3c85990350d1e1b0427782e515d6248c37888b7200e10448a7828f05164164a3b8fde9253237c22884051ebd1d86088841a8de342c4360825f12461bc480388b7051622b43b0925292471a3c4b249018e261c54476d0b711be1144202907c91bf101c7b747e9880e1fa47b7483fa062113c81447e9889a191c31f86bf080a3e2c2288f5e8ec33f7c15f90b08c3f0af471c46198c3241ac228909c8c33115422790748a93428422790788a0740a4229902e88371014203850308364dac38b944c8a07106c28187170a91175e30185de8a93101c20293a08a07101c202944c8837101c202841b1bae378c2278dec8837101c202841b08ae1174831441b880e10148358453210d0fee2fa83c50fd108361eb90d4835b00f431f86510f1206b42f085e5124632b20d6c03d035a523c0ea89190a2e07542eb863f0ca21d1c491873f19e106b6203820c807b101c0d6803d041b08341fd8ce919c6113c49443fb87f60834204840b0836140c30b861d0bbd140e20389f312ba51fa20dc4090816186430f85de87f724f44948f92841b10147b58cdf12023d7a01ec1ad089a101c20288df12ba00f47ad8f5d1ec211646c88f5f0836271c309888d0fc243444b092ad041a07043b18f46841b00e420284071eb60fec0108019015204447998e4d00d202ac2a4820d0f3a04f4476420d841e08342814549900e1fec5a18d5f0a073c841458f08883700f420284071eb606b446f895d1ec211646c88f5d0226385a01ec1ad11be2574281845308a23dfc6cc8113035a237c4ae850308a238747ce8f7f1e7600f41608548807b06b4281845111be25742298d991efe04447288f9d1c3a1d8401e802b0042006401380c70f7e20fc20d888d0c2614546b7441ba1a25244956866708351d8625c85498e2a3e52281c1ad11be25742268407004200647b68f7108be19746c98f6f0a063d240e080a90226044412f8295051e3cd470c8e4f1e163c8c5a190d924f5140e0d6840711be25747b88f7b1ede1014281863f081219444fb873f0a921d843bb8f7893ef06b420388df12ba3dc43b18f7692bb101c4ae8f6d0e2e3dea4aec95d089a114c4fd8f891b4218fc3238f450d7e1c4c12f829b05320a4c3868fa31eb23c6c7978fa70cc627da4fdc95d08a61134323863f0d7e1c2c12f87170e223e0c6ca8f371f020a6c14c82930cc63d2c7868f2513ef010c0368c4f28ed25762028f6b0e2e3d7246fc1ad089a191c31f895d11be1afa4f9c44f1edd237e0d6895d127a101c202870b0e2227cc22e9493089e3dcc6c98f351eea198c14d82991e923a3402182bf11be51da4f9c25f12ba101c2028f5b1e663d947b1845709ce1a3c3608d9105263c844b2c06d05c649ac90f495d880e10144ae8f5b08aa3d824aec44f08b63dc249ec407080a3dac2278f7a91bf32e492948c988be35123b4d0fd18b514f610882130f7106b646480ad11be283c3b481ad127a34d4507863f0ca214f439f8f84927b146c4d648df835a237c494ccf719ca24047c448df835a26b428c8f7c919326b446485b12881232605689c682d3029424940ad835a184c0b480ad135a101444687e121a231645b180bb0d9e143426e41698ed205a444687e121a2316425c8b6282d306b430940ad835a184c46f8769035a26b41fd84051116223488b88750fc24344a48896118b24ab45b189f70082518c3338c99107620fc2da85a7115e1efc39b88f513f604f42f889f302d2032c05580ad24a613d2461c5e721d91f76203840528691da64d6851b035a10147ae41ad935a230c3b481ad080a1f744648a0f1ed6337c480c61d0c2e43aa464c1ad0ed216c44e347dd8c7e194429a873f080a1cf47b34769835a1da427e9495111a1f742d785a7140a356c47c4769835a24f444687691251230e4d681ad292613e44618901119224a449e888c82d302f436987910f2605a421b874b0af924f627c84050fc2316405d90d116c61b3c26e89b09253183c3ee85f30b4e2812480c1ad09f216c449489f69193283c50085e72805230ea4989ad292222343b4c769035a356c46185af1202183c2f988f89187271c3eed4970c1d1da60d684f90b6e24a46ad88f4835b06b427c862b0f1206b627c8405080e124435e87dd1192230c3ec86af0926020c4b2895d141e24f41b68769027606b23b4c4050ad21cd43b4495d9ab624f605289009253178ca0148c989f2101446447dd89f210143ee860f111a23263f090d11932525462c92ad16c602ec36784dd0e7a27da3eec4f9080a101c24886af0926102c2f785f50be6525ca08859902c61d2435e87590fba4c040da892921ce24f23eec08311f21f741b6836512b91f760d587dd11921d9aa4bc5f30be22822a4ac3b10fc243446948c5899331f848688c9912c1524e25a84b31a1d52463f090d112c214f49565441880a102c2f094410aca1cd409d8cfaa88310142059440a91f17fc8754cf78c4233dc30a861b21d5500e20484052806136c367948d8176343aa45c53d08351fd633287f4a9131c4c1694333866e0ccaa43cb551542050c517520b80e6482aa42c05d08c2022aa41c05f290531d6031803518e9520e01a81a504f60232a40c061288a20f4a314d538a4e354c9b947a1896a1e82a31c66328c551fe7c58f7d08aa3dbaa3ec66528ed51ee8a880e313dd))) (q (q (ReplayFast.packedGroup 6 0x80a785c3c11d8b1b5c7264e8da19e45fa73bc6011a16040c1024e7381fe006259bc3b50bca4ccc59b83e89ca3435469e89689c9f1d543a78654966f51446e28b369c9b0eac9cc83e49c6f17fc3c683cf0f0538d6301877e9c6718047ec8019040d38761b583ab02d1386e3f090d112c243943b74e19a85645fa51cc3a906d628e46a646278bca189a651c03504ca01846518242858f0b1c16583a29c2f00d422b92509baf09ac90f4dd5806e1174030897c9ba70b0406541718cc611740b884169b8b02c402680189b6343546d4c38f03e5283e1c08f308fab0684507479b80f64512194cb4323824ca2043c05d0062021a094c12906521e6c3ea81749b4713744f38f0c9033258440c8c589b2b147c2f885769b17178c28986289adf115c04740198032435a6b1c0191b89221e00c8886831b00640c64d0b8032342a425c0191095334600c8cd0993f006464f4d5580324ec24b4c01912d1220e00c88829a3f006468f4d5180324eba37cc0190df1351600c940a9a6b00648944d338032504a67bc019225533c600c93a299d300649d34ce580323b12671c0192395195600c8654805b00640164cdf88ba357265cc29725f132b68a186430951326603a929e98eb014c9684c698ab24592627cb73170e03dc5784c3b809610a2507c03500be0232504d3450b3528163a191df0ac91ade00c87ab0d6d28060238071025a06648ff815c93f701cc149926e907b1a7c1498d2a85d30ba441e946493ef018463449f3851e51d24eac6892639272e22b8c74938f198c02182bf21b526ee13b83148ac7149c2d2856283c7050c0f148cb84f20af446549b58032034c99349b1803203648b649ad9d92363c0d08e7e935328bc1b58b4c8007358c00191b0931f263c4d48e35096638ca4d4c4b7097241aa4c7d09f1c7212d483b4947a77e251c6cc826b1e4d251e142826d1b1524ee1d494529263041c9fe491f9876223248cc10707ae449a488c6050419242e2ff877e888b09ec22248f987aa1e12461c0ef118523b67399233208d239e1e590fe85d73cb47d282eb1cb1231e1d990f891873cac69d481581be0b3a1fdc16507f51fa6692826504fe404a0d6cfaf035a09d413c82611ff906b60d682631aa91f761e787808ca3198c485464d88aa11846e946479e1a36c47f8463f918e43a2208cfb11f7a09ac6d141ad9fda099c80f4019803206b44e343df87be506a205cfc71fd209b47dd4409881e420a106c1070419101e05d811a880b0eb416081e687df0ed41f7438d820e18ba155c3ab22f105a6a0d90cf1301055e1d5917a825711646ea402190ae224200cc021081226c400c89b481e30ab4056c3d91375006601080ad03aa354400c85f309fa184444690d109360eac691877122fa1cdc368893b0be6184444b883728a6222c866885903a20f04974917b03f645fc4c0882701e20da40958311102a1e6c155838c815b00842f484fd0be60064308888d21a223b4691403da2ee0f8a015c5f3004f13f43084021807a244200cc0ad03ee26a41e7878b223a00ac28d85150042006401383f726ea03b40ab92ab123e1bfc0858115038210444d64157935200ac28a83cf0f16447400c802726ea03b428d860902ae180c2e084110fd2386a0abc0ad03ee00ac28a89a90f16101c47340ad805614544d483cf0f16101c31f8021003219441fb9375046a02b43038d13231248dc35088f5262218bc386837d02220a82056c8f9128e4d8c498402b93521e2c1fb89a9015a00ac3c5860902ae170c2de87dd230a0df20abc4071ef902b61e7878b223a00843288027255605a448f83f70d421bfc085811d038210440568918805726a43c583cf0c9a191c31f80210ca2009c4ea802b25564d340b4891f07ee4dd435f86ff0e821c8408586e7023a0704461402b93520f3c3c5911d0c7e00ac00c8651080a102c4c781570e8215aa4c7c9a90f16275420385cb0bce239e0ad93e10dd223e4306888b219a24ec473898f23020f1c8bf89cb1212461450449d5879e1e2c88e864d0c7e006401381d71aa2181c29888f507ee179c07686e7023e1c84945829b06f9252e1c993a8923f1e2c1e7815b0f02180c88548f98be617d44a548f587aa181c1039237067e0fda203c407081226d447a891082d31e2c0108651004e05a4052811d0b5e1a8488584d3021523d627f80ac880f26c4203878b079e140427e911d015a247a203c40713a9239e2fa88f511ce23e48bf849b01ee13f489d49e5879e0e8a4edc30b054e0bc607b82f08813102420285eb0a2a038426d49bb8dfe0c124bdc3db27ed259630385de92bb17ac9ec47dd8a361f7249ecf491b1e11647a7492988a63662491cfc51f7209ac6d44901814a072a476c73d1375237e83984b91c6d22de2198f7a90bb0eac5af483f89fa4d8a3f4c91913ca03144bd47619a66510a203c4fd13b505a620384050a3605a230cc51710b915261e6930c88371994a2e44118836101c20287e904be237c2088619052620fc3b09001289641ac30c870b0e22152483b84e70d82248a3b0c8df0822113c7be44118ec21fa420d841105323f9446f88ed00da22dc3b087e90822240412f840520fa42e437887f31132487c38690ba91db1d8420d87e908220a4c80648b7a07a1d8638b84108de30afc2ed44119202237c3f4825f083610143b0892920ea) (ReplayFast.packedGroup 6 0x1ebc2ca914f10763e92065c2e104c2032c20d8fa104863e6c38287131f4a3e1c22e844484870984345845f09c6226482340cb80c21fcc3fd88990f6a487c5a192ed1f4a3e6c22e870d1f0d0036130806d12fe28d40068d9f08ae114c7c38f6925b2388415e870d10c63e92006ca35001a3da422786ec801b28d4226897f0d2e01b4130804b13d619c421684ab0a6a3e4490b88251f523a2401f8c770fe61fdc44c87bf06aa090c72c810d00de388415e80cb001a1f340cf80a90536468a667c70d1f4928d66678d9f146a1bb2667c97f00da41647c38ccf1c42322433284451f421c147d25059806a25fc13088091f4a27dc3d7914f1075333e01a897f04c2333c3f9841b20531c4c7d04ccf8d2e22641aa905892ff3e6c32f902912fe367c01a91d892ff3e6c8148697146a3e1c4bf8ccea0533e6c22c84551b3e1bb63768f86999f3e6c66784590dda367a667ce210d2e09848148d9f208e22646679059821e3962823c65f245540a632f869704c248ac80bc899021a2d0c72c4a358d2e098451a8e59202e3e6c4bf901f821a388280bc261101236a67d2870b1f5920ee20d87398e0a3e82376c69704c2044c0888e211cb20af401d8355289e517c40084ab1ed2453c4f588391f3511164fb91c11bad104e3428461062a4b8c7bc805f1da64a242c58f90800f1d8c7ab400189661b04342845b0cba0ff427384450002390462b84131092001c0208f190e723a249838fa8888b139c360883b116a1bb2174c2e9088a38846e28e8892fb120c2478f691b3e12cc331803700c625f2262c011228902ce05984c522e9081610282030b9636a2265c42b085a132c2618546a02315646595007802a00440cc4fdb80924a3a4bfc27912fd3ec61d993569cbf07646788e5e9f5f4c2c26e4fa7875245e2741c6031d053e5e28a94489f070104a4548c988b62322797c06128893a0e0c391d09cf717847ed4dd780c2375a739c3d91e5d158e2f0856293f7123c4fd4e6f851e482a72ac455256134be33791e099a30e64668447588ea4a6a11dc20f0475309612f8d2e870f34f46124319870e0c62723c3d91d0533561b28cd4991300ec644430784f60c1a45ec607117936be3018e4f0f0534ee190873298ab489c739862e807b00f430749e5863e05e48ee49bd81c634724dbc649042e194c10a87ab01460dcc15086070eb61c2c3c3496d92da26f44db49e39cde39ec1709016937b0ecc9d586cf000a086410d89e4936f25b410c821502b220561db8814921b00ec62a91929187230c69d8e5505c6391a472c90d11c9268e035921f1f4a481c7cb440b842e102c4d18ff704ce410a4d1c26104f2404a4c8c217042a24de208826104ee36ba499cfb107d915ce10b82190ae524364998165132123be2ff87848c5b06e41bf415982b226922b9c3d9234d056648683a907ba08540ac89e3134618b47d38faf077105664868159138623bc1ee82150ae626f47d389550772478c44648ef82b2270c49b83c10c5a0d6499e8f828c5b05644e1890d126e0f041d4900723d9056600b80290c5a23bc9c185a502b226dc2d28f7d0c82194c39f8e869ac30ea46b05007875208541f190f1283a20c416091e312d9278e1af89a291df18b42d693828c5b23bc48687890c92190400b801f0a3a4e0c9d693c51f1216dc31684491ed63dec227949313c523be475890d11de0dac1ed86490ca61e2491b875b244e0cfc7ac48ef91de0dac80348ef8052007c0ca900706b20d7c7c188eea00f0ea449b88eb02d226f2800c789246d14462ff85109ffb17fc9f14ff184c209e480844ad8e7a12b27f3c83728a514463c485109fbf1e247a24f958b5618aa70fcf951c22387a783c2151e623c1c15f829f1eb21c447a84e119f16384415f8e149ac335841f14fa783ae3e9a2b9c3d3042e086c0c88572930b0c2c4c24fdb8bfa16943114fcd8bea183a729c21704320f5c729449189260a6c2484fa787b643da4dbc8eb1f4e26da7e3c58d0b813ee691c8ca09f6b0f8c9c287669f3b3e744d14e6f8dd223b417282e31cdd0fb61e783ec9b731ba438e43ed87da1e2c10a896d1e8a0afc78d4923924636e47fa82651b8d394e08382fe87db00141f690f68817085c10a840a9c5b3f9c1368fb89c273f3481082bd1c590fb670983ec9b7b36f41328fec9c27085c10c8215232e25b47098f131e0a1c1418483011319384e4b68215042e465c00b82190052394c13082bd06123ca4709898d0e0a220a729c215042e465c79e87111e890fb67e3895b076a394c1f6890c9ca7085c10c829f07ee3ed4388810d1e7a3ca417f8e5305c226321f6c3ed053625b405389ab1a1e085405d8f952646145408d871f26363f6c15e8f371e76115479a4fc792da0ed410b821512b60a844868d0f042a02ec7ca8713023d3ed61fb8711042a387c7ca896c9f63086410d83b327563ed41d14db984ee09846dc47ab81461eaa7d7d1e3226d3e9e0a1890c9f3b23ac1ae89a48a17142c3154f7587aa43da7b7cf6f1ee93e567c58f13057a3cf27c5c2c305823c127c1c21704364c927bec73d136d3dd610b82151e0e3c7c1308f309edf085c10a92f71e391f3e64f87ce9ecb1d5471a4f5f8142089c14e4f2f8dfe1e1a795c69d25011f8e3f18960932f265c0fd4e778036004473b4f27877e0c2c8774f2582ce3fca791c3d7020e)) (q (ReplayFast.packedGroup 6 0x3e4490b8fa901963c6414a80068007032c78c80031cb2087c7cd8e8919ea367c019821d066e3de4166844d08c24b9c8a88f871f22154426192e10f350b367968d9f1f360b34234846f0d463e92166cd9f1e5a3e6c8ec86591f42279c166811e866f367c10e8f2d043e3e6c1428e890066116423f8f87101247647d28659066e3e8223fc21f1f36116410e8f2d1d1200cc2378fa50e122e147d0446f8d160b8c95f4329821e388210ec21f1f363a2401983291f4208745c28f78843b087c7cd846f1f4a1a141948fa10cb20a140658f190006396474486ab08fe11a43598f87114a1ed410e446f86523e8410f8f9b01963c640018e591d1239141448f5708de3de4236931a88df0a1422c8689112a51c2234c46924010ca619484139f4a0cde3838fac8653087c7cd82851d1200cc0658f190d0a0cdc3da88a506523e1c23083150d663de432d8fa928ce3e42194c05706510cde10f8f9b01963c6402b8e89043a3e1c194cc7b1f210876142803308c20c5429c808f1ef23b4c0d392eb1ead032e0018e59043e3e6c744803f001a197c13c8f2d0196367c2408fa10cee0874451914f1abe20e471082bb09ae043c8ea8f8708263e9210ecd9f1f3609e410e846f1ef108760068f2d1f3609e410e86ab08fe0ca43558079042e39143fe86c7054a0cdc89187071b5d12066cf800d1e5a3e6c13c803f043a106c3fd914f0f6a228c2378f790d5611fc98e87d50d0a3b4c7d28e4524121ff223fc44d240111be22c89d4819700347968f9b0196453c451846f1ef251e439c446f80f24462065cd5f203d000e10f8f9b00063c6432f8279019611fc6cf846f09023de47c38e552442320223fc0cb089a000c78c821f1f3609e4744803f00ba4bb464184cb0f5e1ed47108fa1229e229433b84d710720aec8ea8329a4fa3e92065c0031e320034796821f1f363a2401f832905b20b947d2847f1f42032c2658d9e8197087c7cd91bf01963d5a265c21f1f36000c78c82791d1200fc20d87fb0f6a0034796853910163b4c7bc8b471f2111fe0018f19001a3cb410f8f9b1d1200fc19482e51f4a1a9416c82790cbe19dc9278e210156357c15e890d0ff612ac3da842b0022012c12c91311b3e0a9429c833b1da50ca646583291c41111e90e8f78865309e49278fa108360afc3d8400381de087c7cd8e890cfe000c01c80331c42367c2238f2d05c22d0c403884d06523de472a8f8709022212223c67f00ae11fa001c67f00ae000c6cf844708ff0a2c11944478006367c33f80ef043e3e6c79682e11686200440387bd109a0ca47bc8e551f0e12042aa9151110a3e842558e210156374a194c67f00ae326435183030652111c7c8846f28c1111e7ab8f2d043e3e6c7448ed306a6068c1958763149e3ea490b81c686530a5411940038cfe015c10f8f9b1d1233d41428329034e06847ab8ed31f22000c7968b43100e1ed4a4294471f0e113422c84cb1ef21614998400386760a24975807d04aa492c7bc82d90d061a9422c800309de3e92194c329088e3de4236c46b1f21111e194844d050a4ca43d69199170a4a5c72a846c86530a1499487ad23320ca47969151243a3de45c28e551f4213347c3421f9d121bb472c8f43043e3de42238d9f00661bd4796800d1e32015c8ac807f1da608fc401421f9e861bb472c8e890f7e3e1c96c847f1c4200e441d8f2d0f76454410f8f188f774b6471080ab095613343dd8fa090774b6471080ab08fe003478c899d22a23e8425587bb9ba61eec45a870d15d63e923dfc7bf09063e423dfc6ed09f21efc338883b05264ada41dc4f902391efe7a18f2d001a3c6408e811b0532121ca3d46ed9d121bb403b806f00f601e47698d9f1ef23cb42228f191e8600443df8803a59e3d5a3dfc033115220ec7c346ed9d121efc78c92d71e5a3d0c4018299052e367c7ab80330dda16546d4483b8dda165466748038f7e3c6402b8f9109063d0c96b8f2d22b23de40369183057620ec7d2886304d209ac401483b8d324b12401cd9f0f9b51d47ab47bf9d1211147968f430f7e3e1c96c84731c423de410fcf91057a00fc92b8d9f04ee018c55882911eae1bb410f47bf888a3cb47c884f91e86120c92b8d9f023e09dc92786f51f423de433282bf13951bb60d38f91104a3a22222c00d1e85032e7c892170ec63ea2006c00d1ef2032c6cf84451ed2111c7cd86ed1cb225ac7d282e3021a232c71046ed8196367c0068f79088a3da42238f9b08de09841708b431196200c7108817249e0c4415f8fa0888b032c6cf84451cb21bb439cc1111f0d1bb62228e590196367c13086ed0f42407a376c00d1ef2032c6cf8075089a116c8a48f9a888b032c6cf800d1ef201d42228f871172497c7cd44458196367c22284e382263882222c0670cd6032c6cf800d1ef2098415e932f01561fcc4868899096a487c7c3824388ea3e92065c00d1ef200d41218f6909c63e6c222845d1f0e11cc0658e58888b138c7cd82431ed219ac01a800d1ef209840658e5908e63e1c2228dd51f4a12cc39c44e384863da4335803508be4762236cfa11f4a0d563848f86848700d4030800d1ef209841218f9b0cbe1a2c1aa921f16863e9472c931b089a47621aac035100222648a790471abe106c2268e21249e3e82121cf91001a3de423686710d3a00d4130879928523a2476985390342) (q (ReplayFast.packedGroup 6 0x18cc34884171f4a1c147d084b31f0e11cc022cf43047e3962021c0091e5a09bc03080031ed200dc8d780091e5a09bc91d832718a60b6443f8ed3238e47242b780431f421c141758ca124e1010e2fb80031ed200dc67986630832105c28f94728063147c43c402f843a00260018f690012097c149828d0522367c78c8f57006e00bc229845d1ef23e447c3920508e63b4c72c81a505324ca2017c02f1d12000c7b48009051a3c6433582931b3e00dc1488f571e86097c10b80311ef2018c6448e21008a1ebc8a7947d00863e847c38705062a3e92022c0031ed200dc97694830529010e0018f6900120a3478c8f430526367c01b82911eae51f4814403180063da400482931b3e00dc1488f571e860a3478c80310f5e453ca3e82cc806300bc74480031ed200241498d9f006e0a447ab8f43051a3c6412f821725da520c72c8ed308e637147c387a11c4100be0018f6900120a4c6cf803705223d5c1468f1904be069c01787fb0f6a4ca472c80311ef211cc7c3845d060d00c62299470805f09ec0e64009805e00246cf80031ed200c474480411e86011472c805d008621143db9329011209dc2298f191ef231cc7c840439e86010c81480091b3e011472c805d008600bc0188e890d3e000c7b486631f2212249078fa91f06266c25c807c808b010c01780091b3e000c7b480311d12010472284731f4a3de42298063008a3e843fa865100fb3c649698e20808b1c4c021c0091b3e000c7b480311d123e1c22e80431eae0c1c78c931925a1010e0048d9f22de3b4c02f80031ed2117401780311d12010434f80890f5e44444448fa9241e010c71091011e32337c7d08f910e0a11dc7a18fa513763de2021c0031ed212d420a85350e8500be0048d9f00623a240d381a11eae45bc769400980623a2434f91b71e3200bc71080091cb2046c24687131f420b0c0018f690972010406387c10ff6483c1128fa8801300bc71080031ed246dc78c866b00e61a7c0188e891c8a3d0c7d280091f0e12343898fa1097249d44588843241e3e0c7d44009857a000c7b4800900f900be089804500e63e1c021802f00fb497c7bc402f80e63e4424789f3015246dc78c80311d121a7c7ab81c7005e123c9078fa8808701cc02181b71f21010e02280a9091e3e42017c0031ed2113c01782751e8500c601881b31f0e000c7b4803708ba010c769805f00fa3c6498793071eae3ea40d2866701121ebc8888417096612d47d084d11c4101f604781b31f0e010c769805f00063da422e80370652022a021c0430ade1a7c03e827d22463de213ecc751e3245bc7ab827d00063da40d98f8708ba085c03182e9066e396214cc7af229e0a62021c1b300850a660018f690e263d0c7d082770de106ce38b8fac8087000c7b48299261e3c640218e690cfa27840398f791b3e114c04781b28087010c018c0311b3d010e7c380031ed20a649878f190cd6010c8b78ed30d3e33d402f845d066e396466082f31e860ccc13b8c89011631f471087af057602c402681e905f1106e25988651ab90cde0778828853300c419b811d066e396414c80311b3e3d5c13e844700063da4229803725da1eb48cc9263199d0cde14c80311b3e3d5c0018f691c8a31d47a18fa504fa3c6419b8f8708e61c4c7bc8fa108a6018c34786f1233610f219bce451f4a000c7b4803708ba0c54223429985323de423b8f9086531ebc8888cdf059b3e843888fac853300c46cf8063089a3d5c0018f6904fa0a647228c751e863e9478c868f0cd6385c64483291f0d0a667ab80311b3e09f422681b309123e420d9ce591b3e018c0018f69006e3e1c2748439011500c64fd8f908007000c01881b281970a641634031819600c46cf84851f2109f61408f428063000c01881b39f3620947c8408f84ee3d0a018c0cb036600c413e80cb0d5e020c00184970836156497f8f188063023c796827d1ef2032c2268003083e0b347c3841b1e3200c419b807900fa3d5c72c8ed31caa211c636441b84fa202c7bc42cd8366032a047c0cb03660b34041808f1e324e544f3408f811e1ed445282730d16032c226931c859b000c7c8855925fe0b1e2228f18811f032c226808f043f27dc78c408f84e6032c22680030cfe3d0c7978e21043e1074643819f011d087e001821f25fd0a567698dc51cb106ce23e8f9080633d0c13e8f79042e000c67a867f066e3d5c1668fa5036638840188b851f42347c3b18fa90ac23134395872906621df416341b39ef206cc76981a51f220a1434480cb089a000c23e90111f0e3e8444a8d6e8367000c02a812d005a3e442ac81b3052a4bfa166c285059a3e4219bc28928dd0b3603180cb0006156423e8f870f8e22ec32c8e2119663e8213ec46d0197000c46e8fa90ec6000c0658f1925ce087e2ac8f9081973d5c065800311ba3ea432d8055043e09f42228f2d051e3d0c6cf80351f2215643cb939d09563e8420d82bf0fee453c45788a30db218d4359429598fe462a13ec21f043a0a3c14a8d9e843f087c6cf84451e5a09f414ac459088d09f6065800311ba3ea47c885590e7a2d9a10fc0031cde08762228f2c8197000c12f80cb1eae087478c827f04ce367c7378f2c843b19fca3740cb84be000c02a827d1e2a3c62001c0031e85015e90e8f2c800f097c14187cc8007032c78c867f00ae08cc10f8f9b0006) (ReplayFast.packedGroup 6 0x69610a8fa31e8a3c6c15f896c82b3032c0ac40fd8c92194c1ed860712f643743ad89b70f0503ee2f085be81974d941f640c78f8622ca054c9870dae27f2047ce8d22c5023616b81ec8103264c4ba89d1054e0ebc36b91e722f901f63f48d251f7609cc7f440678bc2145c2d8862280c30f644774057842e085420889911b7901164f780530ad1010e9c793d30efd00be38f86c70e4100362d591fc80130d1c1a083a2800f048c03287908007019405580fa80033d0c00380091f36000c7b4800108be367c2288f7900ea3e44226807c800f00247cd80031ed2000422f8d9f08b63e1c2288f7908ea3e947a18007100222b47d687151f4249d4271400780123e6c0018f690002117c6cf845b1f0e11447bc80071e323d0c23a8f91089a00342c58ed313463cb4355828b240227840788ee0801b00247cd80031ed2000422f8d9f08a23de422688d2800f00040018f6900123e6c22d8f8708be367c0898e211e8600247cd80031ed2000422f8d9f08b63e1c2288f7908ea3e94226865d24f6003415e87f71e5a205c355899924023962000c02f1e5a00040218d9f00063da401b8057114a1ed49768e5900f2001c0048061092a1264355804480c3146c003405780ae3e8400080091f36000c7b4927f0825015e7c8802f1e5a00040048f9b00063da493f8fa50d4a010c6cf8037000e197435986891ef211c40408f8728da21143db80458116017c891858b1da500be0218d9f00c2000c7b4803700021ffc0048f9b000200ba021c00700123e6c021868900ad010e000800700063da40048f9b0cba1acc4509199008a3e1c6318e211f2211e47bc8e550085011602280068003019c0008d9e80cf00247cd82851e8500060048f9b011a00047d0825f2295000612f80091f36000c7b48f43050a09b413c82831b3e3cb478c8f570002388418986511cb239147d24001800e33d4164825b1f4a000402bcf7908f23e42000c00700023e1c022c48b1f2100060048f9b000600047b4400780063da40038d9f01523ea4022911100ce3e84a318e2100ae00247cd825f04fe440478c4057811e3de402b80031ed200247cd865d0d6622943da8045222202a47d480071b3e00dca35853525da39643a2920080cf019c38a8fac8153019c0048f9b000e367c0018f69008a4444a3585350ec622247c88f571f5a3a2431081bf0b85015e0048f9b0d16015a033c0071b3e000c7b480091f3600dc022911119a63e1c25a8e211c823e8403380a9093e3c62054d14f00063da40048f9b0cba088a033c0091f36097c033408f9e8600247cd868900063da40038d9f008a4444a358535050a3e44943868900c6228445291990f6a3524979856f033e16fa033c27f073e3c62022cf43114621243d780031ed2001c6cf803700123e6c32e828524fe4bb47d28e5926363de4031868919023e4421e92f31f0e15bc0cf85c10c423eb2003c007169e011479680671ef2001c7a180091f361a240018f6905163c644e38fa1051e3d5c3b18fa9257644448a78c570aba176c255853505761682003c0091f36001c046cf1904f23d0a003c0451e5a01cc0048f9b00923d0c0038f9080fb09e400380491e31019e02b804580123e6c022826d1e8501160018f6900123e6c32e80451f423d0c0338f791ae63e941aa80091f361a2c0018f690cba32044508c63202e3882033cf4300123e6c34580031ed2019c72c807d0119019e0018f6900123e6c32e88b900ce3e1c44e8242811b3884631873880fb00247cd80031ed2044c0868f871e8622e472c404580063da40048f9b0d16197435988a32222518c71088a1202e3d0a021c10d1cb100be3458003250e3da2004c0091e5a0b1c01780450086367c0018f690ce601243fc8f791f22123c0468e8900fa07041fc80a90d7e3ea40378699111239647358fa480fb010c6cf8f9124223b4c247802f008a002403e8f2c811b010c6cf8f9124223b4c247802f008a0024796930f00fb3d5c1a9832b011a2d6a017c045005e3e42022c0431b3e00240658f2c805f11340178f190ce60114a2a8f78808b002479680451eae010c6cf802f1e32000c7b4844f1f0e1c340888fa51cb213bc03e808d84d23d0a03ec0090086367c7968f5724223b4c195835316b901160048f2d058e010c6cf844d053607040048f2d00063da4339804924224ae435f80a91da63de434c806f1e86113c7d28e591f0e03f4814404380123cb40018f6900863d5c02284531ef23e447a1800d1e3219cc652404580123cb416380451da6010c7ab80091e5a01840018f69006e4c3c14b8e8903423d0c135808d0f5e1eb488888991112375c7d48fa522021c1471094811f4101160218f571f22002479692051ef201140178f190ce60a5c7a1826b1bae3e9434c87050d7e1c347d0897d1f0d01160048f2d100e1ed410f88070f6a200488880091e5a010c7ab80031ed24c3c14b8e8911123ea48808e211e5e3d0a021c0091e5a01840018f69006e33cc137802f1e3201140218801100e44443da884d011a3e440cf81a7034a3a24769812d240a156c7bc8fa9238e472433385f7082e48fc24d85370c7d01160018f69006e0024796845308ba3de47c88f87240a11cc0228ed280870024796826f00c2000c7b480371036010c7bc807d1da648147c8407d80863de40048f2d04de000c7b4803724b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c008920c887311142d98789087a12ac1128438888b089421e93b70b7d0c5618a9304868f100c1ff874d10ba0d1c2bd443d8b4a0d544dc443987fa0ffc7bd8f6b08371314214441381ee104a1a3c87d1069089611292290f12400422583ff1ef508962ff8225068e1e240338355129910661aa89f4860f1074183873509b250fc367948d230d0d0618a88770aed089620c82250a320d04300843d0e8e51440b181cf08060ffc501878d1c6e3e543a48a0b0af617dc20d44198e7a08941fe840308710d0611281cf087a0d1c28c85ff0f1a1d1c7ca894d129e0d042fb8948844b0d1c21e83fd0802089448185e526fe4414883892f01760e7e4a2917d0dae235c42b84c0844b10f41fe8403044a146420c873d0a7e21bc46a9425073e14c4482443d868e0ff4201893f0a3218043a389dd087a24549bf8977075e1cf48d5935c887b14641a3893f0c021d1c20f89dc887346ac9ad441f87fa100c9ad873d2355106e18a88768833089430087471241105630085e50c51104e1ff84010bf644f40fe44118c4e2472205c36b268d0cde0e88403080217e440e8877066d0fe61b58fc0868f0d1c30c43ed904e35b21f5c0a503890e7e3c6891486ab0ff4201873d235622021a3c1d10b5616c42db834711fa23ec2fc8340868f16ac2d8834710da0d542fc81d106290d561fe840314160d3639e853e868f16c42d583470bf617e4503434790ee074419b8a0b06830ff420184010e7a4d642e4433788060ffc0b3857686670cb4651432b84521aec152432990d226a218ac40108062072189c3d1254d0c1e2f38cfb255a04ec46c8d311cc10be61db80df21e90bae1af836514b90ba67a38f4f08a23d2216bc3ab1936348a166c07b117d0b261108c1f01710b1e0a482208557180414fc18d040d0a6e65c878284df37241378ff685330edc0f9429587b243fa149c10706050a365628a5f02862fea145c1b9067e0df2141c28b1fb5005e00b8e5e84fb005c6d7427b802e3152136c0171b89099e00b8e7684c7005c3e7425b802e393a121c0171c6508fe00b8e50844b005c59b4221802e26c210fc0171369006600b8018843b005c6b1421b802e221a10cc0172349063600b818c842f005c6854215802e327a0f5c0171aa9073600b8968832b005c6a84193802e1be20acc0171a8903f600b8d348153005c6994081802e33da035c01719e1015e00b8ce4806b005c32a402d802e00b2014c06b247900965358a3f0616293a00bc159004a005c12f80290c921c4410a86410d7e113438587171e0a064c79b8f3d1e7e121c23d8f3301fa3cd2014c029032a02a2014c573002e0204014803506da23aa014c96d00520aec1f64035802e097c02b8217042a06b432486410d7e11ec243844d004a1c2c38b87111f7a408480e9023203200d407ec4e70835020600b8081039a03f47b741cd842e005c10a8081035a00940f589a5039a0fb20f5c38f126626920e6c7112755056600b8217042a465a040c017032a02040ac41a59f8a3fd41339040832b00941f5893282b305640c9c017042e08547828f1d04ca36320b8c1ed03de0e3c2e5820682b3005c12f86490c82085c10a80a50d7e465a07ec017061e25b2066c2771b75032e1358daa804b032c01280a9802e02064b6830f061215cc4c9403b8a2e18aa01ac017042e08547df8fef04c6406a012c017042e0854538840b04be192432086bf091e40f200bc0cb002e394c012802992da2694185898c804b009400b895b01fa18240658f4507b6181c91480291e723f1c2e0878728021c2c1bd829e8053085c10a801e804b270c9dc8158803f1af4918401782b24ee410c8159042a20543278641003e009400b86e70ae6038428a821c802f256c0ac80cb0052086410a8815042e005c27c80350436069410f403592ea261c0ab892c802f00d44ad815900523cf40ea8f370076020400b823f03d643da01dc0291e7a0854782815903ba385410d803b044212dc06640818196086410a88150176038405485730d7a25042fa808107820aaa014c21902b208544ad8035102a032c0ea864f0c82007c01481950bd61b9c4b6821b03d643dc7ba83d90326089411f8171053604347ce81cc847f1c6c3bc8720844b085c10a8225043f044c150419592b605640ca821f044b1c4c0d2c7170349087e10c8215102a193c32082170542044c28a86e712da086e10a8e1e832b00d44ad81592772087c00bc29f01960dec10a82170542029c324801f04360f5400b83570eb217042248224802f15cc0ea8649002e007c0148025032a042c8a1811b01c232142c18225a8fe26aa10fc03512b6032c10b801f0052086c0b8829b12da3c1c7ce83d5069a0d3c3ac8194843b042c08d41cd842e3c7c7258ec905c223920b8c01f004a04742b9810a806b256c0ac86490c82085c00b8653042a07343a080350bd207c40a88d07071e1eac051895706e60a843ad86bd0e1610ac3c385d30ad500d64ad8159039a3df432086530e82067c10b8017042a028c15086bd0e161c5c388842d043a3f148228dc7206640ac01a84b302e1087610b821512da087480a8feb1c0a430c01a8594843b085415f8f16839b190400f8653004a1d040e681f11a0e0e3c2b9810b0c92085c32982150f56028c961837305421d6c3868780839b3df432086530e823eaa0d9c50f023d) (ReplayFast.packedGroup 6 0x8b49a18044876b1f7c467840516c50d5639e8408847f088494641718d4e1332010c021076a073c20184011cca08fc0b88021076a17cc1ff89d907620d5450184131392514c1af83bd106220d441982d7283a1f8486888590d9e1cd405d89610c2604ec27c8d2913e213848b38423084a128c26bc4a50903096c240448981765072209d401047d0ffe20983b4847f0ed401084030802073c2448e6482e30ed401084030802073c73285f3047e25241da8021080610040e78e650be60f3c2f885ef07fe281c0b88206847f08fc1da44d18d721c82266d1230896132e03d8e24898b14549ca44c1875205cc2fc899688eb328429386071c4a11d42ce44bd87823f02246c78b230902861db80df03e90266050895f013200b2105c60502b2082a245c527083a3b64249815302961104016821f094a461a073c0d701ce00b213dc3db04f512262fa85f31291104e2f884128823029428d811e87fb07c49f38391071e036406784108713257407085eb21c605241c441e1876e4dc2010c1e100420ff2240c6030a4e0f6c0ac8ca10416491423ac5a30b4e4c6a1fec3fd137d11c62f9883e87fb0ed411f89392452063c0c5862f044203fc1a3843907fa51644dc8355134d0ff61fe83ff00aa1d0c4dc873d20f6162c83344198eb239ca209c5f3140d0d068be830b11a107860f089270682240c11fc5f5047d0d0648e81e1124e17cc3078021124a0f6c0f0892727ee23842f98341122a0ffc200888b112e445c41b84190dd213dc0778d19082510663018d2108272174489439f8756514a1a0c021124a0ffc91481718f1648dc2c68597212900864878341004205c489781f127ce0e441c780d9019e104405d81e107fa100c200839f13fe25444c481d10bf21b5c413885309810e7e2f8823f073d060e0bc8183044110466848347042e080a0b8c021068210440b88149029e04ec1fe8403082615044358875073e07844e28149029e0ffc6ca8163127208161a38204882725341a3862e82e30ed42f8840307fe0e7c0f683b7082621dc2bb816302e224e2209d0d1135e45f44b7439f8176036406780df044a0ff4200839f125d10462fc823f076b07844e24341804207842f580e112ba438c0a48389138a0d0449c438983e60e3c1a382031b6205f420c8216868f040c07f802c868307442f8840108063992112c2172451008601081e111fe17c420183ff044a1d249649109111e078430788fe844b15bc11288f1068e058c0cb83db06810d1e0f088ff0be2100c1ff83890aee05cc1a3422583c223fc2f883d50682089411f88e28713100c2008877103a07441a3d22911c50d060f088ff0be2100c1ff84010aee0d0443d81d10f4e238c3038ca121aa1ba407784f711ed0b2618a83d30bd2080c86a81890baa08841648438862b040c9fa423f880610040e88e6480430d1c0b38021044a240a010c34702ce08fc2f883150ade00841da83fd080610041d58e650712104466e8ce70346156465743b582c648a449f43898806100401e83891cc900860b385f107fa10048838225129a25142f491050176104c307802109790d1e11f83ff080617c42bb9109111e183a19bc3b50c5d08fe18a81e1124e283411f833712a108fe0f08607047e277c317922900ee058c1a389cf0312088407f8439810246d220fc6ff237910662ea82c8876b040c23a423f876a0f3411f441183c20ff41ff8ce719c2104466e441383c2254427e8948869b04ec4ae4315866e07841a6831512a1104623585ba869b0d3491b83ff2452112c7bd434d8f160d3418ac5f1062a183a1a6c1e106aa277a18ac413111908960b1922883c31064240853503c2089420f8315124a12242384315862a1064240853503c208940b08e370dd21d241a68411087212269c985be887310640b086e9062a38dc3a4834d083e2472208c41f08721042238c41f087207843138924883f107c24044398f1a106218ac1e1044a10e44f684f9083238dc3f787490bca245c0e78471062910e627c84190fde17942f18439083212244d985f71c6e1d2418a448983c227e427d8a068873073c48d84fb0871106620c89a68903106424093b713b912064dc84658f1a17842ff851d0c510d3620183ff080217dc27893f90ae90c5620183ff062907869c181e108ca4e0c2d2834d129a4e0c2d285ad11f607841ff8e370f1a46142c68589139a0594765434d883e0d32232d4510b1a38da1a6c1e10bfa12041a684f903c217f423285e5120d11961a68225122e13ec48e434da706169411283fd07fe1004244848b1242245c1a6887110a2215c23284bd0a3a020c05d811e89174f1c0f0448983c217f4240c4810bca1474483448183c217f448d878f1b15104e436834d87fa100c1a641e188324e0c2d289dd08060ff439e853f10de235443987e7082616b4479848113a62e8c4bb937f122a050c1d8925d03c1120620c93830b4a277420183fd0e7a14fc43788d50902107c48a44818c620e949ae44138832276420c8413127e11fe9c192290b1a4002209c41908263ff44ca4413878e104a23ec4a3006910e60e7891c8683100c1ff834088334f1421c93ad0bc2106223dc62f263622f223ac0ff01022572238c5f713d111be07e802d084a1592236c443228a18e4008842a88d310ac2b1443988724e0a223c59b088b1a9c900443d8852)) (q (ReplayFast.packedGroup 6 0x129c36a85f3080217cc4328383077e0ef45df841303222f32432c5f310c70eac26c440194a60efc1d58413150a06442008a6c8f3b0ea401e44a7801e181427c84a707b648a43178d3d031608841a3809f023d129e00786d5105613f43ce8abd109a0dac1df8ab31f8220cc2538ae5096e169c0c8837b1c551e7627e8863077e1e740c88d5b17a5218e1d4836b07c65254418485386d60ea4a4a83bf25f520ae27e8a6289c70d7427147d1878e1c9607b8c648dab003c5f684fd17dd165604f8158881729d427e8a7682af4ab439280f398b22d8c06180bf0da21b542ca400f8fa2003c079815714990b768c28c2081e71f4400780f302af17d43088129912e20dc20540f38fa2003c2b783c10bea184444590cd03f6225c41b888d21a24ba407981d102ae0eac3b7934705ba20ac39b8128801f003c57f87d1001e1bac512484d877e2132424c2af056212a23e8c7d11761211e8be8b8e8fa3003c3db861111164334584917f17dd1ede2f985f5164118361e387b688eb4d8c8be86d70b8a4cfa18ecc5b1701049ea0f8ad0801f049c007831d14a62f2c2f98611111a225c868883710ba2efc0c89312863b049c00786eb14c1049e093800f0c1a11d418e8b7922fa236c41b9401108d0c762f980271116225c88b8837063a4d8c3e84475947611d452a460d824e003c1df860d077e2124522884d86163b12424c5f3004e225c41b85251479049e007883f024d211e42e8bae908b45f4554483b8ed22af23e8c85d16e91e5651d87298ed22852093c127176e298c375c3bf0c1b0eac2e4c36b2861049e2f980271116445c18e8897106e15bc2e481270c1a24ec5d7460d90ba2ae2093c127142917262f98027112e20dc2e483bf06d61ca22e4c56f024e285a292c3bf061635da271c3a92269003e5f78bed001e20fc07ac5f326c62e02007cbef17da2ec452e856f09c6126c2f9860d1116223488b87e121a22abc0e783b118b635340f381e512e6030c05f813d0ee239943b786d10daa1cdc29285c9001e1bac07a87fe89c72974253883b0de217cc306888b111a445c3f090d1063a13ac175837b09c62b0c62c80c3017e2f744b08b63255a1b4436a813d09721cdc11d8ffb1ff2169c8a844e3a5fe1bd43a1905f1c5e12e482644a781b603443ca431d8c0a348468c86e9094d049e0e7849b0be6138c013888b111a209c3f090d118b2258495680c3024e051c39b87d10639210e0ac8206907f48a40c5860507b634f411083b703da1bc4396483b8de20b4a1a0c3ab068120e6440910d005520d603582d4894f03bc3ff44758be64d8a15bc68100690a0625382b684df08ac340804b054106460c8875908e909a613490271ffe09ac6e8426984de0a0413441f981de058c0fc481b809610ba34ad15113060b42199c69506650a16142826b202509f637b827c90331bdc01a48099bea3bdc0d08eb49007278c47648018dc646523ffc5f326d91fee35d80348feb1d74856427d879e09f2355c015044e1aaa3f4c0fd03951f9e33691468fab180c690452d8a5a0cc23e7c7fd05451f3602580470ac91f0e29687c28b37473c2cd447788ee11e49e447c794121a923e1c7531a751f0638582a28f7f0a84a2b91308f7b28142b3467984520a820ecd15b05a9066e0cd8d96825f0764097426984d236ea167c2d50cf20b3a06ac02d01aa02e23ddc5a926e5131e24d80f7098d1ede07b86ca8f63183c42f89628f57180c9f046db85621b6a3d0c5270b3201fc90c479d877a0efc5e0479582b248a23c9c5f3093613f427944e389c64d6a20cc603083116762ce8599030a4a62223c4470c5d1e4697382d2888f0604302844723f51dfe35e93ce8efb1aec38d4779a8021d1e1bd82eb1eb11d063a0874708a224a23a3cf7108be364a3a0cf5b1ec211646c842e9927a012c1744091855a024239cc71704e11cce35e87210eea1c6a396c2d505a6014c67146cb8bea4b9217ac2eb06f63d2a05bc6cb016e12a2175c2f505d62f72395c70f23090bd617582f48e530eac1f142f586d6296a144c2d305aa0a2417a46f98be6104a37ac73d17e11bc61ed86dd0dc2096c13e86ed8e0e3282363c36516b11ace1b4830d07cd1aae192864524951a463488c708d4b17349114691a722341a2a1c73d0a8504ae6f788c902564182344c52d0e6503960c2868881ab0354072468b8a02182a344c17b00591a0e22084928cd705ec0a481c6819b03347dd465f842a134a32ec01d0022057232cccbf1a9d0396072802c8a671cb409a85328cab16f481e465387a24f02328c3430e5e399a327c1950e3118962d986248c931cf460740998d760264a0b4641876e4a4231fc78b27c1176e3a18f408a6f17d429b45958b2a176a31bc5b5060d18d61d993a88c6704e40164021842a48da003c021000d000e01080028c4f008440c423b804208ea007c021001d186601087908bb7008431b45c98042219a2cbc0210f251656010879c8b0700843ca457b877e2dea2bbc3c1077e2c0a2bac6e301d634322b9c6e301d6336a2b0c6e319b515760758d1c8ab71d0c7c74555883a15462e093ec8a7f0d7465a45378be62cc227bc73d26824d6a155c3d3055602c47ec42f186120bc2271d2d511b1138615e8f1a89b30dac01e44cd8f164852209c7a326b9100e445860e88030d7c01e43ff87820c2c6e6917e808b) (ReplayFast.packedGroup 6 0x183c44787a5111a2b0c86887e10c1252549568b6323c6258462c87350dea1b3c09d80bb097217241148227049e0e441c982890e9208543b386f70d5e1c6c366851b0aa10a2665085290df62062127c3d505aa0abc158818d042a0a2412745c987024c2c2e4904887e72fcc1c2c78b0a6106a645181a905bb2c240938bb0835306a443383b30be2183c446878b07e643443f08609110e21e43b883850e6a2a4c58881e503ce478c09d80bb05b906a609381a909fa2eda0d4c5f10c1e223c3ed8f25070606a4093813b07661e2c1f985f10c1e223486887e10c122adc0f38d4d17724ab43b891e301761cd416ed30b05b9228e45185370c1d228e44590cd16262eec8bf8c0a85bb15a416e88de914317c41df84d889c72e4c2718ab48a832dec3b48abe895f12bc2a04893a6c62bba1fdcb2507f6306a42ec1071bc23c8a419d17d172d00661e9831521aa081c07f80190312011c396811f0e2a146c2dd8f928da713f46184657a2fa2e2a18dc88d0cae0c6a342d363155917262b482dd8a361702093c3c71e49003e007812705ba172453a8419122229b4515883306be0eac2fa803c83eb0acc1c985e903ea1a1408280808baf149c2eb45c9801e2444093885d0da6003c301883306d639cc37f874907561722419c3bd07822c5a2e4c5c91f6a13e4357871b0d9e20ca42ec00f12220b740938b1f05ba049c36994391829068e1d485f50782183c01e81a31fe5208e2f98893004d204e1ae88228de72acc49d8b90824f049c302820d001d0e7e053811885eb146c053811e824f049c1cf800f05ba28a420c8a2706be0ef417a88330dae2882205c1550de61a121cfc00f083217d409382f5102613f4522917d11b620dc205839f14dd102e00782870815204e9b18a3c8d1b1bf47244127824e003c34686d3102621743018e730e9e1d5417c861309fa0dac58c92cb15f121fe1db82ad01be0b3a40ac2ad1029217640986d30d1a049c0078897106e180c739874f0eaa0be4423c85d15e611c458c4813801e0b74093868d10261edc3074813911a43443018e730e9e1d5417c8812905b0f440ea83b7055a037c87a82cf22d206540c98d10902745f457a480d82aa1bce0a686ef82020414016468d90d21a32360c6cf1b711a362fa812705ba003c3018e7308321d3c3aa8fcd1116223486690d12302211c17cc19505f11a161e88303280a09440404311a2fa2ab2093c6d305ba0bd4093887f111a20b43f0868c824f17d417a86d305ba3f34445888d219a1f848c0812706d6203217ac8a10da60b7400782ad05760b6430183d90dfe39cc05683010e9e1d54660819504be0bac7a88f311ea61b041888813116a1bbc379868f0d0a13f47a48f4f08e60bd2450c6d305ba0dea43fc02b10772a743b48af8905b223444b87e1106e4cb41d59135152a316c579480d8bea50e4307888d112e1f8441b9347024d1f46301825b1ce51b4e20c800e8d1b0dac99646579116223486687e12302316c5bf431b8fc20c6a2a4c2910e3d0c6e62d8af085df1a340ab42dd801e0a1e301863e81831e2c060422b90b220b49e140c18c06056c13e83cf09d6081c2a483f703160df40608346817b0274150400f901a2ed400780bd079a1814a0082070a92062c1a3878b02b609f427583f706fa030604e822b0d760a8205ec287054e0ebc007880d05ba17cc30183cf278e1e2c0ad827d091a1e0c37486570e921f445158a9b162e073c1e183650c1e499c445888d0e6e203c3eb87e121a20c6ca118771017a030436982c104760bba16ec2dd16550a1e406800f050e294c5bb878b230a14c45df943916010a1e0078287001e203441d83c70e4a0b76541878b28720b7241dd36515ed2036450887f09fa003c40693c71075203600788a110fe13f428084f90ed20ebc8be86d711ae236440688591146183c2f785f5114a0f34a008549020603fc1038159013e047c05d80d9009e4f94552815b0d7a1efa452d3c71539228e9e38ade914321fc00793c711420a1e1e686050f160a1c3c148a1a6ca13f457c84fd0bea183c4469495159122768eb81ec9127222c88b87fe911345f45c89439148921fe444800f10fe4f1c55b92c1110921fe4498889001e21fc309888d21a2180c1e7878325820a1c44ad17d15e121fe309888b219a45fc43f8a6291274614444c78b001d221e1d88a92906b45f45c3424f86a20d4c1ce831f0642093c126819510692216309888d0fc2316c5b9487f8c26222c866917f28722f8a43dca6322fe289243cd2ad152521de04e81188b372be462d8a9c8b33166c2cc4287850e3e4a0d1c1a3123d035667180d48d57004435544c1878a130211fc015047d21ce020926484fb1e2c13e47ff89fa1ffa3bec6e10ef90ca61ee832890cb0ab444946678cce3e0a41fc2d918491b561e08996835f06bc50044b786ca47da253c19f290d10061df83c11601003e2538c010daa129c200800f09fe2f1c1df886514fd129e36a800f0a02100427e8bc9077e2a041b583ab109a20cc26c8b9f096e17d4a0e8867107e2b7a200c4a708021b544398bcb15062cac1df85f510c521ce25384010daa17cc43983c110c617cc529908922fd21ce5158b0110e30efc431486b878220aa253c00f0daa1004253886710d317d4094c1290c1d219e27e8b0e90570eac01e44a79056003a200c4a71802))) (q (q (ReplayFast.packedGroup 6 0x1e540128a4105de28a2012c789077e21345108a1306220c6c012835f1f8213045238e7b05d10c6e2ff8789230a0f5452487850bf22914374849b22fe3864a4a87ea8623023c52242ef9432316c3ef90cd22fe29da174ca7b1492261452b42c9842a1e1a144c37b0545093e8a1920125dd08363cd86a3243a0c0a0e6d1eb135105ae8278e31096a415a0a0c08114c90426091862681eb03d40078109028248a4658862f0c0e0f6c07a800f039a17a41c380b7049e12a20a0c0f50032003c60285f112aa222c446888f104221d486887db0f4a2b1c5f0816b19aa1d341b284b716c606ac0a0832f0afa1d9c330845904e601b4453410981ea0064586943917c103d607a810900ae073600786090b7a00643a18f8f0e7a300a0d1c639034503d600c800f01ea073460241df958e050c60141a38df6098a084c00f003203d40d1895517da0eac0ef888f0f4a1f6c2f8836b09b20efc0848bb483bf003c00c80f5034607364aa888b219a2fb4a0d8b0c834730ac57183ab03462cb461f85f309b20efc0ab8bce81eb03d4096c78b11e903d60078019180a255444590cd161a049c62e8bb501de1e2c37f80f482530d1497a40f5815a227c4a54091a6ae0fdc1c9833d0601015e18a82c901fe073421c808107220364110818d2711006607a800f0032015c303805d041a21342388bd480af015c02ec5f10351015e1d3853709b20f04013c4711661006600c80f5001e009c02b83ef0c0e08345b94057974e0eac2f9838d0af61362013c0270be2183c44590cd28362bc2013cafb0a6e04a200cc0570032003c15880268033003c01380570c0e18241db80df258e00640f6405780ae03d4013800f0be2183c44590cd28360edc0ea83ef00ba2bfa02bc027076e03d400780df01220f6c30392290c5e34f40f68057025a011c1449006812314dc1db81d5063a017615683d9102a21fc41680910dfe4e3418080ad0d5608cc8ed865104960404016832305f1009e17780f50756003c1f980270be2183c446888f112e43443ed87a5106e2d7c1f7805d06d6211418881098c0e39cc3a481710eca1d9c31792290d5e196c084816306960cfc0c681ab1e3e0ba40ef405d81ea0bbc00783f3004e0fbc1d585f10c1e225c41b8b5f111a1f84864813d00ba0dac2f8860f112e20dc44687e118b6223c3d290d1111621d43038e7302ae1d2437989710eca041c39b8e2501e6058c2be41578c0e39cc37f810705260d2c712405d8be2183c44687e1219204f462d81cf111e1f6c868888b10ea445c5bc896706d6126c691881d0e6e0c6c07981ab0f2615f402e874b02ad009e30383350be6009c446889721a220dc4388541020e38948be84e30dfe39cc18193f122650fce17780f5001e18241fd85f10c1e222c4468897219a445c3f090d1106e506c2cd83f3108e13f462d90c9276624ac431813d01760efc691922d11261cdc25c86ff01e61e4c077811b06064fc408a851b04a223042c385c120c50fee19a853709fa4d8c0948afa870b1bec01a42ef85de003c07a8385047617c430786ff07b20ab418280ef11164334a0d8a930be2183c44690d1245a348c44590cd28361f84a4a90c9276604f42588b0f126a216c39b80f285df003c07a838507f60fbc55b85f1039e183c44690d1245a1f849d984b11cca1484864813d292a223c3ed888b10ea445c5db898b063603cc1b581ab0afa13c43c9805d05dd0fee2f8860f11164334a0d8aff07df0eac4504385870a08ec1f784fd15ce214c5ea43ef87de17cc3758bd487df218c1df8bba870b2c4c0d18acc863b15dc43140f3886e10d4079431b82c615c471280ef0f250b762fa81a98f4645f207ac1a9001e0b749e380f5173211c461840f58be2183c44690d1106613f407a42dd8352003c16e831b001e0c742f8860f1116223488b90d10c5e03bc303815b0dd21ffc41a431d8c5e03bc303815b066a1ba441142dd8352003c16e831b863617c4307888d0fc2434418e8aae86372b643b48b9885bb06a400782dd0be2183c44690d1070a0c6c1f784fd0d0a50e41f9d17d151d0fbe444883a870b1e2c2f8860f111a43444458875219a0e1437f84d30e9220d444a816718ba15f407784ef06060d2c78043858be2183c44690d1070a13f444a8127110a2ada1c2c5f10c1e22348688834866b2e9c3b48ae685bb14dc307888d21a2195a144c72d023e1b8436e87150e12098a127cee31941078e27e860c835306a4007936503c60a2415882dd055a17c4307888b219a02b4077824e8513078c14482b181be0edc91492c7200e2272144c6d307f5078e0f18bdd28722c2411dc6ff1231078e5f985f10c1e223c3d287db111a43443f0888b10420bac5618bdd176205ac66a84b70e9a2d8c62c8737035600cc09e873b065e1b4405f823a835306a400781e317e617c4307888b219a03c40778107049f317458441e383520ab41d986ff0f164ea4a1789a1066906a600781a903c60ac41ea835907dd078e0d4838507e60b748f589a90be2183c4488851111a434443687e111162b0c0f18bf1292a50dc4b08c5923c62d8c39a8763034e02ec25c8229044e1b3c233824f17d60e4428d873305110fce1ac8634870b003c1f988a28353003c0d493c70563182496386f50b7a156a0d4c00f03520fcc0d483850561078e0e7851f03c6050c25742b18be2) (ReplayFast.packedGroup 6 0x22345d787e103ce02ec360818c81870f74061842502520e242f9922902ee058c31780ef0c0e0f6c69e8cf912f60cbc06a822127ce120425684fd0c16222c88b88750ffe1ba4650874921d211c45c444ad97c2300c1af84ac8903301441c8c0e865f17cc1df8acd15822b1c1af874d09fa0eac305888b112e20842e38837065e0b8c1f0438999f22f8c5648c0106be03541a08b8682530e240944425818648a431780ff042e026c0bb860707b634f467c897b077e0ea421285f3090201ac08f84f9281a18441868897106e24ec1f18b4b06b212ba240c3bf1f4e1e74185835f16fd10966058be3062b17c41af879c825348a431780ff042e05dc30383db1a7a075c32087a3043e1d441dc90cb0251030e1df80c3062a109407a8a61142e20e42388a65258e28f2212c3150be614543d2831f81c2257413d8047023d0c562408a6315920dac19b8fc11811030e1df81cf075210942f984d911d20c540078a6114ce13f424d802b111622343ce88750fc243440f390c91a4620e406180bf0ebe1cdc4138523028e03cc3e5885b000e15f218ac51507520efc26c83dd082629942f387a714ce25547d3879d111a0c2c17587e1147a0c5486486e30a4204ec18f818927111e9e1d484d9082629941ee819105d61e72212c3bf084a120607a8a62884b0ea430381d714c60dac51c84d907c630242f888310bce302c3f090d11af2432469184a3094a04ec39a911b084a108c24047a590c6285a320c7a3077218d206ac1e1174219040a485cf01a91d1e3a38aa08f47145407193eb0e511e5618591788eff038c371935f13791dce914862f01fe085c04d81770c0e0f6c69e87678a2a087c08f418d8c0e0f6c69e92290312087c31780ff031a1d4491b4765813a047a3a8c51519421c1c836811e860f143c183474b8be620aa3a3c515258512b63a684ac87f30fe457247338be20ef41d5835d00791ca628a80e30dc63ebc4de46f3809a011c08a43df87820f7a31ac1d707b6462491b862f0c6a48a2375c11d022a145407646d38b521fa2368c51501c2046a360c7570ea21ade054847c83ff0f1c0ff44f5a7ce054427a46ab8a2a03849f5446f8bce11ba351c51525691a163c586ff285e0f641fb91d307264e3492083008c67026c0dd86328d071b3c290429f87a60a7a23ec4dd22ce108c23e465b892a4f3c5b44657802a00440ce465187720e8a31ac2f71e05183603b916100b51816a138dec8b93015421542739bf242c413990088b37004c00887f0813f004c5ce4097813e025c0164587a00e47a22c1c8490bbd15ee049851b0b5e1a0a2bcc0350d6e2c6a2bbc51b023915c608094048aa30c7c0a593888a870c3c1858b488a43087c2904541a3de3b8408a453f814a16d40e54537877a14fa294c4331ee1148626e84df084a129401645178bf217ec6244089889a0222278c4310efd118e156846326f908162d481c482fb0ab427840d581be0d1c102817d01a9118e1db864101be07b423181490ddd13d60c181c289e33c8c49883d7020e05dc0be885d00d6118a25bc24712be21941b984b6895f18bc9148cf909d6040c07f8177095d138e049802c896f041408084af9ebe00b2231c0a3022910de23180630b064a52191c30d064510d62d492a487f70d7c260421386d22d5a108c21104261f5a1f9c11d06b70d6c08f43ef8bc21fba1f6c3b1142d0d6ea1080b102150d1628f8542867f147c1f6433592f20a82162c6d7058a45f2191c36907c10b1616288d681230f243c586ff0122134a18ec605108509260828c6f04921c3c181402180424d940108a6914c214749dc87ef0bc2285c51e8a65018a1b5c69f40318ed228f2010ca691ffa0082012ca5b06b628ba010ca6114d20094010803083ef0ec470d4031a6fe28640e7878903ee28a49d69237270648a42f08a770e92058c2c68a79093629ec2fb803083ef4dfc50c8a5103ee28cc53b917f01ee1fac3f08c5901760c44535837f19f90c462ff87890a3a0f544ac878503d61d443ab86f70e421f9c01a41f78bfe1e249bf8a190762147453b849b0bf645fc07b87eb21a207dc535831d14e613ec70c84c719161ba453d877d06221c7218ec5ff0f120bbc03386cf14f21cf43b941f78bfe1e2428e83d512b21e140f587510eae1bdc3fd872082d732ec35f402194d200940108a4d06520e045178789061a409a010c1f70f124dfc28e8021017605ac5118a11077e343ca0e86cf06be1c743908a270dee1aec18dc21512b105ae06d82ab0e8d00860fb87890a3a00841df83bd149e4eb48c2862b05ea03ea010d37f0a3a0c6c17a831d0e3a1c8416986f70fce00848a8829702d50c7636786e10dba43c4010ca2500420baa18dc51d143a0bd47c484fb143507de9bf831b03ee285c9d987df219a21ec526431b8f120eac28e8a63093617ec52680f722fe1fac3f690d10f4e34a43b886c109e90c4636e825a804b29a47fe802485df145c6ba420d841a110a174d1c522e21c820f9c22103e5009653487892772009491b9189275a48a431793830e92163437485e102c603bc1748a751486294c5418a87150a0efc18585f70a3e47942bc887d10210ba63c49229246e163417782e90e510bbe5208a13148a292452381cf093617dc939888085d31b5c4268a1925e229e2012c02514ea290c5298a2b07fe2a0a012d3b90a3a)) (q (ReplayFast.packedGroup 6 0xf2015cb0d00562c3a320caf118b62c322aac5f3161d122e052850f0915076e0ed85548c4f029420e850f1dbe124c22080fc8c33028c77045dd878e03dc27f86ca8b8f2fb40158bee8b3314f458445878a7a2a4a203c53d080e161c2cc8b090bea183c2cbc88d0fc2165a2ccc587080e2b5429e8a970bea183c44690d1155d165e5c08c5b17d9161e20385870bea183c44690d125be0f0429e819f0b2e3e9c2cc8c4f05b2000a2ccc3a90c1e223486887e1080a1dc22cbcac722fa2aaa2c3c4070a7a2bc45868769152515de0528576880f14f42c385150f6e183c44687e115862e04203942286af0f541ab45878b2e17d428a85870b2e2aac1d591ed061e1d1a2cbc53d1526145458785f30b0f183c44687e1080e4eca2bec0a30231016602c93350e811586376923682ff05fc88745558bce177c252846e888f14ac3e44181a7f6040c07f80fd030216a41f58527088d14f61c68018827f203c09f453b8cae508489680ec893b12a4677423da66e1c7210ec8c5284908462ee823c83f710cc3c94145919e236486687a9028903063f080c083cb0f14061414583f6030686681d103fa08440604007a67a070a001c3c1076217d40e8860f25be3fcc44687e121a214f40f281e701821dbc3b88003028a02ac330853b000e2074455849d09361b620c8c3ad0bea183c44687e121a21dc420291ed284602ec62d819f0bea183c44690d10ee21b3c37f80c30322104c1e285150e023064686871b09ba19c410e42db8c0639cc3d586ff192a1c6c35c82da818717d4307888d03a20ec4209853d01850f5e54783b107ae104a26cc0512721135e2b6924b0d3e125a1c5c56d0716492a268cc510e3112be03b8e62894316bc94084948247048c333884110e511d60cb8ed488e332ec7ea44258a2a0cda1ebc5f315f102e61598101094a034c05c438b8d52167a197cd2b06050b6e1ec87750e9e0b6a18bd14125010c5622b909085db17349cb42db99a23322142cd43050a4984821418f820e0f5c6b4818f0316082c10f82da80ff01fc0b842db856613920b9c17314610b5e44d90cd1116255215ec0e30ac1088e6968ff6841f1b7c39041f78136138a0d9c26d0391066688f859881870ec42fa8c6501863fca0c8cc2915aa05be1d8841282db1f3c38f413f854e0c2417640c5878e17d4632860f1fe603dc4468ad713ae1f841d880c0815f145407181090efd019608d9367023d00f601e9365018900f600c8aff0bea262c057819f17620f041d58403082643345dc90c703fa019409f8bbb12aa226c0b7803d111a2ebc1ac83690fc22d0431380a309ea2ada09fc06517720eac4c5819f1d062ebca29835f02da20c416b87e10e6a189c6838ab6818b006457f85f5015e2dcc09f8ab7075a03145d8876908262ed45dc81911776255444590cd11364f545d741918bce006457f85f5015e16a429381f7234103165b9813f156e0eb400c8aff0bea262c057819f0782031209fc13f278e2ec209fc0af16e6006457f85f507820e9c2018413219a2ee40fe895727ce03bc5da80bb08ea3c2c27c830f25862d02084c0a50365000e1e085f51116223486687e1218e07f486493b3028a04fc00140c58806104c86690c703fa030e9f980c180ca04240f240af949a03d4057801915fe17d43048fcd111a03045dd8f250706104c5dc93c70a2a0cdc55b40c1949a006457f80af287212345d740af949a006457f8869176101f620e8cdb0716397200cc0c3003201f45d88bb70ee64d941978bb480fb0064304860700fa4f1c3c5815b24520fdc5268ab701ea48dc09686fb02c61d240608bbb0b0e45ac0748425177101f600c80c31761006600c92290c5e03fc10b809b19f213ac4bd86070186075c3048773015e4d949e3878b02b648dc35083f7269a1bec37b80b719761c9c0dc81b1045e08642f6856908423f5403e8b3916a611c45a840afa45218bc07f8217013605dc0b1860707b634f467c897b17e62f745f78bed0e9a13f42f893630c162e04445806b10ea047c9aa851b17d500fe32291248033006431780ef0c0e030c9e3878b02b64d9447a86e9018200fc07a8a63142e28f453086d7018a1ffc42a8c5e807f1e2c47a860707b634f491481990242401c9e38587246e0fdc0ad86fb229a112c31787fd0dd24d94077860919760df43ad823504be1c8c07486090b7a195480690951d763f9485e820f05b601b434b803f0cd2088c3f987f70b2e186440b84a1062e0afc15e80af0d8903a630383db0bce0c541c340198186006452e8bef0be6145418f819115861b6c39486e3137a038c3d880e904522fc425784d722cd006652e801917d906460618b81054e29745f785f30c0e0f6c0eb851523ea0c7c56183b9039e1ec45f884af0c1e06446bc888b17ba341411e44af8c122fcc1c48954863f145418f44ad8e620c920b8c17116523282240c62f0c0e0f6c65382f721963282212cc7926b50e2644683378bce1f84868896118b24ab45b1813b01761cd436784df062b17642f385550ad5063628684d0825317cc27f860a8187030c0c68129176a2edc18a8ab701aa0cbe2388b72862b030c0c68cf9175e0ef44bd8315177504a60c683dd0251063606183dd149a03d40c68ab70fca47d45db85f308260cdc5dc418d8186293407a851507520dac5db85f31ab620ac3078bb9077a) (ReplayFast.packedGroup 6 0x67c11d80bf007a2f741e180c284770c9402c8b09007a2c1c58783c306be1d2a02cc3d5064a001c09981e700b21b8c071851503f21ca468691670d82028c1b9857d094a1e1c3c189790f81079e099819f007a0f1c06140bf8266067c1e080c280b32c2402c8501161901661d481cf033e184c4468891112e1f848688851106e43240f38039007a24d4586935d077e0a1c05f8b63255a2c441f184b909623a0c3b18b1300b217c42918e64844b1ce413441e5822a0b4c051809b046504ce003813319d2037c08f84f903ca118c08a80ef0d960f1c01e41e583ca001c09980d526ca2c220f2c007026644bc06f8ce9023e045407784f901aa4ba42aa860b111a43444408b108267001c11d851b014a047c06d80d1044a4d942bb80ef06b62b0a00bc577020a005c28d80a5023e036c37782ad01c60ecc0f293570796231c17886fd0e161c1c16883a3025e4c2c09984a103890bc61e582ad11ce33242b686b5074d08ee003823b05e21e8c56e42f1800e4d9411d8ad3064a2b7c27e84ab15320c8c97482ad01de02b211dc00704760bc405184c5158d0bc611d800726ca1ca45518ae115aa0da42f9832510d62a6a11dc00726ca2b0c00382f1044e140454992e901de2b240f180f10079089e051823b0c5e48a430383db19f2040c07f8177042e32dc035822727d6522415042f1800e4d945618007064a0bc415680ad01de0d6e96f8a9285e314041ad85f50c16225c41b803d0d660bc21adca8d153a2a440948897106e1aca192c027000d0c8e55d8adf1532078c56e42f1954a177454641db83b611ba16ec5a709150ac62f38520850f0efc191422f81aa0ac2111c5fb1c3107e628a877e831b1b7c0c641e5876639f20d9c5f50a2d068e32181a2835300f45de40458576011209bc137095903d60cf80f4827f0c9c41f402782fa0062003c13f000e009c022819f03ca4f545bf413f808a0e92013c045000e009c54f8aaa808b009c02285b5000e2a7c29e80a50a3615dc08f80b103660dd409f8685035104fe05285b5083a189c2498f2b0931016621b8466808b088c2fa8007027e01141ba80a300b213e40fc93ea808b04fc1118769008a001c5fb86a3050e1fac5fc917f0d0a00f2022c13f004e01141174287875a1f8486894231f161dc2117c223000e17d4307888d0fc2508c3c584e11e8904fe00393d1000e088c2fa8027153e2a843c586851592183c955803d01ee222c56083c7027d07e605d93f3284501662fa8611111a1f849ef9423027602ec0e181f9022901168f7933913ce08b41178ee1008a016400886392469088e003853d079e1e2c955934d0d0a05be5748b07007a08e41848222804f009c5c48007004e0a1c9e385f502de2aaa143c007278e14f401383d6845708ac71482c11c4d08ae7f0861f206d08760bd8187064906ce05281b3120106a6052851b06b615da013c0270c06001c1e7878b0f061d241fb835902b61ba49a682870a7a00f4153821d0e7a2c445aa82f11811064605285af0a3615dc08f80b101b203940e282c70af6110421786b9092d042603c84d6804f001c9e380070a7a009c1d6811702122c4416b93d517c9045e58985f5032104262f88412818b0d6492c402795262b2c56683af26ba233c43a878b1aae4aac5604007800e2e040628109004e05448da80d9022e01743484027818a001c29e822b0e861bd47c781170b5e0b740138b1c822f001c115853d022e06a2115c00702122fb2013d17d11ae215c46c88590dae009c2809363045617d405d93e716450e9e32d871a822f17c42fa8b24800f0e9c00380c507560f042fa841308062e248668151236a431c0b1811717160b5c5bf882b0aa20d64110809309e90e9e00383a58a7a2bc202ec15118e2045c8da8421019e0392003c00705ba001c084853d00b9045e0a885a90a4e07c48da81c7038a0e4406780930c6501768be88d910b200aa013c501081e1a2c2e284ba800f001c08480c5004e14f408481171619009e0a885a918e246d402880cf0d2203941f540078212031429e802702a2001c02e91b501760b74995917d11ae215c62f8b3080bb0174003c109180a042429e8007080217c41d387950079001e29e80c50212009c58683c107b217c40a883a703e246d41c8839301b21bfc0568883021a14ac09c81630daa0d6400341918826303a013c109004e0b7408bc5f50c1e223486888811805009e084853d161a009c29e81090be2183c44690d122fa2c32084c0c512ae042429e8631074a1edc2098bf082130314318839312ba052487180e112ae17ac29e81170782064407786ef0d9613e4084811f01264e7c085419189ca00b40498114822f14f4578853d018a255c3188393074a25740a490e301c2145408b86ef162200f429293811061045e27284e3022d031606285870b2e171a062c5990b0e064406284070b0e171c2cc819123ea145407781050bce2fbc31b8beb09fe04a4365888d078a43445ee87710aa21a0a0c8c599080e03bc32085c70b0e06445c045998b0e1662320c5f5007a422468145c79586161e20385870bea03bc96e45878b0e171c29e864110be00aa2e3c5870a7a2bc428a83a90a7a2c3c2f98413162218dc58584ff025222343f090d1276648b405d86cf0586368a2a8c1790aa1161e20380ef25be161a2cbc5970b8d031629a819f018a)))) (q (q (q (ReplayFast.packedGroup 6 0x181c1c68cf907b648a431784810c6a1dcc0bb807f01fe01141d1809b02fe04dc93b863d0c963284254849d0e1e1c2c2ef811f279e13543a080f48077000c0cf8b15159e0f042fc83fb17d230341ff81a9007a00ea09fc07b165100ee0848fc1018100060018001182617fc28e87890c4a362c01d8743181e19241748c0508122ff2000c003040e082c5c68001162a05f467c862f044e06a45f480ef16ae0de4186813e8003000c2fc83c10752067c3d18c07047605140608237255a04243af82130002303428d9361116e2ffa11dc0030752026424d8c0c846f000c2fc83c10752067c0a292ad018204243af87630426000428d871726c230342948bfe81830f041d4919f0daa03044174213a7d64b0c05d80ef18b246ec649420b8f12147401d862b0b661d0c9e28f891f561cf49b48c0309f63022103c003159e17fc28e878926a2362c01d82e90e862b2c56383551589071e3ba828104b5063e00192430bb504c63ea87590df604c206bc1511a0e4f9c2d48c7109b2438c0e28fb301ae0392073c5e902a2149c9f385a90f9a1a4433581c7030a039a0b7c60307b239cc18082b504b5055e2679302828318140a0909d08ba41d20a0c461277904c6122859e8253000c5fa41098006084c5fa40f580062ffa05fc433212900ee2db803a813317e40e8833e807b1bfc1ec824706e60c4c88a83010eae0acc04c8cd080632204013d1a9068900660018c32800f0e3c1034003800e009c30380191ce61bfc3a4803d000600c428a80bf02ae041c48c82931c4a47d411b8163226603d40a0818e81eb2f9c4098a66807b009c00c86ff0c0e39cc1ed80070006297407a8515017e041c05c829317e6389410581412265009e00180bf004e00f40848a2516262c3c20c836b0be62c1c1de882a8213000c05f8027007a17d41e08863000602fc013803d078217d40038a6708320bac415403d800e2c2452e812917e5009e01e81090006009c09883bf0aaa218a084c5f502620efc43185f5077e000c08493dc8263001c58483c7000e319407b8bee82531064a1c8bdc822f04c40ae400fa1e60002003d3c70f16001c6898018800f1e2c304800f0f564d940038031017e14545c58b13159a0eb47e68389022d003e11d878b006204a405f83cf15e22c4c8c2800f02dd08ee05f8003007a1e2c11d83c70e4a302a11dd185001e083e1be83f683fb1a7c1a941fb8bd24a820f3d1ef267207ba007d34d279a003c13e85150d76083a0f1c0b70bbd050606e887682674d3434241298766145402c80e30dc626f43e98d0d0e420a6c1f84127845a027c2a04105a28a4cc403d8202817f17c401880bf0a7a183c44690d1020a03849e381291612059ca1c8f25024e4c5c5ee83bb070600f4077876f0dfe0c140fa86f4825300c408285eb01c202fc29e85f10c1e2234868888b219a145439983ab2836348c9168b070e6a1b3c1ea935d1f2e343426f8b110846176425186c11a760e143c34105820a02fc29e85f10c1e2234868856f00621454001860902523c940938383007a1dbc3b886ff0d9e1c743c58ac3066e1bd2094c0310a2a000c3048a93110e0cdc0fd4105817e14f42f8860f111a222c86680310a2a15bc001860928362a4c3d88337162102fe0188515000604148838a1707da000c2f8856f0062182405f4105800600c428a85f114ba0414070831f144a0eac96f80ef021200f405c86ff015a0464181839300e6104c0a08eda821303dc53141058006297401885150be215bc3048a17075202fe209895507122992038c0e10a2a1b44037811e8063000c07a8a6100e24d949e3800301ea00c450b4071800603d452e800300e2003c07a8a67017e0b5c52d40bf817e000c03885f50dfe0f04632882b01de4fc419440bf800603d45308071000603d401e81e314c501c6038838d000603d4013407181ea000c512402b82063f2c038811c804f006451240178d7a454a001c007004e000c00b8105017e009c003802b0bea0ab400180a50dfe146c056829501de04242da8c6507060f142098c18820b02fc0038027026600ac2fa80030a36041437a876b0c1d02fe05f802a820b0f4415680a50aa20414094402b800e000c0138017000e009c0be8b09000e009c0be8133075207ec003802702fa000c09985b503ce2c1c183893b22ee00aa0f3c133000e05f425b8e831626255444687e121a2478c86492ad2616325a084c2ad015a1bfc1ec81090d7a32543be84970dba1f4418b412982320bfc128806a820b041408080a50b6a03f42a886ef08424ffc2b48499030e501c69786a4804f079c0039365000e009c5848003000e009c09983a9025207ee58786f9162104a609983a9000e009c15e8129162600ac74188971fce2c1a094c007057a00f41df851b004e029409985f112aa3e9c445888d061a445c3f093b3017604640778b0f161a2ba4278879280b320043944045842e016a001c059000e04a40be82d9026601140cf93651616000c5f5412983ce04a2060c0c1106104a60038059004e2c2a02cc00726ca04a402c85f50c1e222c88b90cd000e0ab405680ef25be07f41e28bef17ba107c20c872917e607ec5f64129800e01640be82ad02664d9405680ef16122c3c094888b112e445c41b893b160e107c20c8729162607ec5864059800e4d9402c40c3865615e202cc0590266) (ReplayFast.packedGroup 6 0x3d2140d3c5004109ee2e08f4c818317ec060422f81be08bc378827b05a509462e6943c847f0d845ee422386560d9c09441ef874e177418341e78936088a0e4c42b28b610a20bcc1dd051a258205fc49b103e2e8a01ec51b01220f4428a803d04a6091c12880bf02f21c5438787170ae201140ea81c9060a15041ce839303e21d0c11f802d085205248c686811095072628a8091017e01141e881790e1e15c438b8715007a094412382530a36043c17981c927ce45cc3a185d30b96175469d81ef03ce1b343cb82b682f31bfc0488045007a094428d83d10ae20a14182839303e208fc2dc802d029205e414081ec850b1e040e4c33d0696072205fc09108c6011201ec09107a200f415690ff096e118c17f870f0e1a00040888285064500f628d829d007a02fa14ec09101460dcca0b8045053a1aec27a823500a6345a05fc3d1234e024428d820d07260acc02292a303e213fc3a185b909b6248c16b82bf017e0cfa26dc113037607b2159c2b307260e740488d4b13ca00b411f8044807b1c3c38b803d060604444a3832a839304440e181c901fa16e2256c6e70e3105fe346817e873f146c1cf448192460caa1f7d37b02f90f162c38000842711342564187830e1d4c190921b04250c4e18983c50ed20d5218bc3ab075e0d5203bd22900ee18ba073c12907520c1a06bc0e701ad0c561c684ea8207146c05382f50d7a047438f8721020e040c24f87be82731cf493340bd92860c542408de28167027498c406187960fd41c89353012201841079387016602f42f185131b164eec2e285d3032e136c09c821e817b02cc04883cb041e0fd41c980bd014e14647ca811d062e50ca05ec51d01790e568a09142817b02cc1e583f50122083c9c3806107260fdc7d8911d0a5e02f48a483ef0a52182a05ec11f072a0404076804f017a1ff42a4452f87960fdc1fa83930122083c1ca806107224d4c04e86ef0a5e4d2c0cb93888a5f0f2c1fa862b07220fdc2df852f24aa38da1cac2ff051e0472059c3cb07ea0244107938700c20e447d8911d01664d4c05385191f2a047408f81970202014401680ed0272174c6c540b387960fd4048820f270e01841c8935301660e5405c85e30a26362c01693bb0ba64c7a1cac0b3012210ac214863d0c724d2c3ad8e3681670244107809d00a24e2a030c091041e0f2c88e80c90bc20fd41ca839307ee01842ff87ef1b16182405b82ff060a0a3c05981148a931524180460b851a3a2a304c0c90a964d3a302c3bb22fa0eb21b6c32b06da0e9a066c285266a032e0668a7104c2032a2fcc03f241d17d67c28f7709c63e62178c32905e21da417445f387760c1c3b483ac896b12d44668e0d0959158e34e93ee88d311a42b1805521a517c62e1905a8bbb050c1d240cd819a3fda2edc239035109ee13d81e08b9f25ec02245379dfe38040d08ec0890311546fb434f91f2010a18ac4610629085610a834e85330a4c14c84d509020eac2fd853688f311e4469400993c200242d14025804a2972164c3d5059109a606482688257173c09588c90c9917667678d9b03423a1211bc23722a1173e09585cf08ba113c6f245cf9bb2115c83245c7967a4abc48541ff81ee44ec0ff45838742160a2e2c5cf1fb916be00086f4801300249e545a7822218ba13dc05304f5140e2818dc2868f370c81784592069099e13386010bca0b1c0a783471b6116668e287908b2f147407d45878b5a4dba2becf511b36069c742455b8b7a13fc2ad457b850e0fb407b81a88af315dc1d341d38f3e074a2bbc36b025115b635e82a28aab19c433b87208a8714e43d98b3a8a7b13c427e83e28a533dec6d084531ed5148e1498239088114861d5939a8807100c207848a8a2f038c37193e8890f121c025842c8a0f117428344f39c6a110a079d495096203cc27940038006335a284c0030a85008600180208a0f000c5b24505800628b2280c003220513fe001924289fb000c6ac436380060d8a278c003198d13960018cbc89c7000c4cf44e18006292a26cc00316f913560018b048977000c52c44b980063102256c0030a11128600185068917000c625448180062f0a237c00317d1119e0018c228883000c60e44378006310a219c003166510860018a88883b000c61a441380062f62204c0031759101e0018c488807000c61e440180062cd21ffc00318890fee0018c3687e3000c59743ed80062c521f5c003164d0f5e0018a7c878b000c61643c38006309a1dec00313810eee0018b8c875b000c60343a7800629a21d2c00318210e8e0018c128713000c545438580062e521c1c00315f90da60018ba886b7000c5d2435580062e6a1a9c00317550cfe0018b708657000c5ab432980062cfa192c00315d90c8e0018b608627000c56d430780062b3a178c003154d0ba60018b6c85af000c5b542d180061412160c003188d0afe0018b6e857b000c5e8429b80062f6a14cc00317ad0a4e0018bc4850f000c606428182260712134c381135209162538e7e811b023414c423b892e125411bc5b125fd084e3a1868884171b848fc40fb8bfe18ac07d8628840f1e248c241938eaa1c0a0bfc19319a20c120bec38f1e21051603a8448826f384c15f82c11c450116000812880773fb42b6901a8003000c01d8c13007600045668769278a301201dc0010576082c1dc803b03ae)) (q (ReplayFast.packedGroup 6 0x67c0618003060e0ea41f28125105e433409e80f3086504f615e90ef09b1039e03e8cf90252031c0018039033e0c9c18383ad01860494073876909b1039e793836922fe1fac073949505be079a061c0c300fa33e409480c700060c1c00081091d060e62061c07d06e6028c09480010faa180c0c386f70185031e09480c700f900e6094807d0072031e20c8000807301f4094803901c6145436d86e30a2e26f4686867f05921bec01a8187000100e603e8cf90252000c25583070752067c1938125027a0da426c808f22fe1fac3f090d101ce258462c92ad0ee20aa436180391ba61cec06386d8827b01f467c81290006067c19381a901e703cc1834125800613541c180f38a4a0a9c41880e78762073c3f090d10f72258462c92ad26b600e409281470e6e074a03ec0f3071a15e41f6841901ce0c1c03e8381057e04a48cf8831027a1094010413d82d20e8a03ec0f30af20e3437f83ed08320c1c20f93f1036603bc0b383d7027a01f20b3ccd9233d01f637f838d060e0ec479f807d07d60fec18983510a2a107400c8f37066e13b43f58c5c80fb15e41d8865907ce0f7c4178831219a43443f0896118b204ec05d807d08121da421283fe80fb506c1c18f390ed2170403e83f0827b15e418383b107d60fec1aa831306a2059c1da8515083a433419b8c5d0fb203bc41481aa820f0e0c70e840881e715e407981290006039c0d483ed168a0a1a079c129074e0c1c0739229280218bc2ad816301de0ef41d18287020e17dc8788d61283a0f8c3f18737105e20c409e8425222e1f8486880f307590f169f583c501a2039400041ef8e8607bc06484ff1d3505c63a181ef01923ae203fc07f099605c2260cf6d1eba11447bf418d88a6423a05cc607099a1e2c0ad829d031a09f2038c0b912ba01c404044bba5260192256c223141d0dbe65d8ee309590c4691b870f1941091e1b78247062112de3c587dc88771a3c273843a848b032412244a18aaa505211fc4571b1d0096012823f0d8d0ece8aa838f224d0e6627f8d6083b34dd41d9839903b1125e24b84a0896b37a42278df286370c6c37b88f8894336446cc84511b2512667b38f7708a23e6224bc4971ec2114c7b8449788b203d47ad445f80a204aa21dc45f087512562fe8d7888bf46cc22f4487802210b21e0c8d30f3604721abc3c1077e0fc41c682bc86a3050c013428f87aa0d5c1a8828f0701111e1478291017910ce8bf8368804f009c9ae43ef86aa0e14204838309822aaa1d7c3b1075e2aaa1efc41d08660f7c24543cb8ec24d248f841e3a452462491b862f0786078a1b8c5ad0001098684990a3089e41ea0ddc399071e0fba098c0a5007f0cac01f81b5038204c401f80930382121c0dd874309fe42d48db87c503260984849907b0cfa113c01e90a2837700fc049837103761544022838b844246d201fc1c1065602941bc93651dc200fc3a184ff090e42d441e8260807f0de49b2832b038206ec01f856907960e2c4f592470f921a642e9815a879706ec0e085690126026c05282551af634ac1e586390ae210ac22381f687173b848cb403f86560de49b28ee1007e34ac05285f9232d06961bc93651dc2024c052832b036a07040dd838b092e069424a803f0932450c6a94499807e477c64c859e834b1d0c27f81a51fe238b224bc5f9092e15a429387c913d5125e770874309fe09867f1900b04c240e224ac5270ace172c3e3444d89fe3d02045c44d0115117e22684a0882f113420b443b889a10ea07ac45f01e9122627d80f488bb117407a445b88b603d222cc45901e9115e22b80f488ab115407a445388a603d2228c45101e9113e22780f488c3118407a44878d6203d216dc19105b5076e2d481da85ff450417f421587aa08520ffc5fb03fd119628e835482df1bfc0b7426d890609b2207c45b09690f469818598806f00dc283434f814e15b2133d3db069d05260a4826680030f7400043c581b61d92099c78b02650f0e2c98532832719c424341918c06064a03ec50d00f9017602e819085b7106416d43758f12242a1aec35d16950d1e07a850322e20d1a1b6c50909b20c341944299853212ea0edc5270f4248640bd81da84db00842d99170833709b40cd409d813a0254016434b8dde0c0a029c05306961bca1b3c7452285008e011801d02150d860e1802105d626b21a5c0db22aa027a0a0c141093203d2134c1ad04d10cfe8a892e7098635e217fc55f25020bfa188c3d1231d041e1df810703510c16243842f01c2047a030c78f00c10b5e1be82bf81921d0c27f836d03de3a6a15dc52d01510a762e18743019213fc0f78eb8810b021407a428d84460e9a05ec497017a03d2095c495025603d2142d40f01e905e620780f5850a2fac15d80f5053a0a34562846502f10aee15d8b0b01ea2fe47fe87df219a45fc5d942bb81ea51443c68e37057616349b742bb8f1a0a742cb42b7832e170477d429d853a1e2c9608b82853b0aec07a8fc306ea0dc45a7829d01ea1e2c2c3429d8bfe38dc1e78ffd224232ec7ea9282851b4ee414293c707850a161428fdf01e90a16146829d050a2eca14ec3bf06160c3414e42b38dba1bdc38e429d97062d3c07a93b9158a1e241ee829d17be0c441e290e109110a7607a93b9158a0eac3c4835f28a643c441886cf23c61c8414b8f58851b147407a42859ffa) (ReplayFast.packedGroup 6 0x4a02052c11f01b204740e282c700f60c1201fc0a5007d025e3a184ff00b2011c28a851b0b72025c057803f814600fa057c1c5029e1e5c2048443285a487431c82350542120204bc51b0a2a011c00781b52662025c9818429022a195c01e809e80b302bc02385bd001e01640cb85051d9902be0239365008a011c06f8ce9015e047c08a851b0f360f4404bc4ff0e8616e4204405980b24d940944059812e0f7401c80df008e01645d08ce9015e172c08f811511f2146c3cd870d0269016604b8047001e16f402c85150a360eb401083d120fa100c0bc8e1d1621016604b83dd0072037c05c80590566011c2de81a3075a04dc97f855505a610bc1318705199504de15981a31956263c3f3870504c502e604b82b3008e16f40d183dd0072037c00781f907a2110c1d6898f0dc207ac0ca826323e60c8438280a1017a30e41474097808e0f7401c81370af220b400781e10276000c1d580b907c6025c4188b4510da2c441a28400826f037c67480af023e045428d87170f3604d61e885b905090356001841909e102e67e08412812f3f041604047808e4f1c30183cf0f161e0c0ad827d091a025c14e82d70a361af40538555025616240a040978c0618fc246878b079e1d0c27f800f26ca4d341fb9121034a049c24040478e8613fc0078047012e00e420c80e7230a1f543e186fb0dee1c2c3838035017217ac1aa40b9804201740a3824f0d02074c6748618812f003c04ac4fd02520e942788fc080ff04dc2324047833e15dc023803906f607ba023c00f09fe1d0c2bb819f008e10641bd81290be20eac28d82db0d9e1db446d88370a79011e27f87430aee067c03f91850faa1c1c38580e7001e13fc3a18577033e3d541c08047013e008c0ae8e8712ba025405382f51b3a033c0d0805b1da1025698d81470931011e08e8e57014e025489c85f4801f003c06a83a6801f067c914800f246e011c3bc85790b7a13fc3a1927920b500b60d4830b0775003e02380d50af248a403b800f005a088427f8743031201fe1bd8f54805b00b4317800f021a043c07f922903ae17b403f815900a2025c7dc8ca1028204ac05b92e0812f003c31780ff24520564028810d021e112c2c6849307ca0f5c22e8d9680ff011c317810d021e48a406a83a70b7a01fc05e813d24f23ee2016c00f017601dc914804701aa15e41c6831f043e0c1c01c818b01721394a0e400fa452058c02380d50af20e9c09c80830b4e025c18f83070072003c26e86cf16c6350446a400f8b4e18bc07f922900ee15e41c6860707b6075c0258193005a0c7409a85bd01720cc4272871b1ac21dd40074097827218bc07f92290c0e075c0a48fb90ac2328437b81af02ee30ec04b82f5026a001c24e41af8c5e03fc91484250b2a01fa0bbc14919421bdc7dc81390b4e18bc07f922901aa181c0eb8177093a04d404b8124829304e42d3862f01fe48a406a80470c0e075c22583c30eea05240bb8039093a17b431d86431dc625940c586c9013a025c35f871a82ef001c05384ff0e86170c130414993d64c5440d41398c5e48a406a838d023e145428d8311088a1c5438b85c3239e0a141a3842707a24b9c33d84291b4a09bc115832881ab181c1ed81d719f24fdc914862f00ee01fc0bb80ff03ee03541e18ee3197636b43b3849d000e088427f82f50b72109c20440d58c5e03fc914817703ee01dc01683db27ee01fc1888fb908be047a05cc41d08820fec3a68138808f1e2c91b84cd0c0e075c47a80b92452011c1e18773249a083c17a829c8173011c3c584cd0a2a23d43b980b9053a0b5c1fb807f0b7a1242023c4cd0f16181c0eb85ed03c500961098e0d082d001e18f8025008e18042f281491f6e0fa406c80cf042e001a023c0150412009406a83fd008e3cf41dd86d706ae330c21b40478b421132012c0470042133411184ad01be47bc06c838d099a06bc155808306ee00947984223808e037c9dc8209871a0db406a41af81be47bc06c838d099a179415581af06ee363c012c3cb06ba0092023c021099a0e340238015044603541b68a0e808f3edc2f286011b6203fc999838f0486011c9c541af821a044c1048d01035e0fa20f9c80b20b904162f491cd03e503562668128802b0edc96381e11742037c06a85cb0cba484c11783d328020a7c00a804700aa1cb408f87130a3616ec0828284884b044498d871a8847412482884531b95107e704908308a6426a204d07b2126114c6fd43e5a0d637b4229908687bf161422143d79b22115c7ad43bd88ba366a1dac07d06fd0ec638f813f02550ea605390de860b124c05e867106090e6608e814703a601ec09f856308910d5607084ba86a317242a781ab8c7206ac00d914286473bc477984571b0d06360c683098612113c22b8dde861337ac22e9068831b37d40c68f5c83a7074c8468df308a641c216fd0a708ba37fa164c45b01ea37c215fd2af26c21e1a154d1c1010d0a9e6fc8293a0ee03d485841e79b9e117482541d383a6419c22b8ddc83a7117425a41cf9962401c07641ab8c76108c254419ba16e11848524187a0fa429422e8dfc82cf3dac7c4844f1ef5051e9818c3b023d04f6086819a824b13040928f61089e3dc2092c45b08aa3d6a079c4b906b60fc44ed82bc81cf1cac3ea40c386da0a4c1aa8309064500e603e8cf90252031c0738039064e))) (q (q (ReplayFast.packedGroup 6 0xe7431c850103e2014c03f803f041a00f40469389008e1c6402c87770d5a0bcc08a8051092d01663c386a900b1023631c8657033a18b4215852b050a15942e58c6680ff07c40048515010a195c29d82311e62000403f408583864e240fb40738a0214140cb837f013101ae28a83d90dfe15c415a84a90726474c1d0851d004e0e34004851b00d60d8c04280730bd20fa40aa814d101a04141bb834b095e3d4c90e85d70a0a390c77484ef050d01ce1c991d300e50216088832e80e70d8c010837f1b1e0214178406b8a3a0e4c00c86ff07b2009c004851b03e200f492583030222016438c834902d61e0202cc0090a3a145438b894705e100f600e80110079014e1ec86ff0ae203f40a58153007b024c02340198dfe0f6428e8027001214546288db30e2a0d243c287810ba6172c0248cd10cea19dc2b58019007a32ea024c3d90dfe15c428e8027015a4e34664810f0872012200cc51d0a2a002462886ff07b2009c00c8393015a332440680498122031a00cc51b0a2a4cec1ec86ff0e2a1e142e585d3001214741a480590f021c4c00c83030222125a00cc6cf000a314437f83d900320d0c6644019804e0ad42e08552802b1404183819f07761da425c80c107e100260358009002a1c5437086dd0cbe345200ac13926ca01ac28e80a5002a1c3c029804902720024156801926ca01ac28e8027274a0f649c68039021e040407e8cc905a61b4c0e186390cae08ca00ac009191a01cc00a806b0a364af2039c009055a0b4c08780ac80a7002408880f08093002400a851b00920444089828323860eca024c51d0a2a008428d8015243a01ac024849722a2014c195404980d614749b28049071e04e400482ad002a1c3434f80c71991012628a8009055a146c00a921d00d61a5424b871322b9002600a806b0a360024089807300920edc674926d03d9012600a806b0a3a146c28a936500720122004c51d0a361454035801526ca01240048e69022a037c01c40098a3a146c28a806b002a4d9400c8049001200e2029c0851b12366413c8d8c801348740ea80df076e4b1c5d081ed022a17342e580531a6e25e405a937d059e002404b4049a43a4d2412a82571952004431c842b092d006600a851d00ae0c5200ad3650a3a04e400a8111024e01ac00c8131007214040d48f311e3e0b8472540198272147401c801500d614741468111024e0ddc00c857b1c950066035801502260444093851d0a36006402483970376080a00cc2d30e121c54084401580d6006400380df002a049c08a83b701be027c011808c80334d9428e8135002a01ac1da8224802b049c28e81a90a3a04b428e936500d6049c09a8015029200e4220852300320fac07b850106f209c469c89371cda027c7e941498a3a4d9409c8039026a4d94035830d06f21ce495441398a3a04b200ac51d002a04de9b285ce826b1474035832a824f1bfc14a406ba6ca01ac386870f0a3a145428d84f9075a049c09686ff0dee1bec01c8135017e180c1bd82b904520fb40d4825b098e0a1a09ac5a709d60a22096d2c7004d049e035870d0e1e147428a851b0146049c1509151025a037c1db81fb022a1d0c27f931b083d04b628e80270a3a028c035870d024e146c33c86f7008a180c2d4852704b61672093c06b0a3a009c37f92c7008a00e430185a90a4e0662073c50508e901ae28e8027258e01aa04cc5c11dd501ae28e936501321454073806b274a0f64088810f025a049c1a48044824f146c093412d8072146c05f860327b6049e38a871705a6454424b406b80d614740d440e780d614741c681a880d74d9428e803905b201ac11391890b4e13ac38b828880d70b6428e802726ca026428d80e7008a180c2d4843526e61d543a7817b030a0654035817d041607941a481c700b5039e01c84fd05b20dec05f8f311ea6180c17182e51e3e392c01186871ad6502205fc1970a0a170476640998a3a146c90e8099017e039c15184730606042640181a881cf026408481a30a36039c2214109821202fc04c851b243a14741bd8127088613cc1a4874f032a193c65c8952824f009c34e8f650e320a8402282cb093e07ea084c0990a364f349b087dc817f026428d88d3268a38d204cc51b243a1c5428e829503520264087879b088a05f472d40998a3648744614057825a009c02b8038812f16ec2168284812b16dc140405988864abca1684d0808f1bfc1ec85710dde1baa018cdb30eb61e02013c04707460a1c00783ed024e025402c93c7062e009c1a98031013204ec24d895d0759009e013809509fe025c35583a503a217dc28f80bf0759025e0938027012a025c3a184ff278e0424812830f0655049e04a80b9a78e04a2013c059012a4f1c18b8047001e15e4013812901722c4470e848a817312f41f6402787121084010834d004d025602380b9012a1e2c9a68126812b003c01c80948173011c05c812789fe16f40b840b9808e02e492c8044817300fc02c800f09fe1d0c05283cf0f164aac09981271a5a1202052c03906f1025e01f93c7012e047c05c83790306029205cc4ff00b2011c3a1803f012e047c0708399019e047400786bd015e04ac65992ff192a0cd2052c03f012e13fc02c80470e86047c0708399014a06fc06c80cf023a4f1c007837907aa08b41958923067a25e43778fc91c8a3272057c13f0ac6) (ReplayFast.packedGroup 6 0x1d3c3aa80a908fa034c06e80e5049e4dca011c3dd09fa0eb41a083ba803700b40058009004e000c9f3815112ae006c05192c30352033c05d8023038a16d41d6802b09123cda015c2c506d1008e003805a803706a41ee84fd01860de4917846f1a7200aa001c00700060eac1ee803927ce07c40a88957019e060c1c8808506b20dcc06183e110624344302400b80160eac1ee80270af2001c00d83d90dfe00d4010804b0bd2015c011840b00ca01ac8be88db106e0f9c4c0830f064a4acc329406b800e041a032c00707e205a41ff40238756001c27883e3105e20c486690d10045015e2f49127101a0282025c01b00160f742bc8009000e0c1c03e80bf09e214140cb90f11d921b3c64a837e806b002c1d5800907ba009c2bc8007006a0c1c03e833709e24bea01ac01b00e2009a00dc00b075600241ee80270af2001c00183e31062434400d8337060e038401a802d00ae1b04025816300ca175468691870d9e17048ce903d20761c443ae903480cb002401386c107aa1e1c3c186fb0e0e1c2c23e8cdb0642170415f828f0179012e00483dd004e002c2bc83ab07c620c419b830701c2015c36083d500d61e1c3c186fb0e0e1c2c0328cdb28321704025902e80d70eac00385ef0daa0fb2032c0e100121b0437d870708fa512477385571c79015e2bc80070a0a065c1bd8ee4806b002401380e1000e323c2b98ccd0dc6157403586db0dca15d40be839d055e170415f814d013a046405e860d12f24c3c19182150a09006e1ee85790756001c01083ed000e000c1f1882f219a06cc0b48c91080e03dc14d400b87560f740138579000e180c06a852707c620bc41890cd21a2006c00585e9006a015c91686cf005a037c1db858305a9015e30181d50012009c29385e90bbe129407084a3005a028403585170dca02042ac825b0f4100d63018009004e10640c88e730e9e0be401180e10d6d008e01a917d000e008402b83f119d612e2005c3dd000e00242bc83ab01aa0f8c41887e1060e316405d811b023e01bc00d90f1080a1b3c03e882f219a009c01a80650dd21bfc14c8023056200841d6949509620fb4237800b050d01960be8009023e180c003871d0e3620f409387e700ca071c3c3403580fe0da200dc09907ba3d142bc83ab000e03541f1883121a220bc4078009004e149c301803907aa1f5420c875903aa17a437486f70df61c1c2ef809f0352029423e8035095202dc1c0801b1ce2349c18c82590fae0b9c7f640a58f861cd46b340358012009c003847d006a082c079917d0775027e07092fc81330f742bc837b1e61025e00487210e3e047408f813f076202f465985b5249d024e34e824e811b0024961810118de03f40518463011a0f14102408f81be33a408f408d88c6000203fc00709c20e0c675838480ef1c844a39321232d015e1c2917d08cd012e81a8455206100ee1b486d7097100ae194834105d1006676e800f80960062003c0070012015c1c6803b0056003c3c584eb2452040c1fb934d231248dc37d8fc700ee457c803916b197603a494e40778c5e03fc3c59189245200240c5827d0436027435d80b3054100ee03f830700ae13f4003838d001e13ac91480770c5e0ff407f837b074e10e401d834f0b8204f203fc05709fa0e3400381dd0b9e0dec275834f04f600ee1c684eb069e002431792291e9611ec07f818b1e92027411f4007871a00ec046800700fe06a4195830d0251001e01d8007026d023601d8007011a4d940228181031d0236195803b00fe015c1bb8501071a06a42758fed047211ba03fc057079a0df487d403b800e01fc2e7838d00fe030c02b850100120ddc80e808d0076346c2718cfe811b0e3402b846f0bb60caa03fc00900ae003c3c59189246e1bec91483f70516083c31780ff245225ec10b81b5036245346da811e80e74de47e9872080d71b8c2ae80eb1f5d016633b881a808f16b42d48026807b1afc7ea81fc8063123c285401980a2047a005c16503fd0026005851d00120eea005c51d003204a4005851d0352213418580310a3a145425c808f07e100c6005851d00ae139428a800900620af436b802d1c9900c628d830b1e8a1c5c79d85a708f6363422c8f3480334f1c28e8515001217ca005c51d004e1bfc00c800b048e4fc432980c7021e07d2005c6ff07b214741c6851b001600c438b8349017e0f6437f83490726474c01381f1008900c628e800b0726009c00c8515001200c412481050be500c637f83d906920dbc3c0400b80321bfc1ec80090a2a0c04005878b07ee391c1488db30e31002e37f83d927ae4e3400585710a3a009c21c8301001200c438b87811c8e1cbc328403180320f6437f83010496002428a803d0e320d24018403d8a3a00241ec86ff0ae2009c9c693d708720ebc183851b072a02b408880ef071a145401e80470626125c27890f107c64544708882f0706433489f8c90809303f42d481c5043a1942023c3590da615e201ec38d0012147401e8465070a0d7c1f7403d8e2a145428d849722a2387a00cc3d90dfe15c428e80270a6a0e3400485150a360064056938d0602012408786a904a6064421c84b700e6005418940198dfe1474013839323a6006406385e908160fa200cc6ff07b201ac00c87170d350066004851d0a3614541c6839323a601ac0c883d900e6009c37f85710032)) (q (ReplayFast.packedGroup 6 0x4c16482de803b004c00e83bd1f01007638b8009285a0264042856f259a452490e869d0026015c0298b3d014200ec7d090c51c0e11748028ef51d620cb42a1825f04ca1afc3398f0c80270074013921d1ec6004c807802904d640fa014d21d201e00d40889461167a3bf47d0832d00522014901803f0ade01f459d8ebd0f3218e432e9142807f00d459e8fa1243a403ca308efd0052201c3da807f0ab214e475e40139ec6004c676942d2292004476e80f10986023a009cced1ec611b4042803f01ca004c0089143195a18e4213854d01bd009e00e8ddb1bfe19c434e8027073610aa013c0390d3a19c4676942d229248749008085002236dc6bf842d00fa03c426184c91be2012c6be870b249202ac701825f109d007600e8ddb006a009c03e85891f421d74702922506cd009e03f85570262381200ec461025a009c7c6805508da33b400e807f0ab23ac40d094611de90156013846119da162c02a801d1f01015696d85d8807f0d443cb402788c21abc01f909f004e230413988c120124cc49b0846d0f363be47d084cf1cf200a41548e38804f118401f909f19da021419f8fe104fe009c03785270bbe130c0d5842b002600446564027887a487480481571c7202142b78ced0072130c2ef858f0b223e8477c832d0052201440392030f6a2cec0438eb71cf201540139200807f1184676803f003a0444099856f00fa16242c592e71f423bd4786921d00be09fc802832d005220149018b3b02ea3ac40908c68826733b401f801d00fe155c8558131967a51a203fd14500fe110a088c04700f602848a2807f8c72121a01fc02100f6011c20d401d807e01fc26181110bbe15fc8a28443003a4c22096c4610d5e0a4c8378049210104a600483c0824f002474b411b8236115422d8e9c82373aa42278ea0823342642308dea822f0dac1b28c16822b42946fe84572129044e0048056822301bc03f8546821f017415082a504ba44c2068c05700f601e405c80d082131554215410780ba015c029806f0b7d020e041880908c214da082c1ad0489040e7578ea708a23a7a080c7c5059a047207fcd911e42099478440fd8426383478740fba00609ac6ef403180ca015a001c031000503e61038002812b025400140f786e2000a079c31b000503c624a800281df09b4001406180c2000a075c0f9000503a61ba800281cf094400140e58392000a06fc4690005036611b800281af171c00140d58b8a000a069c3390005034607d8002819f08ec00140cd85de000a063c47f0005031620a80028187242c00140c1a772000a033c067000502fe8008002817b4eb400140bb8a22000a05cce7b000502d671b80028167362c00140ad9fa2000a052c959000502866308002813f49a4001409da78a000a04cd34b000502469bf8002811f47fc001408d82c2000a042c5fd0005020630b800280ff1854001407d8b4a000a03dc5b3000501e62d8800280e316ac001406f8bc2000a035c5b7000501963c4800280bb1804001405b8f1a000a02bc62b0005014e31480028097188c00140498c42000a022c61d000500fe30d80028077179400140398bc6000a01ad383000500b623c813f0239003e2ff8002801b000c28991ff0bc6003488984df001e4e72015c0030a220082013c6390859008e7478ec31b0a09dc8d6401b8bbe152c08b40159ffa000a005c50f023e038c6624007835a452c1384003801600240038003002a1e2c062801b279a1c7c2828197056e3bbc35e837c8037005437f81a90df6000c005878b00360c1c0048027000e0fb4143917f0fd643445b186cf0e42008c13e80e680470c1c8688b630d9e1f8462c80bb001218f43f3847d0be5006e9e380148007000c00d80b9060d006e00d800302521e8c005878b079e04cc9a683f71a5a00fc066832a803707740048007002a1e2c099936507ee00fc1f9400b801600560018128801712349e383070f164aac1d3809103520024013800b002a0f1c1d189090fd60eec3f08c5b066e0eb200ac00707d9002e9b28027258e00e2001c00907ba002c001808f0072002c001801500120f74013808f000e0f149f592c3011a0344085804500f6180c3dd4015800e0fb4143800307ba14040058009011e0c1c0138535033e0302001c00b07ba000c00d8023004e00b401a802304be000c1ee800b005a002401385350dfe006c00386cf0e3a00541ee800b000600b4013802304be006c015837900ba035a01ac3dd04be14041d58007006a0c3c1ad838306d2126c3b888d711b6215c41b919f060e4f9c0a88379017614fc24484be806b001c27885208047006c001800b07ba002437f802d00461eac11e84d2805b009c01c855103e205441c583932719008e0058023000200ae00186ff07b20024013801b00160f749f381f102a217a427e80d907220e4c9c682ff015a0c04441810d271214ac016802b0aca04ac0dc87110846079c01d8489075900b629f85b5088e135a015d1b91dae1c6a011c009004e006c0058023060e0174348800f18e1008e00183d90dfe396c3a78191004e002c2d485270ae2006c1ee81dd05e2028c011816f02fe334403c80fd0f7a1744024402380121aec38d86770281006e005802712ae179c00186ff07b2000429385a91cb6014c3de400380360024005802700060f7402281a90c0616a401181db05ba) (q (ReplayFast.packedGroup 6 0x1435c80f30d7a0e0406480470a36015c038848f032e0d82002c00100ca003c0338017008e00c40058015002601c400280a506f60bac0208043000e006e0cb8743048a46b400d8eec800b019428d871f0df600bc00586cf000a003c00b8031002a1dec01680390dbe1b8c054821907721cbc108402d80260194023800b001e019c00a851b0002008401684850cee32cc2cd842e805b004c000851b002a01940078067001600c400b871f0df601c4016812b014e452ca1d838104d1004e032851b0e3e1bec0078017008e00c40058067002a000405d804b01ce008401d8013028203e40cc80a722960dec1758104808f00c40058065001e019c00a851b000203048c480bf07b61c149138057012a34f49889279069e073400382448083029c35e800b00ca003c03380150a3611dc0b6812b19660e7a01dc05922ae32cc2cd403180ca003c033800b016a4a140468705278e146c000805701664d94038802d012a47540648555197604ac8c8803b235a129c0188ebf1d463acc086840f1c1d00ee03280b50a36015c038808d26ca002c00780b323aa32ec8c89259067a1c1403b4031a35a129c75f8e3f1d66138c755401b946e05cc50f400b8016006a012c03b013d006e28d80308027332c8ab8caa80030024018806500f6002400d81c124b2026c0518013008e1d0c0398f0d018216bc0009033004a415200dc09d008e0024035807b028e006c080803d80ca063201bd08f2132116c83440339bbe118483f40238286008a015c08500e2012a014c0190b7d008e08d8102803f0274010401d803e046400e84571c01007e854908f08b237d200ec45502310066004802880270024035804700f6004c00f802300320074051847101d21c2c7b5401d80d60072011c07b00d60024015804700d600240948124803f007c05e85cb008a03ca00fc01f008e006c31c801f001201ac03d8047028a008c015c09d028d008e0048124803f007c92c801300f601ac0048019004606dc051803d0cde19cc01580c101ed00ae37a8fd7209a40ac012c2751699008e0358009008e040403d801900260f5a00fc06b0382007603d8009013a051c023801b02020194184401b80ca025a009c06b008e04a422d844f1ee2006c035844f008e04a400981b71d9606f40cf801d0cde3a040918f76803b01ac05186bf1faa1a64074401b80d6011c00d8129089e12cc7b9401b80d6019422d845d081a011c004801b1c020404184401b80d60194023800900360f0422d844f2131006e0358065014619b43828fd50185005e004803b00a5004e22e8d928017004c03c806b00120074011811f023a02c4005846b09061c8438d805b002e006c1d4801f28ae0dec12682fb021e042a00dc0090035005e3a1930b1c8a0e040e68d47235a414c0f98fce80170254011801d001601e40358025005600dc00b9259039a3d1a00bc009023a047c1c0837d00b60f2438e872101aa4ddc1fa911d1c8a005c075815f006603fc25340338e863a8c748826b235900ae004811d023e00ac02d92590e861c7439080d506fa39140ec801701d60f2432383f5223a46b4253815f1d6500ae0048381039a3d2a012c00900e21af438d802d0255008e005807900d6002408f811d012a008c030805b24b21d0c066872101aa0df48a98e690906076407583c907ea44740af802b1be600946ee402b819646b2012c4b301fa077c6c040238046025403c87431b3a359437a402380d60e0403280cc803b01e4035801d0182032200ec00b001200746c18127006e3a4c23584831d2a3a644058f050037006c067401d8016002400e87210906008c79980371e6d008e0048dc11b7e12cc3318041004900766c6809500b601ac00481a1034e3cdc7638f31006e0e041bd833b1e66007c06c801b898a279a005cf3d001601ac03c865d0192004c004811f044207a402680e1023a484c011805b00361c6c35e801c803702040358079019200ec67680b70035008e04880090e3a031408582f705fa04ba005c0950026002408f800b00260024011805b015a03540668721023a120c0ec80b101d603b2011c01300e201ac004811d0afa17641c0837b06761af400f871b027e04ac06780e313cd002e03c8743002601c40358051009e036c06e800b001204742be80af28660e02005c07100f2002402d80cd0e3a1c8408e813f0016008a00ec381039a3d42009c48f00120194390400b80163dcc00e8f8d0276381c009806b004237c42ec857d22de36dc036843b0e16380a00ec00b017612ac6d38df10026120c07e8dda80173dcc00e813b002600cc015857d052e002a015c013001600ac14b806b039500ce01984ab009100ae04a802a80931ebc88880131f1a120c7b18f0f1e2500ce03180330276004c0458055011100767b98063006604ec009801d0042012404580559e7a17642be826b22de3ca2024c01300423e34038806302761eb444c811f023a3cf42ec857d1f0245bc21d8f291f3e09ac62980b724760b64193860d00ba08041c3803b008a073c298837a803b004c0358411092619c402880d28027004c00e8d9b08ae3e02009c0131ee500fe04e80ee805301bc04f4027803a004c0138de71be211546ff4027804e118422b9096804f429c22c908a803b3e340248fa28027004c206801d054e009c0248e0701ea012485f4027803a) (ReplayFast.packedGroup 5 0x180350002001402280bc8003001c00480010079001e0048093006a004c0008009000e0474095931b0b1203a2003c0650009000604e80010012019400a800509420424007859a800b002402b8003000e0014005840d001200642278017006d002e0088007000a0064005800d20d239d403484e905a221848cc801b0ade163421f86932109002e00c848900150016000858b000900660048f88801b0024068810d000216fc06a800d1876059a00bc009081a044c2478166800f001c00b8075253200243fc871e802f00240b38007002300240088085017202cc61d401180020012003c009004a001c357801d0022007c6fa845b1bbe1abc00e8001003216fc2c48e0b2286489400b401f81ea11848398b3d215e1d7412090ac803302e42214011800e1abc00e80250d4e006407a846120e642bc00887f480331abc00e86a71bea382c22d8ddf0022005e3ae8e08802318e432285570e7d001e0088df51c02001c34e809d061200648b84007802238046fa8007002e37aca1680111c02001c6fa80171bd6007c98d811c803f00940088e01000e37d400b8deb0b1213ca00bc43100360c2405c9170800f0044700802518d637d401c8017061219c4003801b0b0202142ef84a304b5005e01280390041004601280112152007c4128809007d001e003801b010a02e415d80170b45007e000801f031a50b405c9149000219744044011804a3b540118011031a000422e921d229250b459e90030ade02e4842832d205a03ec2a1865d1d4900460128ed508ae2094000809d002100861ef805280233b5c8b88021002202e40d088bf1d59008e22e8025000200cc011802125b6020a011c45d006600740128ed501ae35c400e8085017216242bf924d25ce43041988e3b1fd248740118026804b002408a8187004a066c6fe4025a85a021405c804b007245c2011d0130cca0b0c1994007a29250b400880b91db9001600280068037000400c8006802f4ed41764013800200a2007c003018e041a005c019001600d40328001006216fc8c2820f0012019400580350002006401885bf011a09f42aa80b5167a4f1c35d80c91812298c0118ac88017027400480250032002c0078015157a0efc00083f90041003e00080211ab60064604400b95ae000c0008021006a019400480190b7e30bc8c2811702861cf49ad84f711aa21bc2a2845b0e8642b2003c5bf0069001600480d08007011c018800b00ca003c033851b0002005c00286b90d7a1c140798381039a099c00380390dc64ad4001802b0ec2006a003c00100ca003c0338031002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31899 : (runProg 6 (evenMask 217) (s31899,get4 s31899 0) p31899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h44 h46 h60 h62 h64 h72 h80 h88 h90 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R Z7590 u44 44),(R u1 Z3 1)⟩,⟨Z767,Z4604,Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5617 u26 26) u90 90) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R Z6873 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3735,(R Z7762 u64 64),(R u65 Z130 65)⟩,⟨Z1006,(R Z5013 u103 103),Z1006,Z1006⟩,⟨Z1857,Z6070,Z1857,Z1857⟩,⟨Z2574,(R (R Z7193 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z329 72),Z4104,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1196 u88 88),Z5226,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z6365,Z2041,Z2041⟩,⟨(R u127 Z2828 127),(R Z7394 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z545,Z4336,Z545,Z545⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5432 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2218,Z6750,Z2218,Z2218⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7463 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7638 u88 88),(R u65 Z27 65)⟩,⟨Z906,Z4922,Z906,Z906⟩,⟨Z1753,(R Z5672 u103 103),Z1753,Z1753⟩,⟨Z2478,(R (R Z6944 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z181,Z3793,(R Z7799 u44 44),Z181⟩,⟨(R Z1038 u88 88),(R (R Z5075 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1891 45),Z6138,(R u45 Z1891 45),(R u45 Z1891 45)⟩,⟨(R u113 Z2612 113),Z7251,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,⟨(R u93 Z1293 93),(R Z5260 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),Z6434,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7413 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z567,(R Z4392 u103 103),Z567,Z567⟩,⟨(R u93 Z1496 93),(R Z5473 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2240,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2240,Z2240⟩,⟨Z3328,(R (R Z7481 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7675 u88 88),(R u1 Z44 1)⟩,⟨Z959,Z4955,Z959,Z959⟩,⟨Z1800,(R Z5791 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2510 113),Z7054,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z264,Z3854,(R Z7842 u64 64),Z264⟩,⟨Z1111,(R (R Z5115 u26 26) u90 90),Z1111,Z1111⟩,⟨(R Z1949 u46 46),(R (R Z6234 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u49 Z2682 49),(R Z7282 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z470,Z4214,Z470,Z470⟩,⟨Z1400,(R (R Z5327 u26 26) u90 90),Z1400,Z1400⟩,⟨(R (R Z2158 u44 44) u46 46),Z6534,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z611,(R (R Z4449 u26 26) u90 90),Z611,Z611⟩,⟨(R u29 Z1556 29),(R Z5524 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2293 u124 124),(R Z6821 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3378,(R (R Z7505 u44 44) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,Z7733,(R u1 Z91 1)⟩,⟨Z990,(R (R Z4982 u26 26) u90 90),Z990,Z990⟩,⟨Z1837,Z5998,Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z7085,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4051,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1154,(R Z5157 u103 103),Z1154,Z1154⟩,⟨Z1975,(R (R Z6313 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z7314,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4282 u103 103),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1421,Z5368,Z1421,Z1421⟩,⟨Z2182,Z6606,Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4536,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1628 u64 64),(R (R Z5589 u26 26) u90 90),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2356 109),Z6848,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,(R Z7547 u44 44),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7613 u44 44),(R u1 Z8 1)⟩,⟨(R Z774 u80 80),(R Z4628 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5625 u26 26) u90 90) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z6882 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z163 u8 8),Z3756,Z7770,(R Z163 u8 8)⟩,⟨Z1017,Z5037,Z1017,Z1017⟩,⟨Z1861,Z6086,Z1861,Z1861⟩,⟨(R u49 Z2578 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z4134,Z340,Z340⟩,⟨Z1202,(R (R Z5236 u26 26) u90 90),Z1202,Z1202⟩,⟨(R (R Z2056 u8 8) u56 56),Z6382,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2869 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨(R u29 Z1475 29),(R (R Z5436 u26 26) u90 90),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2223,(R (R Z6779 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R (R Z7645 u44 44) u88 88),(R u65 Z31 65)⟩,⟨Z922,Z4926,Z922,Z922⟩,⟨Z1760,Z5718,Z1760,Z1760⟩,⟨(R Z2485 u80 80),(R (R Z6975 u44 44) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z191,Z3809,(R Z7807 u64 64),Z191⟩,⟨(R u29 Z1056 29),Z5088,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),Z6154,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z7259,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4192,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1363,(R Z5269 u103 103),Z1363,Z1363⟩,⟨(R u109 Z2115 109),(R Z6454 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4428 u26 26) u90 90),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),(R Z5483 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2272,Z6803,Z2272,Z2272⟩,⟨Z3337,(R (R Z7486 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z7689,(R u65 Z64 65)⟩,⟨Z968,Z4960,Z968,Z968⟩,⟨Z1815,(R Z5823 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2514 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3864,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1138,(R (R (R Z5119 u26 26) u90 90) u103 103),Z1138,Z1138⟩,⟨Z1957,Z6254,Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z486,(R Z4223 u103 103),Z486,Z486⟩,⟨Z1404,Z5335,Z1404,Z1404⟩,⟨Z2165,Z6550,Z2165,Z2165⟩,⟨Z2999,(R (R Z7435 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),(R Z4483 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5543 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6828 u64 64) u88 88),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3390,Z7513,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R Z7740 u64 64),(R u1 Z101 1)⟩,⟨Z994,(R (R Z4986 u26 26) u90 90),Z994,Z994⟩,⟨Z1845,Z6022,Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z7092,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,(R (R Z4069 u26 26) u90 90),Z292,Z292⟩,⟨Z1165,(R (R Z5195 u26 26) u90 90),Z1165,Z1165⟩,⟨Z1984,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1984,Z1984⟩,⟨Z2787,Z7344,Z2787,Z2787⟩⟩,⟨⟨Z521,Z4314,Z521,Z521⟩,⟨(R u60 Z1431 60),Z5376,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2186,(R Z6630 u44 44),Z2186,Z2186⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z714,(R Z4559 u103 103),Z714,Z714⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5593 u26 26) u90 90),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6853,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R Z7556 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z7620,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4904,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1725,(R (R Z5633 u26 26) u90 90),Z1725,Z1725⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6932 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z167 u8 8),Z3761,(R Z7776 u44 44),(R Z167 u8 8)⟩,⟨Z1024,Z5059,Z1024,Z1024⟩,⟨Z1865,Z6102,Z1865,Z1865⟩,⟨(R u49 Z2588 49),Z7217,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4140 u26 26) u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5240 u26 26) u90 90),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u120 Z2070 120),(R Z6398 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2877 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨(R u93 Z1485 93),(R Z5446 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2230,(R (R Z6783 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3317,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R Z7660 u44 44) u88 88),(R u1 Z36 1)⟩,⟨Z932,Z4940,Z932,Z932⟩,⟨Z1765,(R Z5726 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2491 49),(R Z6991 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R Z7818 u44 44),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5093,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,Z6178,Z1934,Z1934⟩,⟨(R u60 Z2648 60),Z7267,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R Z5286 u103 103),Z1385,Z1385⟩,⟨(R u109 Z2128 109),(R Z6470 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,(R (R Z4436 u26 26) u90 90),Z594,Z594⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5510 u26 26) u90 90),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2279,Z6810,Z2279,Z2279⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7697,(R u65 Z68 65)⟩,⟨Z979,Z4968,Z979,Z979⟩,⟨Z1821,Z5966,Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3874,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1143 u88 88),Z5127,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,Z6278,Z1966,Z1966⟩,⟨(R u62 Z2742 62),(R (R Z7304 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z498,Z4235,Z498,Z498⟩,⟨Z1409,(R (R Z5343 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2173,Z6570,Z2173,Z2173⟩,⟨(R u127 Z3038 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4518,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),(R Z6838 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3420,Z7522,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,Z7745,(R u65 Z116 65)⟩,⟨Z998,Z4997,Z998,Z998⟩,⟨Z1849,Z6038,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7107 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z4075,Z315,Z315⟩,⟨Z1172,(R (R Z5209 u26 26) u90 90),Z1172,Z1172⟩,⟨Z1998,(R (R Z6338 u16 16) u80 80),Z1998,Z1998⟩,⟨(R Z2810 u56 56),(R Z7363 u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z528,Z4321,Z528,Z528⟩,⟨Z1445,Z5403,Z1445,Z1445⟩,⟨Z2204,(R Z6670 u64 64),Z2204,Z2204⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4591 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5601 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2383 45),Z6858,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R Z7570 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7633 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4910,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨Z2469,(R (R Z6937 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z175,Z3765,(R Z7786 u64 64),Z175⟩,⟨Z1031,Z5063,Z1031,Z1031⟩,⟨Z1870,Z6118,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z7232 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4152,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1254,(R Z5250 u103 103),Z1254,Z1254⟩,⟨(R u72 Z2074 72),Z6418,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z562,Z4384,Z562,Z562⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,(R (R Z6787 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3321,(R (R Z7476 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7670 u44 44) u88 88),(R u1 Z40 1)⟩,⟨Z941,Z4947,Z941,Z941⟩,⟨Z1787,(R Z5753 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2506 113),(R Z7017 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3821,(R (R Z7826 u44 44) u64 64),Z244⟩,⟨Z1091,Z5103,Z1091,Z1091⟩,⟨Z1943,Z6202,Z1943,Z1943⟩,⟨(R u120 Z2666 120),(R Z7275 u44 44),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z455,(R (R Z4203 u26 26) u90 90),Z455,Z455⟩,⟨Z1393,(R (R Z5314 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2145,Z6494,Z2145,Z2145⟩,⟨(R u62 Z2952 62),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z601,(R (R Z4443 u26 26) u90 90),Z601,Z601⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z5514 u26 26) u90 90),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R Z2289 u124 124),Z6815,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3370,Z7498,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z87,Z3677,(R Z7712 u44 44),Z87⟩,⟨Z985,Z4974,Z985,Z985⟩,⟨Z1828,(R Z5982 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2523 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3878,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨Z1971,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1971,Z1971⟩,⟨(R Z2757 u56 56),(R Z7308 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z507,Z4260,Z507,Z507⟩,⟨Z1413,Z5352,Z1413,Z1413⟩,⟨Z2177,Z6586,Z2177,Z2177⟩,⟨(R u127 Z3044 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4523 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5567,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2322 109),Z6842,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R Z7532 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7750 u44 44),(R u65 Z126 65)⟩,⟨Z1002,Z5005,Z1002,Z1002⟩,⟨Z1853,(R Z6054 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z7153 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4092 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1192,(R Z5214 u103 103),Z1192,Z1192⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u120 Z2817 120),(R Z7378 u44 44),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z541,Z4330,Z541,Z541⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5423 u103 103),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R Z2212 u44 44),Z6690,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3246 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4599,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5609 u26 26) u90 90) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2395 45),(R Z6864 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3493,Z7578,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7596 u64 64),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R Z4623 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5618 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6874,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z141,Z3737,(R Z7767 u64 64),Z141⟩,⟨Z1007,(R Z5021 u103 103),Z1007,Z1007⟩,⟨Z1858,(R Z6074 u44 44),Z1858,Z1858⟩,⟨Z2575,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z331 72),Z4123,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1197 u88 88),Z5229,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6366,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u127 Z2831 127),(R (R Z7398 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z546,(R Z4338 u103 103),Z546,Z546⟩,⟨(R u29 Z1468 29),(R (R Z5433 u26 26) u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2219,(R Z6752 u88 88),Z2219,Z2219⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7464 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7639 u88 88),(R u65 Z28 65)⟩,⟨(R Z907 u26 26),Z4923,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1755,Z5675,Z1755,Z1755⟩,⟨Z2482,Z6948,Z2482,Z2482⟩⟩,⟨⟨(R u72 Z184 72),Z3794,(R Z7800 u44 44),(R u72 Z184 72)⟩,⟨(R Z1040 u88 88),Z5079,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1905 109),(R Z6142 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z7254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),Z5261,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2096 45),Z6438,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2893,(R (R Z7414 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z568,(R (R Z4422 u26 26) u90 90),Z568,Z568⟩,⟨(R (R u93 Z1499 93) u125 125),Z5475,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2241,Z6795,Z2241,Z2241⟩,⟨Z3331,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7677 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z960,Z4957,Z960,Z960⟩,⟨(R Z1812 u103 103),Z5797,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2511 113),Z7057,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z265,Z3859,Z7843,Z265⟩,⟨Z1114,(R (R Z5116 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1951,Z6238,Z1951,Z1951⟩,⟨(R u49 Z2688 49),Z7284,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z472,Z4218,Z472,Z472⟩,⟨Z1401,Z5330,Z1401,Z1401⟩,⟨(R (R Z2159 u44 44) u46 46),Z6538,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4450 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2294 u124 124),(R (R Z6822 u44 44) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3380,(R Z7506 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R Z7734 u44 44),(R u1 Z92 1)⟩,⟨Z991,(R (R (R Z4983 u26 26) u90 90) u103 103),Z991,Z991⟩,⟨(R Z1839 u44 44),Z6006,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2528 49),Z7086,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4055,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1155,Z5159,Z1155,Z1155⟩,⟨Z1976,(R (R Z6314 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2776 120),Z7316,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z512,(R Z4284 u103 103),Z512,Z512⟩,⟨(R u60 Z1422 60),Z5373,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2183,Z6610,Z2183,Z2183⟩,⟨(R u60 Z3067 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4554,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5590 u26 26) u90 90) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6849 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,(R Z7549 u44 44),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,(R Z7615 u44 44),(R u1 Z11 1)⟩,⟨Z776,Z4651,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5626 u26 26) u90 90) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6883 u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3758,Z7771,(R Z164 u8 8)⟩,⟨Z1018,Z5042,Z1018,Z1018⟩,⟨Z1862,Z6090,Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4136,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1203,(R (R Z5237 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2067,Z6386,Z2067,Z2067⟩,⟨(R u120 Z2871 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z551,(R (R Z4369 u26 26) u90 90),Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R Z5437 u26 26) u90 90),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,(R (R Z6780 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7649 u88 88),(R u65 Z32 65)⟩,⟨Z925,Z4928,Z925,Z925⟩,⟨Z1761,Z5719,Z1761,Z1761⟩,⟨(R Z2486 u80 80),(R Z6985 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,Z7809,(R u1 Z195 1)⟩,⟨Z1065,(R (R Z5089 u26 26) u90 90),Z1065,Z1065⟩,⟨Z1924,(R Z6166 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7262,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4193,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1368,(R Z5277 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R Z6458 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4430 u26 26) u90 90),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5489,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2273,(R Z6805 u64 64),Z2273,Z2273⟩,⟨Z3339,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,Z7692,(R u65 Z65 65)⟩,⟨Z969,Z4961,Z969,Z969⟩,⟨(R Z1817 u103 103),Z5838,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3866,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1139,(R (R Z5120 u26 26) u90 90),Z1139,Z1139⟩,⟨Z1961,Z6258,Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,(R Z4224 u103 103),Z489,Z489⟩,⟨Z1406,(R (R Z5340 u26 26) u90 90),Z1406,Z1406⟩,⟨Z2166,Z6554,Z2166,Z2166⟩,⟨(R u60 Z3007 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4484 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5551 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),Z6831,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,Z7516,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R Z7741 u44 44),(R u1 Z102 1)⟩,⟨Z995,Z4991,Z995,Z995⟩,⟨Z1846,(R Z6026 u64 64),Z1846,Z1846⟩,⟨(R u49 Z2532 49),Z7093,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,(R (R Z4070 u26 26) u90 90),Z293,Z293⟩,⟨Z1167,Z5198,Z1167,Z1167⟩,⟨Z1986,(R (R Z6326 u16 16) u80 80),Z1986,Z1986⟩,⟨Z2806,(R Z7346 u44 44),Z2806,Z2806⟩⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨(R u60 Z1432 60),Z5377,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2187,(R Z6638 u44 44),Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z717,(R Z4560 u103 103),Z717,Z717⟩,⟨Z1639,(R (R Z5598 u26 26) u90 90),Z1639,Z1639⟩,⟨(R u109 Z2364 109),(R Z6855 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7558,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4906,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,(R (R Z5638 u26 26) u90 90),Z1733,Z1733⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6933 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z172 72),Z3762,(R Z7779 u44 44),(R u72 Z172 72)⟩,⟨Z1025,(R (R Z5060 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1866,Z6106,Z1866,Z1866⟩,⟨(R u49 Z2589 49),(R Z7228 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4143,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5241 u26 26) u90 90),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u72 Z2071 72),(R Z6402 u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2878 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z559,Z4378,Z559,Z559⟩,⟨(R u93 Z1486 93),Z5448,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,(R (R Z6784 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3318,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7664 u88 88),(R u1 Z37 1)⟩,⟨(R Z933 u90 90),Z4941,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1770,(R Z5727 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2494 49),(R Z6994 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R Z7819 u44 44),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R Z5094 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z6182,Z1936,Z1936⟩,⟨(R Z2651 u56 56),Z7269,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5293,Z1388,Z1388⟩,⟨Z2133,(R Z6474 u88 88),Z2133,Z2133⟩,⟨(R Z2942 u125 125),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z595,(R (R (R Z4439 u26 26) u90 90) u103 103),Z595,Z595⟩,⟨(R u93 Z1528 93),(R (R Z5511 u26 26) u90 90),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2281,(R Z6811 u44 44),Z2281,Z2281⟩,⟨Z3355,Z7492,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z7702,(R u65 Z69 65)⟩,⟨Z980,Z4970,Z980,Z980⟩,⟨Z1822,(R (R Z5970 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3875,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1144 u88 88),Z5138,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z6282,Z1967,Z1967⟩,⟨(R u62 Z2743 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z500,Z4254,Z500,Z500⟩,⟨Z1410,(R (R (R Z5344 u26 26) u90 90) u103 103),Z1410,Z1410⟩,⟨Z2174,(R Z6574 u44 44),Z2174,Z2174⟩,⟨Z3041,(R (R Z7440 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4519,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5559 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),Z6839,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,(R Z7524 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R Z7747 u64 64),(R u65 Z117 65)⟩,⟨Z999,Z5002,Z999,Z999⟩,⟨Z1850,(R (R Z6042 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z4079,Z317,Z317⟩,⟨Z1186,Z5210,Z1186,Z1186⟩,⟨Z1999,(R (R Z6341 u16 16) u80 80),Z1999,Z1999⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7370 u44 44),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z531,Z4325,Z531,Z531⟩,⟨Z1447,(R (R Z5418 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2209,Z6674,Z2209,Z2209⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7456 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4592 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5602 u26 26) u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2384 45),Z6860,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,(R Z7572 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R Z7634 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4911,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5657,Z1737,Z1737⟩,⟨Z2472,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u72 Z178 72),Z3767,(R Z7795 u64 64),(R u72 Z178 72)⟩,⟨Z1035,Z5064,Z1035,Z1035⟩,⟨(R u45 Z1873 45),(R Z6122 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z7245,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4155,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u29 Z1266 29),Z5253,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z6422 u44 44),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z563,Z4386,Z563,Z563⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2237,(R (R Z6788 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3323,(R (R Z7477 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R (R Z7671 u44 44) u88 88),(R u1 Z41 1)⟩,⟨Z953,Z4952,Z953,Z953⟩,⟨Z1788,(R Z5762 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2507 113),(R Z7026 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3823,(R (R Z7829 u44 44) u64 64),Z247⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨(R Z1945 u46 46),(R Z6206 u44 44),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2667 120),(R (R Z7277 u44 44) u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z459,(R (R Z4204 u26 26) u90 90),Z459,Z459⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨Z2146,Z6498,Z2146,Z2146⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z605,(R (R Z4444 u26 26) u90 90),Z605,Z605⟩,⟨Z1553,(R (R Z5515 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2290,(R Z6817 u64 64),Z2290,Z2290⟩,⟨Z3372,(R Z7500 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z7715 u44 44),Z88⟩,⟨Z986,(R (R Z4979 u26 26) u90 90),Z986,Z986⟩,⟨Z1830,Z5986,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z7082,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3879,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1149,Z5143,Z1149,Z1149⟩,⟨Z1972,(R (R Z6306 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 Z2763 120),Z7310,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4262 u26 26) u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1418,Z5353,Z1418,Z1418⟩,⟨Z2178,Z6590,Z2178,Z2178⟩,⟨(R Z3049 u124 124),(R (R Z7444 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4524 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5572,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2324 109),Z6843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R Z7751 u44 44),(R u65 Z127 65)⟩,⟨Z1003,Z5006,Z1003,Z1003⟩,⟨Z1854,Z6058,Z1854,Z1854⟩,⟨(R u113 Z2556 113),(R Z7169 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4095,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨Z2031,(R Z6354 u88 88),Z2031,Z2031⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7382 u44 44) u64 64),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z542,Z4332,Z542,Z542⟩,⟨(R (R Z1462 u90 90) u124 124),Z5425,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R Z2213 u44 44),Z6694,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3255 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4600,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R (R Z5610 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u45 Z2397 45),(R Z6866 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3495,(R Z7581 u44 44),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7607,(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z4624 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5619 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),Z6875,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z161,Z3738,(R Z7768 u64 64),Z161⟩,⟨Z1008,Z5022,Z1008,Z1008⟩,⟨Z1859,Z6078,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4131,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1198 u88 88),Z5230,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6374 u44 44),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2867 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z547,(R Z4340 u103 103),Z547,Z547⟩,⟨(R u29 Z1471 29),(R (R Z5434 u26 26) u90 90),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2220,Z6759,Z2220,Z2220⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7465 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7640 u88 88),(R u65 Z29 65)⟩,⟨(R Z908 u26 26),(R (R Z4924 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R Z2483 u80 80),Z6950,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z185 72),Z3799,(R (R Z7802 u44 44) u64 64),(R u72 Z185 72)⟩,⟨(R Z1041 u88 88),(R Z5080 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1906 109),Z6146,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z7256 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1304 u90 90),Z5262,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2107,Z6442,Z2107,Z2107⟩,⟨(R u49 Z2895 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,(R (R Z4426 u26 26) u90 90),Z573,Z573⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨Z2269,(R Z6799 u44 44),Z2269,Z2269⟩,⟨Z3333,(R (R Z7484 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R Z7679 u88 88),(R u65 Z62 65)⟩,⟨Z962,(R Z4958 u103 103),Z962,Z962⟩,⟨(R Z1813 u103 103),Z5802,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2512 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z1119,(R (R Z5117 u26 26) u90 90),Z1119,Z1119⟩,⟨Z1954,Z6242,Z1954,Z1954⟩,⟨(R Z2705 u61 61),(R (R Z7293 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z477,Z4219,Z477,Z477⟩,⟨Z1402,Z5331,Z1402,Z1402⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6542 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4451 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1565 29),Z5537,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2303 45),(R Z6823 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,(R Z7509 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,Z7735,(R u1 Z99 1)⟩,⟨Z992,(R (R Z4984 u26 26) u90 90),Z992,Z992⟩,⟨(R Z1840 u44 44),Z6010,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2529 49),Z7089,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,⟨Z1158,(R Z5165 u103 103),Z1158,Z1158⟩,⟨Z1981,(R (R Z6318 u16 16) u80 80),Z1981,Z1981⟩,⟨Z2779,(R Z7332 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z518,Z4296,Z518,Z518⟩,⟨(R u60 Z1423 60),(R Z5374 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2184,Z6614,Z2184,Z2184⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4556,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5591 u26 26) u90 90),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),Z6850,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,(R (R Z7551 u44 44) u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R (R Z7617 u44 44) u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4655,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R (R Z5627 u26 26) u90 90) u103 103),Z1712,Z1712⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6887,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩⟩,⟨⟨Z165,Z3759,Z7773,Z165⟩,⟨Z1019,Z5057,Z1019,Z1019⟩,⟨Z1863,Z6094,Z1863,Z1863⟩,⟨(R u49 Z2586 49),Z7206,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4138 u26 26) u90 90),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1206,(R (R Z5238 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u120 Z2068 120),Z6390,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2872 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z555,(R (R Z4370 u26 26) u90 90),Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5438 u26 26) u90 90),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2225,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2225,Z2225⟩,⟨(R u127 Z3300 127),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7651 u64 64) u88 88),(R u65 Z34 65)⟩,⟨(R Z930 u90 90),Z4932,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1762,Z5720,Z1762,Z1762⟩,⟨(R Z2487 u80 80),Z6987,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u1 Z201 1),Z3811,(R Z7816 u64 64),(R u1 Z201 1)⟩,⟨(R u93 Z1070 93),Z5090,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z6170,Z1930,Z1930⟩,⟨Z2626,(R Z7264 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4194,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5279,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R Z6462 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4432 u26 26) u90 90),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2275,(R Z6806 u88 88),Z2275,Z2275⟩,⟨Z3351,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7694,(R u65 Z66 65)⟩,⟨Z970,(R (R Z4966 u26 26) u90 90),Z970,Z970⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3868,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1140,(R (R Z5121 u26 26) u90 90),Z1140,Z1140⟩,⟨Z1962,Z6262,Z1962,Z1962⟩,⟨(R Z2731 u125 125),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z492,Z4227,Z492,Z492⟩,⟨Z1407,(R (R Z5341 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2170,Z6558,Z2170,Z2170⟩,⟨(R u60 Z3009 60),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z618,Z4487,Z618,Z618⟩,⟨(R u93 Z1582 93),Z5552,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),Z6833,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,Z7742,(R u1 Z104 1)⟩,⟨Z996,Z4993,Z996,Z996⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7096,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,(R (R Z4072 u26 26) u90 90),Z298,Z298⟩,⟨Z1169,Z5203,Z1169,Z1169⟩,⟨Z1987,(R (R Z6330 u16 16) u80 80),Z1987,Z1987⟩,⟨(R (R Z2808 u56 56) u63 63),Z7350,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z524,(R (R Z4318 u26 26) u90 90),Z524,Z524⟩,⟨(R u60 Z1433 60),Z5385,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2188,Z6654,Z2188,Z2188⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4567,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1645,(R (R Z5599 u26 26) u90 90),Z1645,Z1645⟩,⟨(R Z2381 u126 126),(R Z6856 u44 44),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3464,(R Z7567 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7624,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4907,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5654,Z1734,Z1734⟩,⟨Z2466,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2466,Z2466⟩⟩,⟨⟨(R u72 Z173 72),Z3763,(R (R Z7781 u44 44) u64 64),(R u72 Z173 72)⟩,⟨Z1029,Z5061,Z1029,Z1029⟩,⟨Z1867,(R (R Z6110 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u49 Z2590 49),(R Z7229 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4147,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5242 u26 26) u90 90),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6410,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2880 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z560,Z4379,Z560,Z560⟩,⟨(R u93 Z1487 93),Z5449,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,(R (R Z6785 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3319,(R (R Z7474 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R (R Z7667 u44 44) u88 88),(R u1 Z38 1)⟩,⟨(R Z934 u90 90),Z4942,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1782,Z5733,Z1782,Z1782⟩,⟨(R u49 Z2495 49),(R Z7009 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R Z7820 u44 44),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5096,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z6194,Z1937,Z1937⟩,⟨(R u120 Z2660 120),(R Z7271 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4201 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨Z2136,(R Z6478 u88 88),Z2136,Z2136⟩,⟨Z2946,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R (R Z4440 u26 26) u90 90) u103 103),Z599,Z599⟩,⟨(R u93 Z1529 93),(R (R Z5512 u26 26) u90 90),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2283,Z6812,Z2283,Z2283⟩,⟨Z3357,(R Z7494 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7709,(R u65 Z70 65)⟩,⟨Z983,(R Z4971 u103 103),Z983,Z983⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨(R u113 Z2521 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨(R Z1145 u88 88),Z5139,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,(R (R Z6294 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u62 Z2751 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z503,Z4256,Z503,Z503⟩,⟨Z1411,(R (R Z5345 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2175,Z6578,Z2175,Z2175⟩,⟨(R u127 Z3042 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4520,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5560 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2319 109),Z6840,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,Z7525,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7748 u44 44),(R u65 Z118 65)⟩,⟨Z1000,Z5003,Z1000,Z1000⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨(R u113 Z2553 113),(R Z7136 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z319,Z4088,Z319,Z319⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨Z2001,(R (R Z6342 u16 16) u80 80),Z2001,Z2001⟩,⟨(R (R Z2812 u56 56) u63 63),Z7372,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨Z1456,Z5419,Z1456,Z1456⟩,⟨(R Z2210 u44 44),Z6682,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3242 127),(R (R Z7457 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z722,Z4595,Z722,Z722⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5603 u26 26) u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2386 45),(R Z6862 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,(R Z7575 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R Z7635 u88 88),(R u65 Z25 65)⟩,⟨Z883,(R Z4913 u103 103),Z883,Z883⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨Z2473,(R (R Z6940 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u72 Z179 72),Z3771,(R Z7797 u44 44),(R u72 Z179 72)⟩,⟨(R Z1036 u88 88),(R Z5065 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1885 45),Z6130,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),Z7248,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4159 u103 103),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1278 u26 26),Z5258,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6426,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z564,Z4388,Z564,Z564⟩,⟨(R u93 Z1493 93),Z5464,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,(R (R Z6790 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3325,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z954,(R (R Z4953 u26 26) u90 90),Z954,Z954⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z7039,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3825,(R (R Z7831 u44 44) u64 64),Z255⟩,⟨Z1107,(R Z5107 u103 103),Z1107,Z1107⟩,⟨(R Z1946 u46 46),Z6210,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2673 120),Z7278,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z460,Z4208,Z460,Z460⟩,⟨Z1395,(R Z5319 u103 103),Z1395,Z1395⟩,⟨Z2156,Z6514,Z2156,Z2156⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z606,(R (R Z4446 u26 26) u90 90),Z606,Z606⟩,⟨(R u29 Z1554 29),(R (R Z5516 u26 26) u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2291 u124 124),(R Z6818 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3373,(R Z7501 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7720,(R u1 Z89 1)⟩,⟨Z988,(R (R Z4980 u26 26) u90 90),Z988,Z988⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R u49 Z2525 49),(R Z7083 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3881,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1151,Z5148,Z1151,Z1151⟩,⟨Z1973,(R (R Z6309 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2764 120),Z7311,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z509 u90 90),Z4268,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1419,(R Z5355 u103 103),Z1419,Z1419⟩,⟨Z2179,Z6594,Z2179,Z2179⟩,⟨(R u60 Z3054 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z671,Z4527,Z671,Z671⟩,⟨Z1606,(R (R Z5587 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u109 Z2326 109),Z6845,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3439,Z7537,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7753 u44 44) u64 64),(R u65 Z128 65)⟩,⟨Z1004,Z5007,Z1004,Z1004⟩,⟨Z1855,Z6062,Z1855,Z1855⟩,⟨(R u113 Z2557 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4099,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1194,Z5217,Z1194,Z1194⟩,⟨Z2032,Z6358,Z2032,Z2032⟩,⟨(R u120 Z2820 120),Z7383,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z543,Z4333,Z543,Z543⟩,⟨(R (R Z1463 u90 90) u124 124),Z5426,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R Z2214 u44 44),Z6726,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4602,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5611 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z6868 u44 44) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3496,Z7582,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7612 u44 44),(R u1 Z6 1)⟩,⟨(R Z773 u80 80),(R Z4627 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5620 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6877 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z162 u8 8),Z3739,(R Z7769 u44 44),(R Z162 u8 8)⟩,⟨Z1009,Z5023,Z1009,Z1009⟩,⟨Z1860,Z6082,Z1860,Z1860⟩,⟨(R u49 Z2577 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4132,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1199 u88 88),(R (R Z5235 u26 26) u90 90),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6378,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2868 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨(R u29 Z1473 29),(R (R (R Z5435 u26 26) u90 90) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2222,(R Z6772 u44 44),Z2222,Z2222⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7466 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R Z7642 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z921,Z4925,Z921,Z921⟩,⟨Z1759,Z5712,Z1759,Z1759⟩,⟨(R Z2484 u80 80),(R Z6952 u44 44),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u72 Z186 72),Z3800,Z7803,(R u72 Z186 72)⟩,⟨(R u29 Z1044 29),Z5083,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z6150,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),Z7257,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4171,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R Z6449 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,(R (R Z4427 u26 26) u90 90),Z579,Z579⟩,⟨(R u29 Z1502 29),(R Z5482 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2270,Z6801,Z2270,Z2270⟩,⟨Z3335,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R (R Z7684 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z967,Z4959,Z967,Z967⟩,⟨(R Z1814 u103 103),(R Z5818 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2513 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1128,(R (R Z5118 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1956,(R Z6246 u88 88),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4220,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1403,(R Z5332 u103 103),Z1403,Z1403⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4452 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1567 29),Z5542,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2306 45),(R Z6826 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,(R (R Z7511 u64 64) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,Z7738,(R u1 Z100 1)⟩,⟨Z993,(R (R Z4985 u26 26) u90 90),Z993,Z993⟩,⟨(R Z1844 u44 44),Z6014,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2530 49),Z7091,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,⟨Z1160,(R Z5166 u103 103),Z1160,Z1160⟩,⟨Z1983,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1983,Z1983⟩,⟨(R Z2785 u126 126),(R (R Z7336 u44 44) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z519,Z4313,Z519,Z519⟩,⟨Z1430,Z5375,Z1430,Z1430⟩,⟨Z2185,(R Z6626 u64 64),Z2185,Z2185⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4558 u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5592 u26 26) u90 90),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3458,Z7554,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7618,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5632 u26 26) u90 90),Z1723,Z1723⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6914,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),Z3760,(R Z7775 u64 64),(R Z166 u8 8)⟩,⟨Z1023,Z5058,Z1023,Z1023⟩,⟨Z1864,(R Z6098 u64 64),Z1864,Z1864⟩,⟨(R u49 Z2587 49),Z7210,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4139 u26 26) u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1212,(R (R (R Z5239 u26 26) u90 90) u103 103),Z1212,Z1212⟩,⟨(R u72 Z2069 72),Z6394,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u120 Z2874 120),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z556,(R (R Z4372 u26 26) u90 90),Z556,Z556⟩,⟨(R u93 Z1484 93),Z5443,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,(R (R Z6782 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u120 Z3310 120),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z7653 u44 44) u88 88),Z35⟩,⟨(R Z931 u90 90),(R (R Z4939 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1763,(R Z5725 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2490 49),Z6989,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z218,Z3813,(R Z7817 u64 64),Z218⟩,⟨(R u93 Z1076 93),Z5091,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R (R Z6173 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2628,Z7266,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4195,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5280,Z1384,Z1384⟩,⟨(R u109 Z2122 109),(R (R Z6466 u44 44) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,(R (R Z4435 u26 26) u90 90),Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5509 u26 26) u90 90),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2277,Z6807,Z2277,Z2277⟩,⟨Z3352,(R Z7489 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7696 u64 64),(R u65 Z67 65)⟩,⟨Z971,Z4967,Z971,Z971⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3873,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1142 u88 88),(R (R Z5122 u26 26) u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,⟨Z2734,(R (R Z7302 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z496,Z4231,Z496,Z496⟩,⟨Z1408,(R (R Z5342 u26 26) u90 90),Z1408,Z1408⟩,⟨Z2171,(R Z6566 u64 64),Z2171,Z2171⟩,⟨(R u127 Z3037 127),(R (R Z7438 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5553,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2315 109),Z6834,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3418,Z7519,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z7743,(R u65 Z115 65)⟩,⟨Z997,(R Z4994 u103 103),Z997,Z997⟩,⟨Z1848,Z6034,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z7106 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z4074,Z300,Z300⟩,⟨Z1170,Z5208,Z1170,Z1170⟩,⟨Z1996,(R (R Z6334 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7352 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z525,(R (R Z4319 u26 26) u90 90),Z525,Z525⟩,⟨Z1444,(R Z5392 u103 103),Z1444,Z1444⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7454 u16 16) u44 44) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4590 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5600 u26 26) u90 90) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2382,Z6857,Z2382,Z2382⟩,⟨Z3465,(R Z7569 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7629 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4908 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5655 u103 103),Z1735,Z1735⟩,⟨Z2467,(R (R Z6936 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u72 Z174 72),Z3764,Z7782,(R u72 Z174 72)⟩,⟨Z1030,Z5062,Z1030,Z1030⟩,⟨Z1869,Z6114,Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R Z7230 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4151,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5249,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u120 Z2073 120),Z6414,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2883 120),(R (R Z7408 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z561,Z4382,Z561,Z561⟩,⟨(R u93 Z1489 93),(R Z5456 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2235,Z2235⟩,⟨Z3320,(R (R Z7475 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7668 u44 44) u88 88),(R u1 Z39 1)⟩,⟨Z936,Z4946,Z936,Z936⟩,⟨Z1783,Z5738,Z1783,Z1783⟩,⟨(R u49 Z2505 49),(R Z7015 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R (R Z7822 u44 44) u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),(R (R Z5102 u26 26) u90 90),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨(R u120 Z2661 120),(R Z7273 u44 44),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4202 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1391,Z5313,Z1391,Z1391⟩,⟨Z2144,(R Z6486 u88 88),Z2144,Z2144⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z600,(R (R Z4442 u26 26) u90 90),Z600,Z600⟩,⟨(R u93 Z1534 93),(R (R (R Z5513 u26 26) u90 90) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2286,Z6813,Z2286,Z2286⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7711 u64 64),(R u65 Z71 65)⟩,⟨Z984,Z4973,Z984,Z984⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨Z2522,(R (R Z7079 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z282,Z3877,Z282,Z282⟩,⟨(R Z1147 u88 88),(R Z5140 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R (R Z6298 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u62 Z2754 62),Z7307,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z506 u90 90),Z4258,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1412,(R (R Z5347 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2176,Z6582,Z2176,Z2176⟩,⟨(R u127 Z3043 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4521 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5561 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2321 109),(R Z6841 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z7528,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R Z7749 u44 44),(R u65 Z125 65)⟩,⟨Z1001,(R Z5004 u103 103),Z1001,Z1001⟩,⟨Z1852,Z6050,Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z7152 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,(R Z4091 u103 103),Z320,Z320⟩,⟨Z1190,Z5213,Z1190,Z1190⟩,⟨Z2003,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2003,Z2003⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7376 u64 64),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z539,Z4327,Z539,Z539⟩,⟨(R Z1460 u90 90),Z5422,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2211 u44 44),(R Z6686 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3243 127),(R (R Z7458 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5608 u26 26) u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2393 45),(R Z6863 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3491,(R (R Z7577 u64 64) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R Z7637 u88 88),(R u65 Z26 65)⟩,⟨(R Z904 u26 26),Z4921,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1750,(R Z5664 u103 103),Z1750,Z1750⟩,⟨Z2475,(R (R Z6941 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z180 72),Z3773,(R Z7798 u44 44),(R u72 Z180 72)⟩,⟨(R Z1037 u88 88),Z5074,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1886 45),Z6134,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),Z7249,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4160 u103 103),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z5259,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7412 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z565,(R Z4390 u103 103),Z565,Z565⟩,⟨(R u93 Z1494 93),(R Z5465 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,(R (R Z6791 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3326,(R (R Z7479 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7673 u88 88),(R u1 Z43 1)⟩,⟨Z957,Z4954,Z957,Z957⟩,⟨Z1791,(R Z5790 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2509 113),Z7050,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3830,(R Z7836 u64 64),Z256⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R Z1948 u46 46),Z6218,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2678 u124 124),Z7280,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z466,Z4211,Z466,Z466⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨(R (R Z2157 u44 44) u46 46),Z6518,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z607,(R (R Z4447 u26 26) u90 90),Z607,Z607⟩,⟨(R u29 Z1555 29),Z5523,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2292 u124 124),(R Z6819 u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3375,(R Z7503 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,Z7724,(R u1 Z90 1)⟩,⟨Z989,(R (R Z4981 u26 26) u90 90),Z989,Z989⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u49 Z2526 49),Z7084,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3938,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1152,(R Z5149 u103 103),Z1152,Z1152⟩,⟨Z1974,(R (R Z6310 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2772 120),(R Z7313 u44 44),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z510 u90 90),Z4280,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u60 Z1420 60),Z5358,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2180,(R Z6598 u64 64),Z2180,Z2180⟩,⟨(R u60 Z3056 60),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z688,Z4535,Z688,Z688⟩,⟨(R Z1627 u16 16),(R (R Z5588 u26 26) u90 90),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6847 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3451,(R Z7546 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7758 u64 64),(R u65 Z129 65)⟩,⟨Z1005,Z5012,Z1005,Z1005⟩,⟨Z1856,Z6066,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4103,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1195 u88 88),(R (R Z5222 u26 26) u90 90),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,Z6362,Z2035,Z2035⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7387 u64 64),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z544,Z4334,Z544,Z544⟩,⟨(R Z1464 u124 124),(R (R Z5431 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2217,Z6743,Z2217,Z2217⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7462 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z750,Z4603,Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5612 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6869,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3498,(R Z7587 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31899 ok31899)
