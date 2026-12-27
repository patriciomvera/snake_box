import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955829489692) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 783713201413275678) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 1130537656284774412) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900154029) (lf 127552879132686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13356032135) (lf 98966986031156) (lf 13356032135) (lf 13356032135)) (node (lf 11745468587) (lf 92365419773992) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 1130538756467507222) (lf 16309182611) (lf 16309182611)) (node (lf 2007225) (lf 127556637229126) (lf 2007225) (lf 2007225))) (node (node (lf 1225023080049508360) (lf 711652308840333336) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64324987297813) (lf 954858784151896110) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374647448) (lf 1130537658029604902) (lf 119311374647448) (lf 119311374647448)) (lf 3260711)) (node (node (lf 48932092846103) (lf 6346436651858344083484) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992669) (lf 963886874261880896) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 1130537661385048152) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 1597575) (lf 89620801896478) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 116558836432926) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124497688531386436) (lf 1130511268139532302) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 107762206408726) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 1032259) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 810742495222071340) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 13959913552) (lf 121510330671253) (lf 121510330671253)) (node (lf 208914994790460) (lf 135256305746036) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 83418980840614172431630340) (lf 7822194189957278826520) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 12080382004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 138005084799024) (lf 1663131) (lf 1663131)) (lf 3522875)) (node (node (lf 828746454143238280) (lf 7895990175650529263644) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047669808) (lf 137997836312584) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167)) (lf 3244397))) (node (node (node (lf 4630683653) (lf 810742501865848876) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 954849988864278558) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707800064226900869260) (lf 16845537300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 118758262374436) (lf 2007157) (lf 2007157))) (node (node (lf 112711552966797) (lf 13087260736) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 94564442964012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232641372183) (lf 747687708499165220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 972878680487821360) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283269) (lf 7896017195049270280216) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 954862085505450036) (lf 516139) (lf 516139)) (node (lf 1585320401457315920) (lf 972885282054144068) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211591)) (node (node (lf 103914386137229) (lf 918820090991345692) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 137997836484616) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015)) (lf 3309943))) (node (node (node (lf 4764803079) (lf 107213927219244) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 7895990182247599030312) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223437) (lf 16845553686) (lf 6510223437) (lf 6510223437)) (node (lf 69826975162455) (lf 16375513136) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 86871016292486) (lf 5829873772398985314328) (lf 86871016292486) (lf 86871016292486)) (node (lf 3288703017) (lf 7896017207143898185774) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061472918) (lf 1130538757407031332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440925) (lf 8560262136579375169606) (lf 3440925) (lf 3440925))) (node (node (lf 118207768879251) (lf 918817891968155672) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 13690994764) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 8191210140077751713934) (lf 756691603112132638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 1130484879725854732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908905) (lf 90169349013516) (lf 1908905) (lf 1908905)) (lf 3506559)))) (node (node (node (node (lf 548871) (lf 89620667170844) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 783713205037154334) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 698140415144149006) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 8559964871516177481748) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 4899282953) (lf 1335360) (lf 4899282953) (lf 4899282953)) (node (lf 15772016811) (lf 954855486422417448) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 11141341222) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908953) (lf 127557308317776) (lf 1908953) (lf 1908953))) (node (node (lf 3422724115) (lf 6346436649659320827928) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 7896125293534955274286) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 107762541953072) (lf 1810643) (lf 1810643)) (lf 3391789)) (node (node (lf 48932092846089) (lf 756690505747988508) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 117656200593472) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733)) (lf 3228003))) (node (node (node (lf 1335443) (lf 11275624488) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487970) (lf 86866250956830) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 114912724082885) (lf 1130517865209397262) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958097) (lf 127553416003606) (lf 1958097) (lf 1958097))) (node (node (lf 1946263563) (lf 112155286855744) (lf 1946263563) (lf 1946263563)) (node (lf 1062944631225090188) (lf 810742497369554988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 16846094424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563509310) (lf 8781397866791225835556) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339626131) (lf 6641611576436974796824) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 954862082686713908) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738461) (lf 1130517868027969592) (lf 14832738461) (lf 14832738461)) (lf 3440961)) (node (node (lf 972878684850667656) (lf 810733699129049116) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 138001863180315) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 9127198728) (lf 7986864231) (lf 7986864231)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 86869875097630) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747527) (lf 1130504671472320532) (lf 7449747527) (lf 7449747527)) (node (lf 7852564533) (lf 101166210285606) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828892453707914) (lf 116561319460936) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 855780147877691534) (lf 94566456295468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 828752501791981604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 1107994367903711280) (lf 3326217) (lf 3326217))) (node (node (lf 7822230218758660702340) (lf 10201137176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 13690830912) (lf 1564861) (lf 1564861)) (node (lf 193520556769360) (lf 1130533261996294212) (lf 193520556769360) (lf 193520556769360)) (lf 3457353)) (node (node (lf 990895282651873420) (lf 85770363207708) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026932878448541828) (lf 1130511267736879112) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 918829992434565166) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160357) (lf 810740296735686696) (lf 128105521160357) (lf 128105521160357)) (node (lf 794705) (lf 137998776008726) (lf 794705) (lf 794705)) (node (lf 135805928259798) (lf 114361557975096) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 783713206178758790) (lf 85772107743256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11289920812058490978322) (lf 112161863598126) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48934106603545) (lf 1130504672680280102) (lf 48934106603545) (lf 48934106603545)) (lf 3408159)) (node (node (lf 118208171532435) (lf 7896125281440327368728) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 14362083414) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1130522267685158992) (lf 1892515) (lf 1892515)) (lf 3211609)) (node (node (lf 417827) (lf 7895963155152276619294) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 1130493675819008012) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 135249326424076) (lf 16040960235) (lf 16040960235)) (lf 10201096216)))) (node (node (node (node (lf 1106053) (lf 756694358199435294) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 7527082316872943042590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 1130493675953225742) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 108861583835156) (lf 7449960495) (lf 7449960495))) (node (node (lf 756688309476966532) (lf 1597512) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 95669054717996) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 12349300792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1108019664322756792) (lf 129756868477016) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14161207443) (lf 7527028270378879615000) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 954858786970566702) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 114359611818032) (lf 1827027) (lf 1827027)) (lf 3195187)) (node (node (lf 101715094462613) (lf 774704902646890524) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 963886874261880904) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1130537662727225452) (lf 16443613413) (lf 16443613413)) (lf 3178857))) (node (node (node (lf 872488965) (lf 107213658587176) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 86869874835486) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1130531059349127182) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908945) (lf 972859988790083606) (lf 1908945) (lf 1908945))) (node (node (lf 5167751181) (lf 117658683621440) (lf 5167751181) (lf 5167751181)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 8560118002699601379364) (lf 3260675) (lf 3260675))) (node (node (lf 99516339658901) (lf 7527055291976643887128) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973658265) (lf 918833285130944564) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338079) (lf 1071957876786708536) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 253979) (lf 10469507100) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 1130481580922486792) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 114358336749576) (lf 7986798631) (lf 7986798631)) (lf 3228021))) (node (node (node (lf 13221601413) (lf 94562832375852) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 774711499179786280) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449698319) (lf 1130517865612050452) (lf 7449698319) (lf 7449698319)) (node (lf 16443662517) (lf 127554489745446) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080497671) (lf 112156629106755) (lf 2080497671) (lf 2080497671)) (node (lf 1071961176664227982) (lf 963864884700430380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 891802896575283236) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 1108004263508508720) (lf 3277077) (lf 3277077))) (node (node (lf 17044108140563) (lf 10201333784) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056381) (lf 1032256) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 936857584546742342) (lf 876647) (lf 876647)) (lf 3490125)) (node (node (lf 10551960982613777399830) (lf 85770363273244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5839069255) (lf 1130517864806744072) (lf 5839069255) (lf 5839069255)) (node (lf 13282128667113555558440) (lf 7969876220142187741192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 98966985769012) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 117659019165736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712332) (lf 1130512368188047382) (lf 1712332) (lf 1712332)) (node (lf 16577896633) (lf 108864805060676) (lf 16577896633) (lf 16577896633))) (node (node (lf 3288457225) (lf 7895909108658213191704) (lf 3288457225) (lf 3288457225)) (node (lf 1089970077883973778) (lf 11677974574) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287332425) (lf 936839992360697894) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 963853893275631750) (lf 6198817663272125448220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532541) (lf 116553870278720) (lf 532541) (lf 532541)) (node (lf 8929278100447367282850) (lf 1071971070926241872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440987)) (node (node (lf 1466531) (lf 774706002158518302) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 1130511268005314572) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742797) (lf 828739301008605196) (lf 7315742797) (lf 7315742797)) (lf 83567716098072)))) (node (node (node (node (lf 1597573) (lf 10603749406) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253730) (lf 810734802801426462) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 59928820162629) (lf 137998239137806) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 92369178402950) (lf 14362001475) (lf 92369178402950) (lf 92369178402950)) (node (lf 90671650296583557193433100) (lf 7895990184446622285868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 134704738771141) (lf 16845930564) (lf 134704738771141) (lf 134704738771141)) (node (lf 25502318700) (lf 130857453863016) (lf 25502318700) (lf 25502318700))) (node (node (lf 29139004497941) (lf 756688308737998872) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 12080119860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 138004279394352) (lf 1728715) (lf 1728715)) (lf 3178809)) (node (node (lf 119309428007063) (lf 95667980976156) (lf 119309428007063) (lf 119309428007063)) (node (lf 11806208975238779568176) (lf 954875279644983372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 92369916264488) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 7822338308443889827870) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 1130538755930636302) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 11006246948) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 6442999872) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 11543756844) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426781003847) (lf 16846323828) (lf 65426781003847) (lf 65426781003847)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935))) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716906541208) (lf 98964502806580) (lf 101716906541208) (lf 101716906541208)) (node (lf 1040479) (lf 891820488761327684) (lf 1040479) (lf 1040479)) (lf 3260741)) (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 97926681115943860034904130) (lf 738675560167014408) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 135249057988616) (lf 15638257863) (lf 15638257863)) (lf 3162487))) (node (node (node (lf 1105927) (lf 963864884028997667) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 95668786282536) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879407054862) (lf 1130534358286712852) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 134705544077493) (lf 13288128560) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3154370575) (lf 116554675683395) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622121) (lf 810743594733699118) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061571270) (lf 1130531060825522212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 8560181070686570725444) (lf 3326231) (lf 3326231))) (node (node (lf 10256777031044749778962) (lf 954846689523925016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 2056383) (lf 786504) (lf 2056383) (lf 2056383)) (node (lf 876611) (lf 1044943975603830854) (lf 876611) (lf 876611)) (lf 3457359)) (node (node (lf 855771350710796430) (lf 963856090620674076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044231) (lf 1130534357481406472) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257833) (lf 9002983960264349253640) (lf 15638257833) (lf 15638257833)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 918833285130903604) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 92365419708456) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16309199059) (lf 1130533258909286422) (lf 16309199059) (lf 16309199059)) (node (lf 16577798329) (lf 134153572876356) (lf 16577798329) (lf 16577798329))) (node (node (lf 5435924489) (lf 6420178589958019465240) (lf 5435924489) (lf 5435924489)) (node (lf 64324987412501) (lf 963865983540789294) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384981) (lf 1130531060959739942) (lf 14564384981) (lf 14564384981)) (lf 3309861)) (node (node (lf 31337759301653) (lf 711654507863588892) (lf 31337759301653) (lf 31337759301653)) (node (lf 499757) (lf 954875276826345536) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 1044953871208480856) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 88255274378863047984037892) (lf 774706005782396958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 1130522263121756172) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315497005) (lf 9529851918) (lf 7315497005) (lf 7315497005)) (lf 963853888912908312))))) (node (node (node (node (node (lf 286725) (lf 10940022812) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 7822203200455068467230) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 1130538755796418572) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 135249460641806) (lf 15906676941) (lf 15906676941))) (node (node (lf 1122313) (lf 98962489499700) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 92367433039912) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 11006148635) (lf 1744981) (lf 1744981)) (node (lf 16443580633) (lf 134153707094086) (lf 16443580633) (lf 16443580633))) (node (node (lf 1225023082331226120) (lf 7526983234382605828120) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93089501971846011145191444) (lf 963865983540854830) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (lf 3309863)) (node (node (lf 31337759285257) (lf 6420223628153316507676) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 116554675683392) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1130538760896692312) (lf 7852564549) (lf 7852564549)) (lf 3539297))) (node (node (node (lf 1204363) (lf 774711505823563816) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 117658348077086) (lf 127005338443943) (lf 127005338443943)) (node (lf 12248998395249496195084) (lf 891797947900542990) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040960209) (lf 108861718052886) (lf 16040960209) (lf 16040960209))) (node (node (lf 13624254603) (lf 1597566) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 810742495758942252) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 16846028880) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975227999) (lf 747687701318516772) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86321931657363) (lf 7895981166252251250712) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 12080627764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 1130511270958104632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 972861642219094152) (lf 783712103512260636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187618913452080) (lf 137998641618964) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986815079) (lf 82472499068936) (lf 7986815079) (lf 7986815079)) (lf 3260781))) (node (node (node (lf 4630814725) (lf 810742495423397932) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 954849990877544478) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 1130493676355878932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679253) (lf 127554355527716) (lf 7852679253) (lf 7852679253))) (node (node (lf 774704907278172292) (lf 112161125400648) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 94566456229932) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 1130494776941264932) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 1044936275599491120) (lf 3547567) (lf 3547567))) (node (node (lf 6641530511650192507012) (lf 810731502253277208) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516123) (lf 963869282746941492) (lf 516123) (lf 516123)) (node (lf 1585320401457315920) (lf 1130522266879852612) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 846763051944411276) (lf 954848888547180572) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289221) (lf 828747552714588168) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 8560027915313891016712) (lf 16577781959) (lf 16577781959)) (lf 3342711))) (node (node (node (lf 1543626759) (lf 94566456066083) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160359) (lf 783718700582027304) (lf 128105521160359) (lf 128105521160359)) (node (lf 663629) (lf 738675561106538518) (lf 663629) (lf 663629)) (node (lf 1684411689229664342) (lf 16509747248) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 95667109314694) (lf 6198808653873847435288) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362477613) (lf 810743598894448686) (lf 4362477613) (lf 4362477613)) (node (lf 9076798001593970114710) (lf 91269867372582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 9076770976141740277840) (lf 3490077) (lf 3490077))) (node (node (lf 87421443301511) (lf 954846689523990552) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056363) (lf 13691240524) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 1130537660177088582) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 303139) (lf 756691603649003550) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 1130485979237498892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 9395634188) (lf 7449976939) (lf 7449976939)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 107212853215260) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 98966650126366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135164195684672269221896) (lf 1130485979371716622) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 9932505108) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 548928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 954855488435683368) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 16845684774) (lf 64327403610133) (lf 64327403610133)) (node (lf 1908921) (lf 134154378182736) (lf 1908921) (lf 1908921))) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 918829987938271278) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 138001863180336) (lf 1810635) (lf 1810635)) (lf 3457325)) (node (node (lf 10330573028832560988168) (lf 6420241642551826022428) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228243487) (lf 954875276826345544) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645)) (lf 3260771))) (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 918821190502973470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 972862741193359374) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941737) (lf 135249997512726) (lf 1941737) (lf 1941737))) (node (node (lf 1946263557) (lf 116559171977280) (lf 1946263557) (lf 1946263557)) (node (lf 1062952877763674252) (lf 810742499382820908) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9002984002601856041108) (lf 15570526312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884026638398) (lf 828752495148138532) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670547) (lf 95667712540696) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638497305) (lf 963869282075672628) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338135) (lf 1130522266074546232) (lf 6510338135) (lf 6510338135)) (lf 3473729)) (node (node (lf 972878684850651272) (lf 810733699665920028) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 138004682096667) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 101164197019656) (lf 7449927751) (lf 7449927751)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 94568939257900) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 6420241649148895789096) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436399631) (lf 882790749048438804) (lf 5436399631) (lf 5436399631)) (node (lf 7852433461) (lf 107763280150566) (lf 7852433461) (lf 7852433461))) (node (node (lf 7527046286980775231620) (lf 117653516124227) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 918828890439909420) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 1130504672546062372) (lf 119311441748167) (lf 119311441748167)) (node (lf 3457297) (lf 972891874627551280) (lf 3457297) (lf 3457297))) (node (node (lf 7822230220957683957892) (lf 112160387203096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 14227767360) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1130534361507938372) (lf 843877) (lf 843877)) (lf 3375437)) (node (node (lf 8117414155484147122316) (lf 918820090991411228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 891797947497889800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059760200) (lf 972852292208689160) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 12080021539) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 810740298346299432) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448841) (lf 1130504671606538262) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 118759604551736) (lf 2023669) (lf 2023669))) (node (node (lf 1006739465) (lf 702645109585575960) (lf 1006739465) (lf 1006739465)) (node (lf 12148170899) (lf 116559910174766) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 1130511269750145062) (lf 53332287348809) (lf 53332287348809)) (lf 3473695)) (node (node (lf 118208171532423) (lf 918817895323631640) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 14362329174) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 1044949473161969744) (lf 1990891) (lf 1990891)) (lf 3277145)) (node (node (lf 1351843) (lf 6420241643651337650206) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 738667307924226060) (lf 16040943819) (lf 16040943819)) (lf 13087473688)))) (node (node (node (node (lf 1138821) (lf 774706001822973982) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7822230222052832739358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 747682759824424974) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 114359142055956) (lf 8523735143) (lf 8523735143))) (node (node (lf 83572078723204) (lf 13690830883) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926672416805) (lf 783720897457799212) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530437) (lf 16845832248) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 130856380121176) (lf 2056435) (lf 2056435))) (node (node (lf 7748434236364146507923) (lf 7822176175558769311768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 963865984212058158) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 138002668585008) (lf 1827019) (lf 1827019)) (lf 3277107)) (node (node (lf 119307280507029) (lf 7527046286976412385308) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819218590) (lf 116556688949320) (lf 12819218590) (lf 12819218590)) (node (lf 15906676933) (lf 1130537662861443182) (lf 15906676933) (lf 15906676933)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 918826693899681832) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 918821190503039006) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1130533258372415502) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723298000) (lf 1107967979624464406) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42334217805837) (lf 117653516083264) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 116559775957036) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426915254343) (lf 15973179502) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 828753594659766310) (lf 3285391) (lf 3285391))) (node (node (lf 117108525703317) (lf 7822203197156533583896) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 954862082686779444) (lf 12416622761) (lf 12416622761)) (node (lf 778327) (lf 1130534360702631992) (lf 778327) (lf 778327)) (lf 3178821)) (node (node (lf 1286299) (lf 10469572636) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 1130484879457419272) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 118756383326216) (lf 6912794663) (lf 6912794663)) (lf 3277173))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 774711499716657192) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449862215) (lf 1130522263658627092) (lf 7449862215) (lf 7449862215)) (node (lf 16443547861) (lf 135251071254566) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154370575) (lf 112163273048140) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 963864886713696300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1130512369127571492) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 8560262128882793775160) (lf 3211543) (lf 3211543))) (node (node (lf 47830836387863) (lf 10201579544) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 13690830920) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 1130517868967493702) (lf 942183) (lf 942183)) (lf 3539277)) (node (node (lf 10551960982613777399822) (lf 918820094346887196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912925767) (lf 1130522262853320712) (lf 6912925767) (lf 6912925767)) (node (lf 1621353597059530792) (lf 7969885227341442498568) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3473789))) (node (node (node (lf 11208302727) (lf 98960543318068) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 11275075624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 1130517865746268182) (lf 1728595) (lf 1728595)) (node (lf 2023657) (lf 114362363281476) (lf 2023657) (lf 2023657))) (node (node (lf 5435940873) (lf 702645113209454616) (lf 5435940873) (lf 5435940873)) (node (lf 1482805) (lf 95662343979054) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 1130517866820010022) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 963857191810515078) (lf 6641539521041959993372) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 117653516124224) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1130512367516958732) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742765) (lf 972854491231944716) (lf 7315742765) (lf 7315742765)) (lf 107212584845336)))) (node (node (node (node (lf 1138823) (lf 86865915412510) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 10603724830) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 828747553117241358) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 92369178402948) (lf 786467) (lf 92369178402948) (lf 92369178402948)) (node (lf 90673421238059478307651620) (lf 783720899605282860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307415701) (lf 13288128539) (lf 119311307415701) (lf 119311307415701)) (node (lf 208914994790460) (lf 135255500439656) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 12080185396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 138004547862576) (lf 2056403) (lf 2056403)) (lf 3211577)) (node (node (lf 101715094446217) (lf 783712101364776988) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 112158642536524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 7969624018563054534664) (lf 15369543845) (lf 15369543845)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 92367432777763) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 918821191845249054) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886822541) (lf 1130485979774369812) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 101166076067876) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 13087014976) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 918828887084367916) (lf 61026184060967) (lf 61026184060967)) (node (lf 47834326425623) (lf 16509747227) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 7969930279830390702118) (lf 3416479) (lf 3416479))) (node (node (lf 99516339626117) (lf 810731500105793560) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 7822338320538517733428) (lf 516157) (lf 516157)) (node (lf 778271) (lf 1130512371275055172) (lf 778271) (lf 778271)) (lf 3293509)) (node (node (lf 1286173) (lf 10469769244) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1130493675550572552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 6125057697579801018376) (lf 15638257831) (lf 15638257831)) (lf 3211639))) (node (node (node (lf 1006706695) (lf 963864884029186092) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 783718698434543656) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322920488879407022094) (lf 1130537656821645332) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1103514964915290292) (lf 13959299120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911371) (lf 116561319559252) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719401) (lf 810743595270570030) (lf 3288719401) (lf 3288719401)) (node (lf 8191327264458147414166) (lf 1130533259848810532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424537) (lf 7969930296323065118788) (lf 3424537) (lf 3424537))) (node (node (lf 10256777027746147745798) (lf 963853888912883736) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466539) (lf 1032264) (lf 1466539) (lf 1466539)) (node (lf 942147) (lf 1130531063107223622) (lf 942147) (lf 942147)) (lf 3391829)) (node (node (lf 999886538786652302) (lf 6420223629252828135454) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200121538) (lf 1130537656016338952) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257833) (lf 78074720927756) (lf 15638257833) (lf 15638257833)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 954862082686738484) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 92367432974376) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1071941933532561430) (lf 14295916691) (lf 14295916691)) (node (lf 16577667257) (lf 135253084520516) (lf 16577667257) (lf 16577667257))) (node (node (lf 5436219405) (lf 6641539518842936737816) (lf 5436219405) (lf 5436219405)) (node (lf 31339638464533) (lf 95663954591790) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764505) (lf 1130533259983028262) (lf 119311441764505) (lf 119311441764505)) (lf 3326245)) (node (node (lf 48929945346069) (lf 7822131141761518780444) (lf 48929945346069) (lf 48929945346069)) (node (lf 499741) (lf 963882476215304256) (lf 499741) (lf 499741)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 88255274414891845003001860) (lf 6641611579735509680158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874309) (lf 1130531059214909452) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 108861181181966) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 89620398997528))))) (node (node (node (node (node (lf 548869) (lf 10469531676) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 7895990176750040891422) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333810761) (lf 698139315632504846) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 972855590743572494) (lf 15906676909) (lf 15906676909))) (node (node (lf 2751668233) (lf 107214464090164) (lf 2751668233) (lf 2751668233)) (node (lf 15772000427) (lf 7822338313941447966760) (lf 15772000427) (lf 15772000427)) (node (lf 64327135158341) (lf 11007123492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443580601) (lf 135253218738246) (lf 16443580601) (lf 16443580601))) (node (node (lf 1225023082331209736) (lf 7822131139562495524888) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93091568025198314593337364) (lf 95665967923246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1558297153620230170) (lf 101165472088112) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3326247)) (node (node (lf 48929945329673) (lf 92369446043676) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 116556688949312) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1130533264412213352) (lf 7852564517) (lf 7852564517)) (lf 3162467))) (node (node (node (lf 1335435) (lf 783718705078321192) (lf 1335435) (lf 1335435)) (node (lf 127004935774343) (lf 10603986974) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124497688531386380) (lf 1130512367651176462) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958121) (lf 114359276273686) (lf 1958121) (lf 1958121))) (node (node (lf 7453250302387237781643) (lf 4832387136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 7527082324569524437036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 14496235547) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975227967) (lf 6789149506826970382372) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 99516071190675) (lf 774702705234247704) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 98960878862388) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 891813891691561016) (lf 14832804045) (lf 14832804045)) (lf 3375425)) (node (node (lf 972878684850667668) (lf 783712105525526556) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 2056219) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 90169080578056) (lf 7047274567) (lf 7047274567)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 878300894926897196) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 963857188119035934) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 1130494775867523092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679221) (lf 135250937036836) (lf 7852679221) (lf 7852679221))) (node (node (lf 918820095354028164) (lf 112163272884296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 918828887084433452) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151174) (lf 90170355744804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 1107986671322202160) (lf 3211529) (lf 3211529))) (node (node (lf 7822122132367603810436) (lf 810731504266543128) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 352283) (lf 963869284760207412) (lf 352283) (lf 352283)) (node (lf 193520556818520) (lf 1044942876092203076) (lf 193520556818520) (lf 193520556818520)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 963856087936139292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276964839618) (lf 1130504670667014152) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 747672308155727880) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 11677319203) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 783718702595293224) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 1130493676490096662) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 107764488110136) (lf 16577880279) (lf 16577880279))) (node (node (lf 95668115988618) (lf 6346382606463792283672) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362477609) (lf 11677466670) (lf 4362477609) (lf 4362477609)) (node (lf 1777753) (lf 137999849750566) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 118208171548823) (lf 963853888912949272) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 14227865684) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 1107994370387132486) (lf 1925351) (lf 1925351)) (lf 3473751)) (node (node (lf 319523) (lf 7527028273677414498334) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 10403020812) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 114358605185036) (lf 7315742795) (lf 7315742795)) (lf 756694357796782104)))) (node (node (node (node (lf 548883) (lf 107212853280796) (lf 548883) (lf 548883)) (node (lf 8412526040113757855906) (lf 810734798640676894) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877768) (lf 10403037198) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523735147) (lf 101165002326036) (lf 8523735147) (lf 8523735147))) (node (node (lf 92919001325703) (lf 1597504) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416811) (lf 963862685677174824) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 1269808) (lf 64327135043605) (lf 64327135043605)) (node (lf 1777849) (lf 135253889826896) (lf 1777849) (lf 1777849))) (node (node (lf 12013707411) (lf 756688304577249304) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 918829989951537198) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 108862053597232) (lf 2056413) (lf 2056413)) (lf 3522861)) (node (node (lf 10330573028832560971784) (lf 94568469331996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341871) (lf 963882476215304264) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477)) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 92363272028195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 954849988058808350) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 1130522263255973902) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906709713) (lf 828744798566744086) (lf 15906709713) (lf 15906709713))) (node (node (lf 3020136461) (lf 116553870237760) (lf 3020136461) (lf 3020136461)) (node (lf 8707709974640019669132) (lf 11543248940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 16846225512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 972867685371478052) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283283) (lf 783709902341521432) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953443865) (lf 98962489475124) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 1130531062167699512) (lf 794719) (lf 794719)) (lf 3506497)) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 138005084799003) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 107761266884616) (lf 7449927719) (lf 7449927719)) (lf 3178869))) (node (node (node (lf 10000375941) (lf 94562496806956) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 6641602578033813061672) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449747471) (lf 1130511268542185492) (lf 7449747471) (lf 7449747471)) (node (lf 13724904574675183108148) (lf 108862791794726) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 918828892453707908) (lf 954875276826345539) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1071952929991475342) (lf 954857685445673004) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 882795697320525860) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522833) (lf 1044953867785797680) (lf 3522833) (lf 3522833))) (node (node (lf 7822230220957885309060) (lf 116558433779736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 14362001472) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 1130537660042870852) (lf 942181) (lf 942181)) (lf 3391821)) (node (node (lf 1302559) (lf 954848888547246108) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1130512367248523272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760168) (lf 1044909887320358920) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 11274879016) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510223437) (lf 1130511268676403222) (lf 6510223437) (lf 6510223437)) (node (lf 16577896681) (lf 127555697705016) (lf 16577896681) (lf 16577896681))) (node (node (lf 3288457229) (lf 7526974227183351070744) (lf 3288457229) (lf 3288457229)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348761) (lf 891803996086911014) (lf 53332287348761) (lf 53332287348761)) (lf 3490079)) (node (node (lf 711652314142883974) (lf 954846692342661144) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575917) (lf 1032288) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 1130531063778312272) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 137998104920076) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 7969732107153134878732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 89620398735384)))) (node (node (node (node (lf 1204357) (lf 10603487262) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7896017198347805163550) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 1130494775464869902) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 118757188632596) (lf 7449927727) (lf 7449927727))) (node (node (lf 92368171745412) (lf 14227767363) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926672416781) (lf 783720897994670124) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470319301) (lf 13153894427) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056427) (lf 135254426697816) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 7895963151853741735960) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 963865986225324078) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 138003205521456) (lf 2056415) (lf 2056415)) (lf 3391797)) (node (node (lf 101715094462601) (lf 7895981168451274506268) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356228145) (lf 117656200593480) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 954870334661230632) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 954849988058873886) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301325) (lf 1071941932995690510) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986913395) (lf 7969930271034297679894) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049483) (lf 117660831105088) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060971) (lf 117659287601196) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106488855) (lf 16846274670) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 972868784883105830) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190661) (lf 7895990173451506008088) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 963869282075738164) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 1130537659237564472) (lf 8523604055) (lf 8523604055)) (lf 3195205)) (node (node (lf 1302683) (lf 112160655638556) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 10402988040) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 127552476479496) (lf 16040927463) (lf 16040927463)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 918828887084392492) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 7895981175048344272936) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449665551) (lf 1130531059751780372) (lf 7449665551) (lf 7449665551)) (node (lf 16443547829) (lf 12348489776) (lf 16443547829) (lf 16443547829))) (node (node (lf 253967) (lf 112158642372675) (lf 253967) (lf 253967)) (node (lf 35737416622125) (lf 94566456492076) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976533143) (lf 1130522264732368932) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 7674737355146901635140) (lf 3277079) (lf 3277079))) (node (node (lf 47830836371475) (lf 83567716073496) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 14227767368) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 972886381565771846) (lf 843843) (lf 843843)) (lf 3359055)) (node (node (lf 105014031999119) (lf 954848891365916700) (lf 105014031999119) (lf 105014031999119)) (node (lf 5839052807) (lf 1130531058946473992) (lf 5839052807) (lf 5839052807)) (node (lf 1621353596925313064) (lf 7969930263337716285448) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 107214463828020) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 92363809095720) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839167571) (lf 1130522263792844822) (lf 5839167571) (lf 5839167571)) (node (lf 2023641) (lf 118760409858116) (lf 2023641) (lf 2023641))) (node (node (lf 5436219407) (lf 6198817661073102192664) (lf 5436219407) (lf 5436219407)) (node (lf 31339638579221) (lf 918829986595995694) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287234073) (lf 1130522264866586662) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)) (node (node (lf 1253401) (lf 86871887822876) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 6443040832) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 1130537660848177232) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 29140078370853) (lf 7895981169550786134046) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 1130517865075179532) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 7969930265536739541004) (lf 7315693645) (lf 7315693645)) (lf 918823944382414872)))) (node (node (node (node (lf 1204359) (lf 86866250981406) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 10603790366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 1130504671069667342) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 135249863294996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 786499) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 783720901618548780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 13288824902) (lf 134704738771093) (lf 134704738771093)) (node (lf 25502318652) (lf 135255768875116) (lf 25502318652) (lf 25502318652))) (node (node (lf 46732801155093) (lf 774702703086764056) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 130852286480432) (lf 1728667) (lf 1728667)) (lf 3359035)) (node (node (lf 119307280490633) (lf 783712101901647900) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047702584) (lf 116556689047636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 78074452492296) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178861))) (node (node (node (lf 4630618117) (lf 92369916510248) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 918821193858514974) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 9932333076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 108862657576996) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093893) (lf 8456241187) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060943) (lf 954857684640202796) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426781003799) (lf 16510050422) (lf 65426781003799) (lf 65426781003799)) (node (lf 3449251) (lf 8781623047872106397734) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 810731500642664472) (lf 117108525670533) (lf 117108525670533)) (node (lf 499739) (lf 7896125296833490157620) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 936856485035114564) (lf 8523603999) (lf 8523603999)) (lf 3342661)) (node (node (lf 1279055281468424212) (lf 10470015004) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97926681115941660810297348) (lf 1130494775062216712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 738665108900970504) (lf 16577847527) (lf 16577847527)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 94568939520044) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 783718698971414568) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879004368910) (lf 1130538756333289492) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2023543) (lf 14496235568) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911367) (lf 116556688949315) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477615) (lf 7527082325669036064814) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571222) (lf 1130534359360454692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044749778950) (lf 83569326686232) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466523) (lf 116561923440716) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1130533262130511942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597)) (node (node (lf 999903581552459926) (lf 6641584558137745408030) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661100425350) (lf 1130538755527983112) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908965) (lf 7969633027961332547596) (lf 1908965) (lf 1908965)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 963869282075697204) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 954855485617012776) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 1130534358420930582) (lf 16309215443) (lf 16309215443)) (node (lf 2007273) (lf 114362497499206) (lf 2007273) (lf 2007273))) (node (node (lf 5436219401) (lf 86871619387416) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864357) (lf 95665967857710) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384921) (lf 1071947981182058534) (lf 14564384921) (lf 14564384921)) (lf 3162407)) (node (node (lf 31337759301641) (lf 7895918118056491204636) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 112156629106752) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 1130533263338471512) (lf 7852630117) (lf 7852630117)) (lf 3473761)) (node (node (lf 99517413531813) (lf 95668115193886) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 1130533258238197772) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 114358739402766) (lf 15906726093) (lf 15906726093)) (lf 107212585041944))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 783713203023888414) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1130484879860072462) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 7969930266636251168782) (lf 15906480301) (lf 15906480301))) (node (node (lf 4899151881) (lf 524323) (lf 4899151881) (lf 4899151881)) (node (lf 11745452171) (lf 7896161319033439420456) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 16845668388) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443449529) (lf 118761215164496) (lf 16443449529) (lf 16443449529))) (node (node (lf 1543675923) (lf 711652312464211992) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 7822338317239982850094) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 138001057775664) (lf 1827037) (lf 1827037)) (lf 3326251)) (node (node (lf 48932092846101) (lf 756690504137375772) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 117654187327552) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1071984265065775208) (lf 6778560549) (lf 6778560549)) (lf 3195235))) (node (node (node (lf 1597579) (lf 783718698635870248) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 10604232734) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124496039062568972) (lf 936833944174329870) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040927441) (lf 118757322850326) (lf 16040927441) (lf 16040927441))) (node (node (lf 1155085) (lf 112161125400640) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 7822230229749414133804) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117540287063797563540) (lf 14496784472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1720444884563640414) (lf 8560036937906308562980) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235091) (lf 774702707247513624) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542185) (lf 918833285130879028) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 1130512370469748792) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 7969822186296669536392) (lf 98966515908636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 138001057775643) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 91268592222216) (lf 7047274535) (lf 7047274535)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 963857190132301854) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898083468) (lf 137998641790996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564565) (lf 11140464678) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891447050372) (lf 116553870278723) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 954857684640268332) (lf 131403384938639) (lf 131403384938639)) (node (lf 103366625961301253300994070) (lf 137999715532836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293449) (lf 972886377069330480) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957885309074) (lf 10201071640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455200006170) (lf 589888) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 193520556818512) (lf 1130531062973005892) (lf 193520556818512) (lf 193520556818512)) (lf 3342663)) (node (node (lf 990895282651873428) (lf 85768349941788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 954875284410613892) (lf 882790748243132424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (node (lf 663625) (lf 1130494776001740822) (lf 663625) (lf 663625)) (node (lf 16577781975) (lf 108863999754296) (lf 16577781975) (lf 16577781975))) (node (node (lf 95668115988614) (lf 6420169582758764707864) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 11677532206) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 828753601303609382) (lf 53332287348821) (lf 53332287348821)) (lf 3359007)) (node (node (lf 118207768879239) (lf 83571340017688) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 14228111444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 1130538759688732742) (lf 1892547) (lf 1892547)) (lf 3178841)) (node (node (lf 352291) (lf 7822176178857304195102) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 16845471756) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742763) (lf 127552744914956) (lf 7315742763) (lf 7315742763)) (lf 10939990040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667432988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 810734799177547806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 630859) (lf 16845488142) (lf 630859) (lf 630859)) (node (lf 69826438324271) (lf 107762072190996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 92919001325701) (lf 589891) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964941) (lf 92367433236520) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623812) (lf 2056240) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15638143161) (lf 127557845188696) (lf 15638143161) (lf 15638143161))) (node (node (lf 12013723795) (lf 756688305114120216) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 7896161322331974303790) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 138001997414448) (lf 1810587) (lf 1810587)) (lf 3457327)) (node (node (lf 84122774184073) (lf 774704902110019612) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 112158642372680) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445)) (lf 3342691))) (node (node (node (lf 1089541) (lf 92369916002344) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 963857187447767070) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1044920335231418382) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941713) (lf 891795194289455126) (lf 1941713) (lf 1941713))) (node (node (lf 5167620109) (lf 116561319460928) (lf 5167620109) (lf 5167620109)) (node (lf 1062952877763625100) (lf 11543314476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834291348) (lf 15838961772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 1044925280483147812) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657349) (lf 783709902878392344) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405154423310975000) (lf 98964502741044) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523620447) (lf 1130533261190987832) (lf 8523620447) (lf 8523620447)) (lf 3522881)) (node (node (lf 237595) (lf 810733701276532764) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 1130480481410842632) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 108860778528776) (lf 7986798663) (lf 7986798663)) (lf 3195253))) (node (node (node (lf 11074117765) (lf 94568939323436) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449698375) (lf 1130512368053829652) (lf 7449698375) (lf 7449698375)) (node (lf 16443662549) (lf 118758396592166) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 112161125564492) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 954857687458938924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 1130511269615927332) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 1071975465952673840) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 786496) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 1130538759554515012) (lf 827459) (lf 827459)) (lf 3457357)) (node (node (lf 10551960965571011592206) (lf 963856087936204828) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 936833943771676680) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 7969822176946659196936) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 112161460944936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223433) (lf 891797948437413910) (lf 6510223433) (lf 6510223433)) (node (lf 16577896665) (lf 135252279214136) (lf 16577896665) (lf 16577896665))) (node (node (lf 5435940877) (lf 7822122132363240767512) (lf 5435940877) (lf 5435940877)) (node (lf 16308920467) (lf 11677728814) (lf 16308920467) (lf 16308920467)) (node (lf 48934106505241) (lf 1130512369261789222) (lf 48934106505241) (lf 48934106505241)) (lf 3522847)) (node (node (lf 7895918115861830975622) (lf 963853891597418520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 112155286896704) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 1130533262801600592) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 1400995) (lf 774706001621647390) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 1130504670935449612) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 747674507178983436) (lf 1941613) (lf 1941613)) (lf 107212584779800)))) (node (node (node (node (lf 1335429) (lf 10940039198) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 810734800788160542) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 85221681004558) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 127553281785876) (lf 8523735087) (lf 8523735087))) (node (node (lf 756688309476966532) (lf 14228676692) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403915789) (lf 7822203208151649861676) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 13154607172) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852630077) (lf 129757942218856) (lf 7852630077) (lf 7852630077))) (node (node (lf 29139004465171) (lf 756688306724732952) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 95665968119854) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 127553751547952) (lf 1826971) (lf 1826971)) (lf 3424565)) (node (node (lf 119307280507017) (lf 774704906270769180) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738222010417) (lf 8456503368) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 1130538762775740532) (lf 16443547845) (lf 16443547845)) (lf 3260777))) (node (node (node (lf 4630585349) (lf 92365419511843) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 86869874901022) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 1130534357884059662) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986896947) (lf 91270471270436) (lf 7986896947) (lf 7986896947))) (node (node (lf 112710479093899) (lf 10939531328) (lf 112710479093899) (lf 112710479093899)) (node (lf 34637904994343) (lf 11543511084) (lf 34637904994343) (lf 34637904994343)) (node (lf 65426915254295) (lf 16375513115) (lf 65426915254295) (lf 65426915254295)) (node (lf 3318163) (lf 1044926379994775590) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 783709906502271000) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416524441) (lf 98962489540660) (lf 12416524441) (lf 12416524441)) (node (lf 6376054815) (lf 1130538758749208632) (lf 6376054815) (lf 6376054815)) (lf 3227973)) (node (node (lf 1269907) (lf 116558702215196) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 16845438984) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375)) (lf 3342709))) (node (node (node (lf 13221798021) (lf 954857684640227372) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 774711501327269928) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322848423588385046542) (lf 1130533258775068692) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443416757) (lf 13153894448) (lf 16443416757) (lf 16443416757))) (node (node (lf 385039) (lf 963886874261880899) (lf 385039) (lf 385039)) (node (lf 3288719405) (lf 98967723868206) (lf 3288719405) (lf 3288719405)) (node (lf 135804116066455) (lf 1044925283906158628) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293463) (lf 7969885260326791331908) (lf 3293463) (lf 3293463))) (node (node (lf 10256524826167014998022) (lf 918817891968090136) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564827) (lf 14362001480) (lf 1564827) (lf 1564827)) (node (lf 942187) (lf 1130522267014070342) (lf 942187) (lf 942187)) (lf 3408207)) (node (node (lf 122606218043535) (lf 963856088607408156) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 1130533257969762312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 8560262102494514708488) (lf 1908967) (lf 1908967)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 98960878886964) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 963862685005905960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (node (lf 2023609) (lf 127556503011396) (lf 2023609) (lf 2023609))) (node (node (lf 3288440841) (lf 6346391613663047041048) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864371) (lf 954858784151830574) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691760790363645214744) (lf 1044926383417786406) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260709)) (node (node (lf 13745439023113) (lf 711654507326717980) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 8456306752) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349)) (lf 3375457)) (node (node (lf 88255274414894044227608610) (lf 774706003769131038) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 972862741059141644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 90169483231246) (lf 7315693613) (lf 7315693613)) (lf 954846689523949592)))) (node (node (node (node (lf 1335431) (lf 107212987695134) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 112160789856286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 882790748645785614) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 10066722838) (lf 16040960233) (lf 16040960233))) (node (node (lf 2885787659) (lf 1597536) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206597) (lf 16845946950) (lf 134705007206597) (lf 134705007206597)) (node (lf 25502253116) (lf 135255903092846) (lf 25502253116) (lf 25502253116))) (node (node (lf 46732801187861) (lf 7527046284777389129752) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 138004682096688) (lf 2056395) (lf 2056395)) (lf 3391803)) (node (node (lf 119309428007049) (lf 7822203199355556839452) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702576) (lf 117656200675414) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 7969633025762309292040) (lf 1892455) (lf 1892455)) (lf 3195245))) (node (node (node (lf 2483200005) (lf 783720897659125804) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 7896161313535881281566) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 10403086356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056519836713138) (lf 114360215797796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835717) (lf 8456265792) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 963864884029161516) (lf 61026049777679) (lf 61026049777679)) (node (lf 65427317907527) (lf 16846340214) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 891813885987192880) (lf 3482023) (lf 3482023))) (node (node (lf 117110136348821) (lf 7527082313574408159256) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 918833288486420532) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1130517868833275972) (lf 14967038111) (lf 14967038111)) (lf 3162439)) (node (node (lf 1279055281468424204) (lf 85766739329052) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926681115943859833552900) (lf 85221278351368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 6789140484234552836104) (lf 16040911047) (lf 16040911047)) (lf 3277175))) (node (node (node (lf 2617319431) (lf 94564442988588) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 7527055300772736909352) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 10403102742) (lf 1712209) (lf 1712209)) (node (lf 69826975260759) (lf 15570108464) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 783713206178758790) (lf 10939777120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 7822230230848925761582) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 1130537657895387172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391773) (lf 8560262135479863541828) (lf 3391773) (lf 3391773))) (node (node (lf 87421443301523) (lf 83571339952152) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 117661435084876) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1071965573368102982) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 999903581552459918) (lf 92369580261406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457193447558) (lf 1130481581190922252) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241449) (lf 81373255860236) (lf 15638241449) (lf 15638241449)) (lf 3473791))) (node (node (node (lf 13355901063) (lf 98962489376803) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 963862685005971496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1130537656955863062) (lf 14430134419) (lf 14430134419)) (node (lf 2007257) (lf 118760544075846) (lf 2007257) (lf 2007257))) (node (node (lf 1225005487863463944) (lf 711652308303462424) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64325255864341) (lf 918829986596061230) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368537) (lf 1130534359494672422) (lf 14564368537) (lf 14564368537)) (lf 3211559)) (node (node (lf 48929945346057) (lf 711654511487467548) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 112158642372672) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 1130534362850115672) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 95119098552453) (lf 783713200876404766) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 118756785979406) (lf 15906726061) (lf 15906726061)) (lf 83571339714584))))))
set_option maxRecDepth 524288 in
private def p27918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ba1e5c3ad079540d629381c4a0570eb481547c18e8a1f0433150338bc617ea818c5b907c140be15880e2a05b0e9c8009019202340443a2502b80a210ec1e4502980c2405a813c7230f8540963e487870ab91f063ba87c0a04707b411646b78d6e1cea3dcc7c70f7116c60f2805f0b6140861d280370779406e0c88f829f870eb480d47359f861cd280fc0370f9940760f285b18b62087280dc055079540660f285b304393e362dd8f8ca02f0e9c2d784b307ad40563c885ce8f371e6c382501385fe1bf47fa50118eea1c0a807c745201b40342e5456b8b7a19a42b5861ca01b1dd43cc500b8e7e1e42804c2bb04351f361d28583090e0ef2270c3af0f99137e26f851109c13d660408f58a00f13ec802c47709b918e631c85970ae1400e24483bc9f6b165c24c8fb49e0f0eb4783479b8e461e6c2e650018b5e130c1eb4fff9fc201847fec7991ff7022c363c7750d8d3fe60cb8071012d3fde0228fd49f53078c7d44ff583ca169c034821c87b70ebc1ed46d583ca041c0bc821d02b61c043d486d49fe709b404c4ff180f60f7a191c20302820c7e191834b063d3d1e0408f469fdf059429f84dc9fdb04cc29384a89fd70dc41bc8aa09c1b3fac70681851cd53fae0c181891c29390e7f58fed1c8609347364fed84a2096471d4feb9b6a36ac1278da49fd307ac027820a9fcf0e1c2988f989fcb042c0a14f09804602dc7844fe381623e7c2fc829d0fa61c2e3d5870a8e1b1cc43864fe18b4a17427efc59b04253f7624b85228e1f028406142c18e1e0b020fcc1e300760a5c0fc4fdb821605227ecc13f06393f5e05080e281bf028406f4fd58142031a117c1ed0b8a08ba390c3470e621c820e4c1b303913f4e05080c49fa306e40d980c48f5f1f243d74fcf814203827e6c1ef050600b27e5c01f0ae13f261d3806d07ad1ece3d487b29f8f01540a24fc583da17042b846f38de63f0e3e486c49f83173c7dfc21b1f7b039c3c84fbb880e0fbc5e64fb99a6a0bec62d4fb7891e1f443aec7c50eb93ed61d687cd80960f2a31ec5710d2618f429146bb8f9a1aec3bc854487770e941dd4fb38de21cfe3e3873e9f633ec47d98e510466390a7d9c24b047e38da7d8ce391cbe08e47234faf83c607e27d6c07101253eae1d2857907f60eea7d4c2fb0af600fc0fd47198af20ffc2e846fd865e1bf43e387189f4f3e9c07d80ed1bf93e9e6ed80f51bc93e9608581449f47103c21140cd82ca14fc0f040c98192004c0664f999f3215127d0c1b1071603640e9476b870a1daa7cfc3790bf21a7a7cec3710a563e6e2a38f99873e077e3bf87810e5907760da81dc837b143c28381de829b06bc2a2848b0379051e0a380150299026e0f580490b320c4413382108133026c00880989f2f01541e34f9588fe00ac00e84dd09b6170c1ef43e380fe0f8a7c9c5471f231aac7c7c7d90eed1b6e3e286da87c70ebc26b85c307c53e360f6826304593e2603080f71f1239627c5c57b03f10f861d783e09f1303dc02f80591eb2391a24fc495093e148a7c3c5a10ba53e1632b86908ed70dc41cf46b38d661dac27b4f83821605c21eec3af07b93e061d681eb00ae00b27bfc4770a450c2e185831506cd3db67b684f69efb3dec2e847b585020a92367c00700021b3a35bc6b70f6930d661b8c350a453dee7ba87929ef3166c02b83c89eef1dd439d46cf82421b3c27b4f758f921bca1eec4d107b93dce2dc8f6687c313441f04f718912258a086c10d06cd3dbe08586fb80a60c5c0a446b98d721bea052c1b901493db63cb8f6b8f521daa7b4c3af07b93d9e1d783de9ecb16fc7b1c5c705953d661d78f629e0b3ce460b46ef8616166431d865a8d871bbc2a386c30f051b9e7ac86e68eb33c143ac4f638b8e0f7a7b0c5c504593d7e0f6822e9ebb042c0b64f5b8702071a3aac7551eb31f6c3bb4f57827a04ac0164f5585020b3a0e3c527038d3d4e29284a69ea30ebc1f14f4f875e171c1f14f4d83da171c1174f4b88ee12b279fc7db0ea91ef609087390da31ea436847a18f7a1e82367cf3f0d9d3d263e487349e8f171c11647618fb61d827a2c6df0ef11afe35f87588e131f3c3844f439df61de235ec6bd0ec53d0639d87750df13cfe3e487689ddb14a47764f3d8ba23cee39a87c90f253ce60da81b901c13cde38b87c50fa13cd614082ca9e671b043ea4f31814e17bc7934f2f82820f0c2574f2d8fb21f2a795c0bd03913ca60f781f106cd3c9e14082aa9e4b3c3c1ce4f238e4e1b7e3e786de9e433c3c1cd4f1f83fa3c761be82a49e3703740ef47158f9e1c5278cc47509913c5e05f820705593c5608a864109513c4e140837d06cd3c460d781bc9e1f3bec3934f0d86fe3c2e09883a09e1307240e2837f02913c1e2cb83ca81cf1f1c37e40e581ca006c073472f8d861cba3c2c5390d551abe35787850ab91c3e38786aa9e0b1eac3ef470f8fbe1eac3874f03821600b2780c0bf05553bfe0da81de9dfb11dc2544efb8f9e1f3277cc7251def1f6c37346ed8fc21e0437647d98fb61f6277ac0a705553bce1be82a69de30e7c777c7d90fb61c92776c1b301820e040e446e3870a0dbc0d782d5073e02b439681bf0d831b0437143a38a5a151a0e3c1b30266071a1d0c1b3038d0cee1d1833b07413bae0d7836f03793ba60d88531070e0742773c41108793b962f683610a45) (q (ReplayFast.packedGroup 6 0x435a879c10b061e0522266c0570795132e26684cb0a451b4636881faa1db15e487650f18b0e0eec7d7841705163f52877c58d0f51419e02a90668f5301443d450ed877a0eec23a90eb884a1d3c38950e984be42b2804c5ad2011439e134858f21cb0c3c10850df85fa437a871c587077543862dc8ff0a1bf16140fd45ed882217b2368c6d1024143762e3822aa1b701cc04b50d987de173a7d6c1971f593cf679e83baa05f01bc050902ea1af00ec1488faea1ab010417d81faa1a701241358ff8a1a301a410e50cf89a24152866c75d0a09432e2cc8210a173010c1f490b903f5432628384dca18f157c7b350c58abe083a861c37d1e4d43060b08112a17f418431950bd80e642b285dc58f041d42e67ba87931fc142de021858721660bec85ac73d0d7207ea859c489077942c632b84aaa15f3df40f150ad8b76408a855c59b042142a62cd820ea14f413c25a86b38d661d0a852c071032a0242851cfa9214315ec7be509f9f5242767ba87930b991b4636886f6a137012c04a5099893a052284bc13106fe14a41d05095808615ec2e787931e923dd41dd8faf082e0a2c7fb50938af6174282fc043077a07ec241905ea0a3169c122821a888f017c1229050888311042858446a12340bc847c02302e140be2d9806d01ce40bc10d508d8c0e18ca7afc2c70b823d7a797c2c71e5d40468088fbea1171e4c7a484631f5541f62bc907ca09f01ac82750898a8a1c1c3bc4289851215c20a2c19d0289421e2528148a10b10647d5414589060512841c575201d420636f8eeaa0ff15d42e5507d8e763efa813c069204d41ee3c985caa0f31c4436e50778f32152a83acf490f261c62839c12d022541c62bb85d09f7f00f47df506f8b060ef27d1c2b904353ac617581129d4f3a9c7588ea5047e3aaa6fbc529038917562468b8a8ba73e8c6fb454b8baa152c2e94fa3a0aa3e8c71f506789463c1a82ac0751ed13b9603a8ee4a05b104c052501399a2334c29150119e763ffa801cfff0af201043c98f490779400603282b90b4e086a7ffc5790b9d3f8e3c885cc9f83404480c4fbf88363eaa7d1c44b1c793e2e2bb85d49d4f3e2c757823b1d4d3e2e12182551d453cbe2e0822a9e5715e47f04f1b8aea1732007c6d1001d3b962dc8f508fb70fdc7ff47cf8b4e3f023e4c57520a91f1e2d38fbe8f8b169c80947bf86f23f8a3d5c6951dc91ea61d690668f1f01f47c1478d87e6411231cc3ad0c711e2e036902c8f130e9c80041e383c63e2a3c0c4611f451dfe2928f2e83a706c40e947758a523caa0fbc1e303ed07ee0f181fa837f06bc0df43b9874a0ee21dfc3a5077d07460d881d0839f06c40e7421f83ca087a10bc1e5042d0f5e1d383d68437079410d421983ca08623b9c3911e351cc61ff90028dcb1cc437246cd8e621b323a8c7810efd1c8e3c0875084ff1c8c13f46c98e461b2235ac7750d691d163ba87448daf1dd436b474f8f561d3a3a4c7ab0e911b2e3d586ca8e2f1f1438b47078f9e1c1a1a3c7cf068d1d363e7874c8e231f6c38846b18f521ac23b8c7a90f7d0ba63e482e88d5b1f1c356455d8f1e15723b7c78d0ab91db63c5855c8e3f1e242ae45058ee21412389c7730a091c463b685048e0f1dbc28243478e3e0d1a174c71105d11ac638982e884ff1c1c13f400f8d62003a356c6ad001d1ad635a800ea06b06cc81a4ff3833e3fca80cc06d203140a61fa90289fe30ebc7f84fdf83d63f7a0fcc58103f103360da80cca0db14ec7d04fa9849e3ea27cbc3ad1f2d0f7603f83dc87c301fc1f04113836e044a31fc6930c7d08ae0f6822a845307b41144415876210520e1c1b3038507160d981c4839706cc0e5421383d6084a108c1eb042108360f5820c841f07ac107422783da089a1e3c3ad078d0f361d683cc8bdb1a542f642f183e20bc2105c1eb0415076e0da81da83c306d40f041d9836a0762835c37b0d390f261d683c8878b0eb41e2506980fa3d827c6c07d1f193d360408f4c9ef30eb47bc506788660f22832c15f00593e4e1ff8f92855f15e439d900285530aa41a682aea00701048014fc1847e3f02831c07520c316fc7b3502b8b2640aa116c1ed0b8208b282fc2f30291417603982611ec11c163918704a0ab09542e75027848641527dfc23f03ca3e1c15d8fbea02708fc2e9415b8c6a130c0ad4fc183ca0aec7e0500d80963fe239dd00d0e753e4e02087191e76400a3b1c52f1f251b66121901282b7056c33190270db11326282876309913ef67de85d0a0b7004c071505983da17141144f098a523c227b0c1ed1ec11d6e3bc87cf0eb5400e1d285792005415e7918398a09f0e9c8274fdd81023d3a250c4a11fb90ef61d283bc843b079410e505583ca169c10e505380fa08ba828c033030a022a827c4b507ad40260f29008a09b14143b1c7630f8a1dc2051c0a30a45412e03d8f50a09315e4823c5a10b9d41162bb8fe0a0873cec7f047358e6a022a81cc19b207140c603f90308dab01a436a47c38a4a12a23c3c5b907bf0ebc03a83de801716a42f186630f761f0c3e487230f0e1b642ae800b02b51e7e3e4879ea083160c246864ca07f0a542bf841f206540f601180e8a077067481cc047012d3f0e2c68fc28f6f1c1432687230f6d3f0e24d8fc28e3b1f6c38e8346a06f067402380929e8f07b47a344af831e025a255c4ab0a12) (ReplayFast.packedGroup 6 0x35145e580810bd201e422a835c8bd334341298d2486bb306c1298c16845319e411486d1176a16ec3458bca84532ee41188bbf1a8a004485d8589042200840f5835d0a3a08a41888bc2845308c42c48bb9177e3514008821100421b445da81eb06c20d5c1ae851d179601e411482cf0bd215c4328863e97972f2c6738ce2979708f41208d04978718fc8b04bbf809e30fa5dcc6d117962efc5dc86d1048e1a2c5e14bcb98de33143458bca98df0934124868b1a09317e3d9864c8d6f1adc8204c3f8b2a0a8c1074c2ba3d647b422a8d708da330ac64480730da208c46468d4523664792615c6d1192208ec64646d18462145c28e86d102ea066c0cf819518de30ac0f68f6123c613748568f4f1a82317c64e8ca7187e325c65e806b199131ee21b8fd098571b440ca819f0a2e14746158c7b23b63b9263dcc6f18560ebc8f08cc0985731bc79c86d123d2065428b851d033e136c1b083570cf2187c6154c6f8da206540cf806f00e601d48f485170a3a136c1b0835723ae19e4615c2d318de33f46158c231aca357c6aa82bf096e2bb2615ccb308aa30ac25a8aed0c2e2daa637cc0918f631ba8d9c2a3236531ee22a8c7aa39b00440228d449983330468b91cd19c51b4611880988b0b161418086d0a3ff1a3c18e51fd80a210cc7e851fb86c20d3c0d981b9018a032402782a6a3f3011404a51f7836e06e40f68081005947860db81b923c147d618784a8a3e714f40e951f18aea09142e751ef86f61a7a86ec08121b91c2e385872aa3db11342258d5ea3d7148428b850f0a3a309c61a8449184547a66468cab047e322267bd1e919c6095c67b51e9847a091468b51e78572292a673c25319cd475e00f80210b6a475a090c23b14b1003e0078120981b1c743bb4be59a8a32345f280ed01ee30340378bb49a8b32345f280ed1a8935e6021858723ce435a6a2cf39181935066a08d7907d20ffc6aa4d419a7235141f98d409af335e46ac51c38b26012c8e14d7987ce35e2795c3e91e55479e7a083baa143428487d51b3809246ca650cca1193a112465951e5990a091c64851e3836e06e41d6804b005947860f580490059477e17e8a4ca3bb3ce461a51db8cf213728ebc58906ba14742f485710d0a19e431f4cfd99fa33b422a8c12999312243594bcb8492094c66442d180a60b425e3d061178e100c1fb91d6978f2f2c1f48bc6979f2f3c20184071a792f3e5e783fb178d3d8e1b08357037206d40748f631fe1476602d805d18560f8460451d7a0c234e28eac06d0f9d43ee12590faa3a7092c2a54fe580aa3f928e8c06107ad473e2f48fc4a39b08e466251cb8af215ec6848057198947262d185d0a38f081c15251c58b26470e21883c8a0230fec80851bf80c209348df51c1848246fe0c4808aa37b34342248d10a37707e437c86c7222946e616380e88f4b1e947bb83ba98c7171c7f8416d836e06d40ba817702da318a8dbc531230d46d62dd822aa36706dc0dc820f03d6158c01651b1870e0e72660d1b1049608fc66051b199ae08cc67b51af8aa217328d6c24b215d46ae125909d03c51ace25986b3202d0836188820c816702cc0df51a98c363d9a8d3c3370bc2069c0298278a34b17f43018570a3473c9434f45eb8d2a17ac29151a183de07b416450b1828242c28cfc16902d600b28cec52f035e1c1a168c31705a1465613e80d72329466e295852f1711466629f816503b51d9622b86bf0ec9465e29f816503b9465616b82c1871a185c1605193a3063d142a2519188d214b48c7d183231b3d142a346cd8d9a1e0a8c5c0bd0395462628c851309b9461e0e991858dce15128bcc4fb22f1460e1bb80ad037d46062978531146145fe23a84e9092145f6098831e85a3166410942cd85a20d541665035826640d28b7c37f22dd45ee89d8f9ea2f304cc25351779dde1aa28bac0a7038545ce13e82d70f7d1f46091847f02251d763ae87d0a2e30e3c29e86aaa2df04c40e15141822a45028b6c07d1eb945ae2ca820c8d4317e435051698b321a428b3c5e104f1459620784248ebb1d7424851638c0a45862ff8570a2bf0e24354515d86ea192c34e515b8a26110a8acc59307953c86790869ca2af3c3c34f5155895214642215153827212a2182c375060a1a728a8c5970791453e23d8112a29b08dc75b475f8dca1d7a8a5c37b229317bc34f514782620c728a2c1fd0635450e23b84daa283190418e513f80f200b289ec08d04f144ee3ea87510a8144e6133912ca26f0e3c35491358dda074a899c6170d553cde08c8f10860b3cdc182513186b60a9a897c13f0741123e3ae848ea25b012404b512b8b860f7a391c7230fa944a62cc820ca24f014c105512580fe3da286bc58721ad448e123911aa243163c88fc049041d447612390d6a133042c0c9804d2131446e02190df1e821f3288cc0e720313c0e03b8f02a22f16cc10d4f5f80f23d7a37dc49d0df540f603b903d02e544567c4808aa22701ec83047358e6a1f32837c48d20dd444601b87daa21f166c3d44f2f80f23cba886c6c70f32442e2d385d0a213039c10e5107806610048595105809e083a881c4070a9513362cd84cca1cf014c873505f8b0e417a880c07d204543fe0298599062e084287ec051078d43ee2bd90d6a1f3166c02b83cca1ef1c9c1ce50f5806e022a83bc6c720ed3df62bd85a11efa))) (q (q (ReplayFast.packedGroup 6 0xdfc1d04d4586fa08246a0c281054d34f630c861b0ae12f1e1f48bc68e7b102439e416f880205ba69cc5a723e134c602f91c09a4b0fd48df4d1d807646ea68bc587217134462d290d89a1b004c7844d098b4241fa682c577239133f623b917899ef14e48ca4cf18a7a44da676c37f228d339e1b98f3699c700c488a4cd786fa4512223c409088d33461258f7c999b01048594cc980ca3e8a358c1e90d610ba60f482e884ff079c13f46d982f21b62059c377016530fe29e8c3e998b0dec0df4cc180ea47e2657c04321c532ae0369116841b16641064ca78802407a650c04120dd32760c8916c8d430de43504c978a4e44ba648c23f20011e2603587888eeb06cc3ba4773836a1dca151c5950545323602b90a8991309ac8904c8580ae3f7a63dd02b054931be1d081c901423d5a625c13d039530fe1c786a8986b0dec36f8efb1e2245048354c2f823630ae1bd8f10984f14bc2a24c2397f215c434982ed1e252fe6111861b1e6918ee0988331063e0c6431d82eb0ae2186c6024bf78a56151204ecbf917ee148a01cc349054d003e04e8039001d307e29b815303a1306e2768548982f15147c786a89827195c8a94c0986b60d2c0fe82a6980b0b2c16780a1227d2f961be833303fa44c48a24bcf815e06fa5e5c1fd04f110e630b8b028547013c1518212885b10b421c8522978f00dc2bc87db0b4a15e47f080370f261e447a4873f077a13a48e847658a6611d43b284c6978700d42bd87da976b017c828473d8af21cec80f46d19e923dd482f46b98086161c1de467980e2042c0c781708bd33ef410d41778af20ffc3e7402f805e2ed45f28caf239a05da229c5870086114a287c093012a067c1384453a0de0c0485a41b98086161c7d74177836606e4061805b8c0e0312017ccaf005e18b402d8c9d02ee3ce42298c8c82ef323403d845280b7016c6578be518f605dc5f283cf191a143c61581b50a3b01e47e7450f86c20d5c0da82cb01ca0f3c07891ea88a703f428e443180423f2a114c16d03063fec37c405b995e00bc02d81770c5a32820bbc02f0c3e32ba0b7c1851ee105b62c390d480b700447b9802f810632bc5f2802f205617a465583f708062f3c69c86b900222f1c7b18678805f32ac5f28083195e06cc0dc805b075e05dc0b6802f006e00d401991f7179605bc0658453182d05b60bb8be502da10c41148be500b605dc0b68431075e143c8fb80510da1143e5f2817702da10c465781b703721b447c084531c7e35c46888cf10af6143a368cf391a1219e60788c1e88a7164c3d44431995e2f2c0088fd082db05dc02d8be5195e05b4008807b18f61474688416d82ee05b4114c2290da23ce428e42298cf232ba0b6c16d0af205dc02d8be5010608a41b083570596114c6718d111a3a1ae402782731ec610c452e46b998f632ba229cf3901e2304c229850f80be1f3a0b6c05b075e2f9404091f7009a3234078816d1e7230120b6c521075e47dc02785c7010215e411480f108a6143c2d087930f32400c7ba86c7091205b40458f3923b1148604090608a3b03c4613450fa092114e29085170a1e14748ee416d82da04740fd417782ee004407e80f31e0906b62bc910a82ef05dc5f281ad195e06cc0dc80fd0186306c7a08c2e835b3f445f2417797ca32bc07e8bc282df33346258595177e0a8c109830f04ed016e5f28caf08a606b402d802f006e00d40b7843b192d05be0d981b901960a8c8158ccc80b708a465781b30372016c07e80c518f6030c0b7828b05461cf435c8e3e82df105c5dc8bca80b732bc1148011009a05bc61a841700b63d245dc80fd179505be027804d002208a4145805b1eea078c642405b80b606dc0da86c50e82022c0788175193a16941eb84b11e7205bc60281771811016e0dc81b500c2017c02d8ced2372308a61ac1b3019106b60d68d0c985f105c21b843b1a223eac6844c1b845232bc14582a303c633125e1c1b303722f0a0d6c061195e06cc0dc8bc3045232bc0d981b9035a031463d80c3082e10ec688828b054634247d58cc50e7a1ae635c81e2835b16940538229035a06cc028804f239634246628c1b01920a2c0f186f10df21cfc7bb83d70776103c299846321d9306e0288d090b4a08a465784371a22422c7ff445397ca32bc60d8d0d1a3a0184617802f08a530be68e8c7b2379114e2d280a7045232bc0d681b300a2013c6848cc50892344421b80c90516078c37886f90e7e3ddc2294c1b995e148428b850f0a3a03c407e8c1b185e30d46b88c7b00223ce2617c5a5045232bc0d98c2f17963f44064802f00a2013c1458ccd0af642ba617c5a500c2029c11481ad006e41243c987911e921cfc229c3d708a6113c8764c1b845232bc0d98d5f1aa210dc63d91fd019200bc0278d39051633448248f7b03c5305e1518e3e979710dc21d8d3c978700bc01b80351a12331421d82a301952ee62bc83ba8da3188c65745e99a2e100c6844431857e305a1aec4311ef108a6657823104520d7467b85e9177e3514040823104520d742f48bbf1a8a33dc03c86d104ae30bc6ac84550896361c3118d6a8da308a41ae8cf7046217a45df8d4500f2343460b84550896347433cc6231a2117a62f48d1704a233122f4c2570492335a1aec6d1176908a630f86d1176a08a41ae8d1d04a634c21aec6d104622ee45df8bb50452) (ReplayFast.packedGroup 6 0x207a531c085010e2a0240fca631502021c34dc0d708ce040a173cfd105021a6c1be809f06e235c41c4881f054e07f417391cb21ed35c634d8d71103f0dc440f4fd18d360b74577469b8d362db41c4837122f21c9c54d89ba8d371a6c04f83330d161a3472e895114e602147e88da9042a3ec418782071c16387e852817b1c3d455629291548d37027c5b6838922f21c9c77d86df06e247348f8869aa39b39548e5c951065a29ca8e0c2eb02160c628bcc39f06de26ea8adc3710d3944f6305908ca26714e4354513189fa05940d24f0b8cae04e418f4d59a2c619446ac4ced8caa081418f4b9f8c0e0aa25ced1b9179d2e6e101831e8a770dbc5e7409f866a027a235c53922650b9e1b882e514ae2a6c4c441bd80de01dc0d140ff9ec61f8a04fc09f226203fc04f82e708d614ec0de838906e2475c1cf41bd826206f40478203035645f43418278837b0dfc1c8909722de3c2c7ea81bc8a770e241b88a57073e1c943938ef71df633b429d446b81fe027c173846b216a0dc456a8a4905c60e7c5cbc7250ecb3bdc7e5446b82620dfc1c8909722de3c2c64b91970a0e3bfc0ee80cf1fee053c0d584e5172e2e6c5ce8b9f08d6103c1e88764a26f0e1c7e542e796da027c173913185c62ada857c4cd2003142428c844485cf0e241734f398dbe0b8c58bc727073d18ee0f8912e813f03fc04f82e5162e04c4140837d14e607f478f917d054e0c6405d85910bfe07c41a9889f0c75361e1be839122de3c2c05a80bb0a0e14343b991e100592c5e140837d06e229cc0fe82a7103f17bc303869f0faa1b048e5409f81fe2db41c482b1013e0dc41c4839f0e4e3bec4dd81310e4a1f648f58b1722f20d4c1af81b306fa3c4c79482ed1b0e182c69e9171103d361e1be9117229244c258bc1b306fa0e448b78f0b191e02d405d8507113e47847948d8696173ccc6624a9b9df61b7c662869f014e17bc86149a38a0e456a04fc371013e0e7a3dfc37d0412195418d40ff81fe42cc8568371073e1c9c36f8b1715361efc8c18b0b212e268a58bd0ad01fe42cc1b8839f0e4e3bec58b8ced200242b48598371073e1c9477b8b6d23e633dc4fb4ced86fe425c8b78f0b0a0e1a743208ced22fa0d4c8f14f378c1618ca58bc0ff215a42cc173c371239a0e7a07fd0ad01fe42bc58b8a070a7a0b9c29e81311e720dc43748ef71df61c9434d8fdf073d0b9e856837113463cdc04f81d3073e1ba47ef86df05ce045478850af81fe42b485780d3144942be16e876b0e4a3bdc5b691f3144941960b190649e6f42b41b889a3013e0e7c7ef80ed03fa0b9c89e85e1198a09e4372819d0fae44dc34840ffa15e3cdc577916f017602d4053813106e20b743b587270e563bec365869d01fe19040418ced034207c41758163113e00b279bd0ad06e23cdc4d1809f073e3f7c0fe913d0bc209e41738115033a3c4434886e50fae44da173c1fd06fa1a6c18c87d518121b0430391c0813f0df4145872705ce1b7c77d8cc5179e41ac34f809f0afa09fa8f8c1151e2226ea79bc2dd0ed61cac36587271df61b7c1b891cb0c0e3cda8f6c06f01291a6e1be81fd0d35445e0609116a39b1c9c36f91cca3d7082432a831ea39b473455b514f82be453a8f4c46707a2115a34dc319063e302432085ef0d3544f62f081fd0f4e44f411747a78bc207f413845e789f611dc7f6427f8bce09fc3d385fa9e6f2d644dd846720d63c440818641022a022479b8a7285cf1c9c39281af186a0b9c38e51e59df61a7a8f1ceff009e3f528f0c1b705d63c4a8eec37b23b23c428a3c0dd228d476e7cf87238e463df28c5c13b23153d3e069838b1e9d4766799906aa3af1c9477b853aa39b460c4dd51cb93762f3c5b051c193462f3c58551bf840e3f4a8dec6350d6d46ee77f80a11ff508ae03e822aa17304a409d802c8a77289429d8a252172074a8dccf23073d3be677c839ea36732342554fd986fe3f628cacef903a53df62fc8f7ca2f30dc489b8ced137545b63b5872522cb3bdc836516186b60d341b08288a2a70d6c1a6831aa28f036c0165145824a00b28a0c2ed0c7d1ade35b8ca0a27f0c6c18e886180a6083a42ec85d10c215c289bc6410d3944c6140837d1e6a0b3c86182a703da028403c91fb03fa081c8118f130ace44be175802ca2431f4c3a78f76a22f14a40e551158e4e1b7c8c150ed8442037416650e3825200b252bc2e505c6295a86cc2cb21520b3a86ac13106410a26794828906cd42e606a8a24a16b0e1c51250b385ba0b8c54d50af81ae2bba856c38515dd42a603c9022a0df07241d0804d1fa9417e791833aa0a30b8c3df4fa79f4e378c72d80ef1bf1407e07c8de2a0070bb41b34d659aca0c82142c3671e520a142b84fbd86fa3ef2800c0d701aa281a7fdc1dd1dfe01dc0714fdf85ca0b745314fd19b52391c03982269f97035429d81d29f7b0a9c183c30706cd3eae09f81ca9f470b743b54c6f8a4e31ba7bec0b11eef118c8b2429d8bf20a727b8c2850bd93d8e397839c9e9f14dc0e94f41870203041554f3981aa074a3dfc3711f3e1efc3eb83410e5e0e7a64bc37f192d3cde1be81fd18120c82784c13909553c1610282789b0f1dcc0164d7185ca0b741718a8f162e2b540fe82811de535ae196833a9acb0d6c1564d5f8c8640926acccd706a6308a14ec0b1053935562af86689aa3)) (q (ReplayFast.packedGroup 6 0xc3c0d44d6586fa014402a8d6495273ab4549527ba4f6379407b8db0a4f703ec07e8d98a4f30d6c1a68320a03f396c80f8da8a4ef08d471c527585ae2be2528d26b14a144be794912f06cd47663a885469bab03c407a8dd4952727bc16b89fe94a32a4c16d82d714a12a4e54982e114b53af615e82b91d793b3e15f8ece93c30dc48ec915a93b7278416e82e513b527864ff82db13c13ab617182dd13d537ce6f982971d5949ce29883870a8e1b9c0e95271847e32aa4f2c46d13c949be1c591b6a4db45cc4f74aff88de11b457f51878a620e1c8c3526b85c60b741728a4aa4d313d4043846f0815423e00d908ea4cf0074008814a8ca7193c329524986f61b7c77d8cc50d3e029c9244cfd8a4e33f2114c03704511bce04586f31f5d475e2ca82129e9b475c5394ced866633b20ffc1ff1e99499605d812f0385498e6f18da901d637e2908c013242149860ca81dca4a314e406b9250a4bf07d453c52598a5204bc92c525d82ce01bc0d451178702445a916c5ef2459312e29383810176312a8b5c53f200944a6894916b1fd2321489388baa4b7014c1524303822a07cc1815259817a07123d5c5eb0f55495e1b8869ea4ab199433391628c7b170c31e52538c0e3d02928c61708b14886194905f19cd0386012801f01c1177e9108f108bb3177c2ec524f866e49362f08276a497008c00e80e2a49317bc154463f822a0c0a07fc38901fd1206240863ea48f19d433f863e973b1f8c35543058d260bbc1b3415d8c960474182415986de2e72003c15d000e0562918cf1120d604549185245a3ee3ccc8ae47e386f61f8a921c3291b9a339a920c1ff247f023c13c523d8f2a17ea91dcf33240d1f8e3ee87e31ec748947b1523983d607b41384459881e118c22c523783fe02fc154523587122db2919c5b90ae148c63208efca44b0dec91242f188f611e4178522f871e3f2a916c2811e4e48ae1539229809e489e2c78210a44b1b7c77d8f1105fe41aa911c5bb21514886180906aa3ef0dcc08f8f10a1570dec36f8efb198a3cc434f471780ae42aa370c6e10e2e0c0a8f9c06f01c5475e5908327169d472e00a801d0121194e3298570a197013c8655115804a005c0624f5387660eb42524df58a263bfa531c0f31b51207e7038df501d637523bacfa521651476167851d0595031e00d8011018d14f629e838f03a11c8e1c791f285cf0f0c0a08f52813f207c8eb911506fe027c3ba833316fa0b9c3918a631b512df61c891f691771494222851909591dd68eb881f05ce027c8e58ab7222a1dd406e85e124411dd61bf881f23ae0e440da91db11760b8c6478f29113e1dd45b048bb917622dc3ba8b7ca4430dfc1c88eff03b2141c29f83a10cf204a413b822102e144561738ab716da0de45a782e3241e44544dd51cb813e0b9c39191caa3ef47dc90fc0dd00e207628ebc2e7156e2db45a7837907120b8c8eb920ea39739548e58b4ea34314440f04a57850e02dc816472394ae2b041708a788d432df439186a081ff03fc355517183de07b41654ad586fe35c409f8ad4a26b45c41c7853d2269038607091a0a1670c64859820ea43b088c166521b88be18ca90cc22d00fa0b2290bc5251df9400e3499002a42b0134027831e845b0b3c11682c89eff14947bf52118022038a531ca6312a1027e04f8b4ea31714a41bf918aa1c711fc2914eef9dde234e1b6839e8eeb325c1bf81b30a52425c3ba8d0d21c6354240fcb6d15de33dc40f48cf919e234c01651058cae149c90a4ad5a166441418c481f95de0b9c56a838d0536207c56050b38632166418e4afb8b4e173240fc81f0ed50a6e859921115f509ee18d836703e609ec14d5215827e3bf2909c31b0b2a44fa908c2dd05ae2b025cdc1351735483e1c4839ea41b09f414c4efd89f23bf28eccf0f073d453620c8caea1ef1b043f04f23a3b2460a75bc24f1d6d3abe28d850d094d3a8e87b8dab1c9209147364dcd9e460e726decdbd1d5e45346e64dbd9b7a09141288ea28f2b1e843ca50f986de046c7884fdf80de01cc1644dc59fbe29e416d8afa9b7b36f411c8dc4879b0f3487c80510549482e1be82071e993c4e1be82071e25482628980b50149481e1bd8bce85cf0b9c5a7514188fa19943289140a40b440485481d8a40713f426f4a9b86f62a6a02dc05b054948060ee80771dfd47f61be813b0176070a8fbc09123d6011c0e151f18a2207728f5c0450121478e8e68bc504aa2f528e6cbc11a0e096468c45d98bb215c28bccd0719ca09045e05149808a024a6d2cda5049a090471b4da59b4e08d46d250f7a1ee090c1208db4a1ef394412c8da6a0b30c241b34fd180e205c2789c0450549387e03990229ab337cc6e580eb1c0908be13c827100e608ba6a2c047063d1a6e1c88f128c0b18146a242e78d360a0417381b306fa387c0fe82a70c0a17fc19987a703da088c44f8d589c3f387c7d5c2e514e5387e04f91cb013e1a6c1b8828106fa0cec3938efb12a229cc0428e551b523eac187868d040e382c70f8e5c9f5745241534f4d81760a9278cc4e91e311a6e34d81fd05ce0df404f83330bc21e9c13c8073012602ec0238f1f06b60c626b8c5271f55207e39287d908d51cae82c8f4d044e01f426f469ba15a3f7c1b8809f23960e6439586cb12a2207c5ac8aef010a1a6a40fd0ad1fbe472c1cc872b0d96) (ReplayFast.packedGroup 6 0x85e1358cac840b09ac10282b7042e356a15bc20504d608c497a80e704ba33e468c873f00da32ac7e4900905622d6c258856b1b11085e135825d040a346411892f501ce33e410b8c77056e36242d684d78576086215bc3e30a99085e34a806921a240242cf82171f163622102d2f501ce08c464782050c6e32442d38ff51816406410c8c710576444c63e4205846209742a587931e920adc2cf85a7040a4baa15bd2f5191e1a4c15b863716b61f7c2e184d70cd11f7e39f823101ce402410d82b10d261f7c33485bd19691f7e34a84b107ae1f7a5adc23125ea039c80e8cbe8c6f0974645420584ba0ebc02486950d26143428d81eb25e215c46758599040a34046508c450cf2063c08584d1210d0ade15b83e30c6d1f7e9798d608c6f097431b42b784ba0adc31bcc9f00da322a2abccf300da354a2a6c267219e0ebc13586950d2607ac2df91690ae10ade1ac825d25ea323c073869506c60adc1648ae70a9a324415d845d186d153634a8c15057a117467f42b784ba08c497a80e7056e086464542b784ba323c34a82b1056e340c15d8d9508bb16fc30e42b784ba322c118826b04ce4bd464782b3056e0aec86780cf079e152c3c9879f0f72444c5ad8bab0d221904892853908d612c43ee87df0cc63bec35f85570a9a18dc22e8347081e0de42fd86989fb7063c7ed52f584d608c43c8854b19594bce2de861ca5e31a5434981eb075a166c2b852ef8afa121c20c83b89f170ac430e41ad9f1633a40d68d229f170ebc34a869303d63e2c2b8859f0b7e3ffc7c38d4aa5db363c8248d489f1716542cc92ed0b4e3e2c68052ed8f9241c46c852eb8b4a169c67752e99aba470c6a952e79afa470c6b452e59916323c6488c0e985b33d468a8c9118594b8e6ad8d4707d62f52970c5790aee353296fc07304c2025296ec23f00da17a296dc5750f354b661498faea5af1e6c64852d580ca08fc15c85e89bdb0a4c6f652d380e6012412e8094a5a3403c82752cf8b6a170413952cd896616bc33145e98b4e17a2965c3870a623e6a964c0d508d249ca963c7270e5a1b7c77d8751029b053483552c5823630ac7a292b6a58700dc2bf83bc8de70a4c12486f2a1970c448654ffd806e09642d28ffd1ffd1da685384b50aa613dc32687af0ed112be0388047095d4b062a9864c8dfb1bf480c52bf80f243a295ec17f096a13da7e4c5b31f911e9620f803d0f4a40fa95dc29303ed08de71d8e49046e36aa95ccc2b137d46e68dc8eeaa56f139c5fb5177871214d48bb920ea3b347648af52b5822a12aa959c5190a161292958c525094945fe04389088eb714ac8bf875b0a854abe29783710712151c3bb87790f061f6477d872f22be1a741ce865d0c820c94348475da2ba192c3ae514f86e63c42848c38d182d34963dd86628f4f0ccc3d34bc384a22f0a686c0351a492e6e0d98d0c86630cc45cd4481824e453a235c38d08d50d861778480869f0d8401785ef069e0aaa03bc077212143c602190f0980b45c4602415b80da056a8d3c08f234d0c861bf90b90c760c824acc95916e213cc4aa495989ea13c44ac4dcd86de3732182c1b706093e462978f910a894ab61c4838515e13b4e76984f509e629f2769c91309e2243a767c3af03da3b4a75ed06706313ad675e8ecf1d694a1e1bc869ca4c70ddc0df5247a1ee3baa8f2c37123c9430627e8f509e170cd47854dcd9b9a06fa77ac12521813b2e29785310a56291a60fc387183d381e36f8cc5014e0df4155835b1869377661a8cc506b63bd26edc5c70ae1367629886dd0dbe3bdc3bc81d301ea151a6ccd2631b32367407b8dda9b3f249c27a8ac89b37381c7654d599ab2366c6cf80f71bb937f683484d894c7298c9438d9d01fa37f26eacdd51c0e03f46cf4ed786e23e6a766c2ed248d373e6e78ecd1b9609647604a8b950613c45454d659aca0f1a703cdd51c0d374e76b8dd2a55714bc7cd52a986de3e6a6e9cdd11ba6375a6cdc0ed01e2366a8ecd1d90fc14a9e16b8ac2a54b0b741718a9ca5472ddc2788b84a543077c19d529983d64a628dfc37d054e46fc1554dbd9b7a0c1c68c8bc1253f091467251e387121d8a8e6d1e32399485690a8fd2a53b0d6c86c4d7186fe35c272fc40719a136a66d48e5f04a238e2175c47b05d54a6e6d48e5f048a391a8f1d1e304a6095c6964ee1a1720e82361c6c30e453b7e1b781be9daf3b5c76f83eb1dc14a660f782a69ba70fa46e94ed787ee100c76b520f86e2483a94bc4cd08814a5690a8fd4a18311fc860498ba52a263c16e898aa52b0b8c16b899a9da7171c8d24dcf9b9e094c12a8dd69b9f373c12b8ed28b17162c2c7831a827704ec1e352938b1a0f2a948c9c9015e2dfa947d28f12b213b45c0528f89e6139c4ad528d871227826b2c0571ac9208e41182e3105d305e2978c1682770dfc09d80510385407e93d901ea5171a04190507386fe18ec18e831b03d642e2137c1eb04dd073e29886c3039d0bae1759072a1830bac8605289991a12b2943ca6301e203d46d8528588da2dba142c37d05094a0e41282d510454516026914484df07b413740cb802e032a6fcc5930789366607880ed1b3103ae6fc92831bca03ac6d8528381de03cc6cc528180ea49fe02480949bf337f46ed80f91b39298e6fc8a631cb54616298918503a10c3602491ec860f0c34183527d8346)))) (q (q (q (ReplayFast.packedGroup 6 0x2f02151c49d080607ac151815b0a961a4c34a83af0ae216fc018831797b22ef41b1835905962f0411f83168a9700c494042a3893a0ffc201821f8b3216542af8579074a3fc48638059010201d45de8bd317ae2f6c5d885a725b62f642f182bf043e0a8c5ee421f83ca18d42ae8705043d127665683e383d6163c919431785762962151c6930b860f8a10ec05d02fa133a018c21d1eb200c464f4225806e42120adc6950d260ebc6ed403182b600c45db40038be2000c812421788922f642e08695089618741638bb0806300c410e825f195900c611883f70a960a8c10e821725e2171411282230d2a1a4c2cd83ad1f8a08c464783f70b4a1e4439f91d109621e643638317006240a465f4317889232d2018c061062e00c4019866f01e212745f38ca9221e064c628466f8cde300c3c48be28cdf19bc3c4910f1aed0c5e0458175030605f407b80f1062e1274337d10f18e51276847817101c6042c603431797c23e0c5f142a3843a085c34a86930b360eb47e2825b1a0e34cc2248d29221e03dc5f7421787ee087412d82310e96085c6838d231a6a127410181fd1e5600dc3c98f491772105c07b80f117de3f5460e42178e960fdc2d28231054600dc5e38317175a085c0c1866e862f15e401b8231093a0c5c3ed8bc7006e0fdc2d28183174619be79587930f223d2439f92ff1772474423a8491081e14cc866449d8b321a4c32d84831e563cec97f42a38e96353415181750312060c0be8d43189a31b424e8f6e85471d2c6a68d0b07ee16940308231054619bc8e842a38e8e1d1436487990116338c3e4803317e235246268317054519be258874b1a9a08741fb8061046219bc63687571a9e40a46a187c517e2152c3cc86c7011600cc626831721311f161fb907719c51d5e34985c50cd119be25a87891a8619bc6a7474b993208c410e825b0f8a0fdc2d28061074e00dc5e392ff1772121482287910f321cfc36391d1099e422c6498c8f084b05f407b80f1174a103c29985770a0a1c4438386bd0e961ddc3ab8f19084a150c22c86350bc61abc04f864b10fd1f162bb83f720851c0602990f2843b322c0ad821d176d111e1f48ca084d32f442028bd2843b09a410e80e70f22111c1fb92f2888f087407387910e061b1c37f8f4904d2169c87a823122324bec57d83b52206111c3e28d690e02101c7c351038b9a440c97b52fba5f62bee97e92e115f54bf634983110b32196c24192ff25fa342a97fc5790806408297ecd430f8b10243e252fb95f615d42a5840906ba35f288cc21d01ce1e4413485a721ea08c434391190b9a15d42bb8d211b2203dc8158c00a23343d4343821d01ce1e4413485a725c2446297ccd13192240246b98d53222630a28e2c05706c60d448e252f78aea15dc6c8835d1ae9117634a845c894715e434983110b32196c24183bd1e76442a223c59b0d260c4432d84a30932311c2238d14843b09a411885a700be0872979c2310a9609a2972c5bf1ab54b6e34a836306b216fc88982c90c39471688791c5055509a687a8269195949362cd8d19249a2fec3d480fd1ad9493607b8d189f833f047e452338d2a1a4c1d79232a23308c42e651118216064c0b845b18f3616c287ac15b2499421e88c87909b2f107c1dd47b799e633ac1ae8cfa8e03355c6a18d7f0b7e4bc2267c40321e90f8e267866884330fdc2018d3a842f15e488842059af60fdc5e9415b8462097410282170432056c89583e28c6f4b946a183fb1ad10f8e33a835906c61a4c28a851b25d6136c5d586690b7a0b2c1f18d0f19de35846ab82bb15da13ac57743e387e60fbc67a92e725b64062109cd2b07e6349a0adc219042e0814133825d04d608c431b92eb210e056c1098d2719de31c469d83e3204d084e1f48c9882b7145428d84e300920d441af859b099a0f247da848309360c74109911702b634dc6818c8118ba1b646cb415b86a20d7c18e92eb0e0233a46358d27189234d4261810702b62c7c08c89b88e034bac3808c6719de311468084c305fe2c7a380c70118fe30ec638857705fe18d43db90188e03409c380877125e6130c6b186d9189d4bce36a8b1f0cc6191462d5087a5d62eac8438d57099a349c6778c711ace12dc36a8c4f09461a4231bc2190a2a146c31b84dd20a94b961ff84051a7d3f8e6548405194518de10c8217040a099c12e82310c6e328c6498cbf18c2322c1fd85a3204e32640738fb50f2232e45adc5770b9918de03a83af0432085c12e804904620d8c28f851506b20d7c28d81eb20c20b2c81b811303ba00b407280a5221e32fc9728c990b460f8e07385791fc5086631b83dd16b6081431b83e3075e085c133825d04d61a5434981eb0d2216642b8859f0b7e08c410c83ff1931086667a8d151afe350c15d85790f3608625adc3630c6e4bc42df80490b360f24270826707c609ac1a892f323861ea41558b5aa5e742345adcf85042518de102821716b64bcc97885150a3618dc97ac66709b11f7e3ef8c9ea5e732641f48c9ea2d345a41f783fb1a7545a66a983e91a7d421e1f983ef19ea360c973806d25b640725adc63717562d6c9784bab97560fa41f98d429757355c1ff8d3a96b701241b183510a1a146c2af87df1aae0ffc2028d3b1aa619e426691c30f5212a4155865704251f7e1f98ca88c6f01247d6454d8f520aaa15bd1c31b21) (ReplayFast.packedGroup 6 0x1f26024803121491d0e675823f1a150a8e0a492e10b4a139428d850d094a04843e482a3209e1d0c3b887db090e353c31a92cc8fb712d428a83cf09ca146c26c812117210a8e28a83cf0292139428d850d094a4b843e484d90092048401887db214a32041518c6c8fb7052427292e10f9218c434847c98b4a0524090803120ba41a43e4904f18d6095463447c98b4a048480747c58f8a348a3dbc181214d05260a48ca8899312c433c43b98f261e443cc8f490e7e1b1c2644149897e05241dc845f024200c43db86750e0234da3dbca83150214bc2a087770fb2457c53a44c98b4a00dc810821d23a20eec23a8533081e1322019c0610066060c04547af81ce1a543498831150615c42e285bd19d6352c30b8caa8e03095464746a384aa34820a4c3b9197e19ec1dc86311af6360c2d286711b02350c6bd81210e0205246298bd3024200c4286851b21fe0c3c2528d810d461d6e53e864b14d105266a181210062143428d8049013612946c087010292314a380c5790f911a1e0248149861e066c8e58148888f00540088170884b095c68543b9884a111c64c86870c621d6c0cc83b909061c0465c848d18810ee63db85790c621d6c0cc80310f5e1a1c2d783a70242143428d83b90e9612b43ed883797b62ecc3e4c73b19410ee62bc81210062157c2ca910100062f6c6c88d0120423cec69c40038af218d42e587931e924bfc1de83b900062f5a3dbc6310eb6066401887af0d0e16bc1d381210a1a146c6c58bd50b0618d43db87330f921f6c256874b0abe16548808d8519f2079435785e30c5236223edca7d010a258a3e4c483091a1c0462a47b78b060484650902118aa120c380475b995a04842d785790b961e4439f878918c11a968078788888f18c46bd8425088e2f4c090803114da1a8e12b8d14884b109465446978f4a2fea212c425097d113e2278710897f18c465644258f6e15e421285af0c6204842e587910e7e1e2435291cc884b15e42d7845f074e04840188fff0f261e447a4873f0f1210945d38c6b0f5e2f1401b91d1177212fc25c840f0e221ddc2a18a830cbe18bc3148d2f1a6620dc2f19024884b04840188a830b5e04847ff87910e7e1e243e486a30d4a117c1d380310c5e109434b46a580621ebc630469782423ffc3c9857900622e845eb86970cfe2f6a212c6a50b5e3ffc3c8873f0f263d242bc83a700c200dc7fe91d125fe2ee40c184b90cbe18348128837105a1d6c2128f9c8f9318a465a47b78f6e348a3e2c2551a151ede3188d471a862ea42d7845f074e0484018862f0c5235246858d4b0aea1f2412a87930f221cfc3c48c6d0f5e2f248e884bf0d2e19fc6a646978bc618d481281e703d220ec41b86a50d2d111e0248d430af216bc090850d0a36026c2528d810b961e4c3c88f490e7e111c3c48c5318ea0c3c7ed47af80923fe23a5c05321c91a5e34b8c0d0a811d1e6c990ff18b11c1641886c8893b32d422a8c0e8547121c2598b908243127438280310e2e133409082a30dfa3f0c64f8bb707ea32a2382c1210546327c5db83eb193110fe018851f0a1a10fc5df843c8dfb0d44286835f0a36195c8ff84a8893b1274656421984322f341f48bc8893b0a8c09082bd993e0fdc5db42099f762f441fb8d5282430a8c0188049093a082491387170242356c5d5809900e601c4677806f184a14541ac819f057a349a090c03104121c5c0249227093a01bc039809919320d641b182c907d20f9c68c8c3119f235ec15c819f02411b262eb85708b87112461b42098062082404c44e380624714646420986b21274037851500e2078403982a306c608246128cef0592343c15c80d513f90af60f0824301aa277a104c49d02ea0bcc039820907e60fa415e83250b860d441af8cf519d6067427145c384861bf215ec35106be0af40cf819d1a46138e7da831c857b0a8c286851b1756084c266809b23e9082624e835900de14540388073054600c41b1851b0592082465685b70b6a138c19a82bd1a3e115460c42bd857a31f422a8c0a857b0af460a8c1d0b8630e215ec6c91a0633fc26182bd15d91b2622a8d331b2a170e11d84c314e1048667c81211a5908261ac8363093a01bc03982c9004200c434a869303d615c42c7820914a234622a6cd5b1a8e0f946b6449d806249fa1aec35d093a355c1f28d68893b0fe41f38d5286bb34ec69f83ed1a85082e018836306a2082c108859505550a8e151854b09390a8e15183e306ba351c1f1924c86bb0a8c20384090a9a0d7412b82450b863d6467545c383d6166c0ad8ce489331e8c31a8c5e86bb0ebc01886950a3e0d9428a850d03d6170c646859b0e2e4bc47bc84cd0516056c31e82f30b3e16fc20b84830d920d746bf8d950932364c31a864d0f5a039c7fa83dd18f90d76978859f0b9a017c7bc84170062323414587930f221e7c0739033079e4be41ae8d7d1fea0f7463c46c98f6e33fc2f1923d1e35170e01885c30cdf3d1c67545c38b4e017c2e6855da2121e422a6c2a30a9a350c33f92e08a9b00c438b84cd0cae4bda24ec2a307c600c45ea8bc90e2e133424e85770cae2f6a24ec1eb05462f242cd815b177a14541d7850d0d2a147c1b2863d17ba00c464683e317aa0d8c1a8849d17a20d742a6449d899a120c978859f00621c5c179840517a612645ed86350c9a1ebc3c985cd047e)) (q (ReplayFast.packedGroup 6 0x17c2f4420d841a323a15fc0490c16048401883630a2a0d6496991ed012a33bc61282d300e20afc0f080d51401083601884252502328c21285a1035a15d40908031041a2f2412b85cf0f22039c337821f85762ed2106cca3084a16840d68575024200c43d284a3041a2ebc8658bdb0e7604840188ca117661d2c10f87cd00021f3c7a38bbc841b04842ba87a50bde00c412b90490f263d249618483041a432c65c8121194231040908031061e1d6a106c12100620d8c1a882ab041a30046508be1061e449a251c5c9239a128a25fc2b1057643745de44a3824200c45418031024210941b183590c16185c7ac82cb14b910960018c9e835b000c0d68d5d00622efc5f98d0f084a2f34076830d184910960188bbf17e603dc68741ad80620f8c0d68d85177e2fec68c80f725022f520d6c1ad07bb3d6496d4311a0ea1f320d6c1ad1eb2323c105c23f191506b60d6812100620d8c1ac81eb1a92352c685859502b633ac0a4c2cb029106b61d7812100621a5428f83650a2a14340f5820b06224bb48248bbf0b2a2ffc0ad863d007a33fc0d68d95094634146c943118af204848238d1e8417082c3178d1a84171e4407387931e92048401881eb0416363c5df859517fe056c01e8cff1fea31f41ee8d7f0e621f343a3420b84160a8e0188f4684170d8c1ac82cb024200c4645814985762972027c57919421adc7a4855320f5000e00182a3084a013c0a48d6d062235d42ab812100622efc2ca8d1304ae095411f8bd11a5233cc024905d0e96082c6bb84bf18a1155e00181490c66013c00182a3084a05246b685790b4a04840188d1304ae095411f8bd11a5233cc82e85c11aee44043528c728623344c12b825517a2026c6944149809e109400181210062163c0a490ff18a20c443418eae8293000c02781490c3e35cc01884551852488c02780031aea052430f8d731a261094151812106c60d64286851b19e60b2c15d823b1a52439c62884ad091a2c020a4c58f009e10941518003087e0f3c09080310d2a1a4c0f58d6f0c4a35cc2d585e3029215c42db85bb1aee33cc2ab866d17ea48a4689823d17a215ac22a8c288cdb07942bf83a702de1ccc39f86af202e18d46b486831ae9052601880192176013c0018625054610fc1b18351055605243458d288293344c018858f00320844010836306b2094c11d8bd119e615ac16791b4809f10941518003087e048401886950d2607ac336804f0b1e16d42188571003242ec108861f06c60d441558149083223120a4c0190a1a346c0a48f2f19f608f45eb91eb1e1a3f4a027c66d00621a8c3598bbf17f6112c0278bde8d6719b415180310d6634642258c311e5e33e411e830d17a91ace33686a30546013c22585a5024200c461986871832170412b82551762307482e91011872302c8418788809f0a8c0188f2f0d66013c3678ce504ae47b45de46cf809e0a8c0188245047e47b45e046b397da08fc5f546a3884a048435180fb1a311a1e6188c19047e3052336c425000610fc09080310d2a07ac224866d1b1e2efc2ca860917fe106c3438d890d47169483e46878d2623142eb91628cdb11243368bd901fa347a336c5ef0892000c21f8633009200c41b183511912489c2258c37055615ae0378049006214347e98f0d225912fe17991bc884b000c69f856b1a8e12fc6a4861f084912fe0018d3f084a12fc2f780310ad6351c2c781eb0d261a542da8571003208441078f2f19d610c41518003087e0d8c2868d0b047a2f248968f0d237d12fe00184bf1a7d15ae0018d3f054600c4224844b1a9630847978742897f112c61044258892352a188c6930cb61a0c336868505e635a46bb8d2909121a8a157c6950d261c12151c121006229b20b7c03d1b2d05262258c32800704840188149000612fc2d2816f21fe326438c8f930f22039c39f904f18760a8c62e9069188a01b410d8fc9056212c42b58c590c2e2a0a151c4e5079e145428d865d0966136453f416f897e16940018149024200c434981eb25c20a8c6a685d10f221cfc8278c6d02de122c6268687179240a48e88d4f096235543d7416f89ca146c28684a502dd0a8e25f800302922f1c2d281210546121c2448bdb18b61a1c38c8c7f0f221cfc82742a38292139428d850d094a000c0b7c121006229f2001c14909ca18c409080310d260a8c0018d4717aa0184157859921fe3abc62a865b02de06142448311034e1acc6968d8d048241a467c42af8c62000c6a382a317aa052409080311b16121c65387330e721cfc7b59029257a363463b906919f208f468c40038546000c2128bc8800718c40a484e5054600c434991cd0006166487f83111d5e196a001c63102920a8c2d291cd0af2048401880030b2a1d2c41b82570e7a3482001c1490c620a8c2d291cd074e04840018bdb04ae3482001c4870e7a19dc0018bdc854718c401882a321fe026c65686cf055e312412a8c468d9f18c4151809b0f8a32b2157c1210c62052465685a5055d1a8e0c384b30d9e1aca151c631054632b2343c0710062063c89642a38292139428d850d094a012409080310b4a4b841518d4d0d0e413c63f90a505461a8a343c1210e823d246668c5b0d0e1a8e3518d348d0f00c434342a3a5c216940a4812125a20a8c3e487db8fb633a412a8ce48fb7090c11f8d068f931f24633823f18d1) (ReplayFast.packedGroup 6 0x399471086d91c96387c1d68027075e39c444885630ada39dc1f9802b0a921de436f8c2b07ee36b473a803d1df647bc8358641028a067c73281971c421b6472582ff022a097472b9249063e0a54422414580420064049402b8b86009c1d683af1ce222442b1856d1cee0fcc73a83f71b5a06ec179924511b600ac0a28e0e805700ac00c819d0285051608c84ff0ff900f601383ad075e39c444885630ada39dc1f98e7507ee36b40108019198a1b7c37287790fae40dc049854920d6383c0cf85c305fe3992013c8910ac615b4010814507d60f9c1f48e8f1b6a15bc7368027014e331481b86df0dca385c3bc87d70a9241ac17f85c2804f22440a283e90ac615b474483e71d1e0fac6da856f1cda00ac0108019004e379c01e841f206e3eb40498e171c5205d408383bf0ef215242e188cf248a0ec446d43bf8b6e48943de8efb0b6e41ac2c183be883f107c3178e968adf008400c848d833e024a0a2c891075e158c2b68e81080636bc1ff8e7f075e008400c86750d1a19fc7428e671d06051404b903b09fe384472c848d04aa20d20a2c6350af206ec1d78231028a38f412e8e4d075e008400c90371f5a384436c8e22828b0ebc015801900860bf486f86f70f66410432681451c2115b61d7856d0c6239f22b6c56d07ce1a243188e868adb0eb43188e728ac722441d783ad07661a242b18e7107da39d22b1c3f907ca39fa1d9c3af075a0ecc73883ef1ced0ece1f283fb1d010ec6292856d0ace158c1d8856f075a0ecc22286411e46181c42e43b387620eb41d98525095a111408a85ef0b7a30aa336c1e703d20d1a31ec52d0a8917561c4839c8b87027c44245bd9e6647ba2dbc6df1df630ac246906a8b6b190408a91dc8b332c2c8f743b9880615e41dc45958b021bca2b5ced1098638c22aecfbf07f61cea2abc0732071154e02e803502fa0934045454b84de20ba271c48d19420bfc3de44a3832a3f42244ce411cba09246d9445d9cba36cc0788dfe8837106c6bc416f8afe05ba151c2a31d1e3a1c1f78e7e887f10fc71184b71d0910fe25a84b31c550f8e1f18e0f090e386a1f1c48b091239e21dec44b1c050d967478e5d04aa39aa0a4c58102910a8e1518e8907e639f2151c40507da3a02112c0430779052614982471f5d04862e286908063413c6354003800600c4651400389c6000a040c37b1e4a47ba018c081000600c438b84cd0242052409c809882930d441af86570639048600184cd1ef20204018859b0a36026c3a587c3033e0262040c149010200c45eb8bc1177e03ec5d7408188be000c97885ef01020f8c1518225179a000c09092f101020f8c1518bd50aea2f042cf8365177a08fc84385ce86cb020415180030b360eb434a86931f8a0d92151c3e30062000c64685ef06c60d4415592f10242152c15185c1087e11746128d5b1a1e33bc2ba92d488bb0a8c0188003191a17bc1b18351055610fc97885bd0b820f8c2cf81210896305461c8c310d0e01b42ba85cf0f161e4460580e70e7e403480b8c2c854700c40018c8d0bde0d8c1a882ab0546117421fc03100061c5c02b83ad06be146c0f5843e8547152c151443f80de02847e780911f0241948a2811287c700c4001808125e21c5c1f185b5087e133404c81390df9117622585c2887f2f341b2c44917b102062f7800325e2175c0188003191a0d8c1a882ab014e117c9788717024218cc7bc85c10c363d040408365130e2974541837b037e43dc23544258e961f0a1b2c08306c60d941ac91cd04ae36f2169cd5b08923622112c5bf0c6506b62248d1e829303f46474003884a3d640d6842507c6000c0a48121010215d41128d0b19d6017c16987cf056211746a54225829206b40908003084a0f8c04082251e921e4c69c8c8a810303f468c40038292117c21f8003024200c41b1835103d602042c783e31a762f340248c89244e18ac6ae82ab0832154c6b0856b0945154e34a86930b6a23142b8408181021092251c44d18490c3e3468d56810302040d6c149006206b46a48bbf17e203ec68541ad8292117c21f8121035a106c5a941ad806232c45df8be6810302046568c9900623d1c0a484190aea01242f783af08be10fc09080310d2a1a4c286851b03d618cc2df85710b3206b46728d01061e33d425292ef090e083439b8a850aa21e842fd82df16f10c3e68080750a1a146c81d8c45095a17520d6c0750b4e06b411f82431a42341c1068d15057f067c04b420d841a4bba0d6c5a70b7e15d434a85cf0f263d2484280011f1617a2040c1ad029204840188bd517b22f242ba808120fe1e4c7a4908500023d1c5de8bc1047e17a4158845c81032f542d385a3177a2f740408f60841b3d2410642af8f2a40ca106c79320fd06b62f7860b2436052600181210062328c0d6820d02920abc6ad8d4717aa15fc6478cc10d2e128a157c3e3179a189c151c2bf1ac1052610680030292356c34580031a4e163c090803103d60abc00182531a1d0526106855307c634641878d89024200c41b183590546052467c455387c6346411e82a319f10c3e3148ca2841b08341878003193e128c1ee8bd88947418c65a430f841a328c18780030c523582187c20d194606b42ba812100620c3c7a38cff0b4e091402f855d1a710b4e12282d2861f1a542df861d05620a8c1878257253d0c3e0908c8b05a7))) (q (q (ReplayFast.packedGroup 6 0x38fc66c8bbb19a6101c12b8a530c6609cc225861d1821085e00184190412092c529827323a61e4c7ba81e3006a2f4410b8bcc8c13169484942d38c6e0c4434a859320561824310884f05a635b2427c01910ea000c34982090496213c5648a53234a09cc2cf822321262a543c986171eea43ec5ff48758006227a31bc00310ea40ac3108637113f38fc669844919b918de148863717e921d642280fd1145187634a85c1058e1872246c20d0d16123443a889f1147000c5dd829317ad227e345820d091a21d407e8845908a35ba43ac003083221d471f8bd1049615ec01a81e31eea1e4c2e685a3114521d62468875222618ca448cf5904e521d620c8003062203f45dd824b1eb22ec4001836306b209cc16491e717791f2600187c910ea336a3e4c29305222ff2246c31100061a543498593205618243108ecf04e610642468bd101ee2fd2246c36306b20b2c3e4823f09191f260018bbd198633fc72f8bea891b000c24687c9177603dc5f447c9852218de07e8bae891b294c525840705762f6220ccd6d01fa2f52188c00306c60d44152902b0f7908363458cad041a000c34a88911c7e34fc021824b0c4235cc2d0848d08321f2420b86090b2235d4188889e891b000c71f824b1a7e010c1b1835105160a940f18f750f2641248b4863708062f4402280750919228e33b8d76913f1a346b44891841a32643108cb51122225e0018c86912316841fd85790d2a092c3e49093082e1e4c7ba81b9051618242c88849197121fe346809c8aff1a345e940df8126498406f420d8d16000c106857f0d0216722bfcd47083200646a38003199e092c6a482930b0234fc286851f087a0d8c1a882a70d2a1a4c562884f14a610743198571259e2fc47e28ff719d64b5461044198d1a18da106c50d0a3e10f4345800310fe15fc340859d112210641068e3f108a010c8d5420d8832000c1fd888d19be0834429c68d19a9106600c800306c60d4415386950d2633646b6829308322b1442983e50c664b942b848918032143428f843d00060d8c1a882a70d2a1a4c2cf8571112233646b682930832214a448c1ed0b46169c4488cf30832230a448c3fb0c6e19ec6bb488d8afe010c14991ac90ff000c6b78cdb1b0a092c1fd86810032361400186950d2616746c8887f0b3e169c2b881ed19f521fe0018cdb00860c443468d7c90eb0a545f4486f94b2293c15d886e835b06b4689486f800633741498d8e9093010c7a48f75044a192c0fd480d8b2e056a405ca8314ba11444f147f380e21fbe0c780928fd711a41d146f3870e0dbc0df86df1b3a2c5a376c35b069a0c62337c66f0dda2a242768a868ddb13cc2748a8c8cdf244c48b84e7122916de9478b83170e13a44ae44c5959e13cc49344bda53612f46da823d1ca112f612b823f1b4d114623586ed20d9113e172833a87f312f42289088875b0b8c4694019875a1bcc00c43b388d23e6a174c2e90e390eb633783f909ca227c31e87791df6224434483ad076616dc44b43b38032425c23840278a6a11d42a087770fb21d8435486a7098a0d0c2274019913e009c3f584e5003220343f584e50fde0ecc3f987ea8fdf19043f7915b0faa1d4442e852f11451fbe3f584e5004e1fbc40584ed09e622d445788c1220a0ecc29788750c820dd443f869c8fd7223445187eb109220ae17183ae8fd70ebc1728c2710561fac3c1872f0ef23bec1c4837122b61a7c1ce86410bde0ca45f2886e875f0e2429783ae950b1ddc540c7d908d5077e61381df11912806840877891b70dac194839c919f185c7c848c986de1752114c24d04512316297856e8fe7139400c87f28ffb3a9c3fe8247049608cc75c47fd8ffa08d475b48858d761a7a43fc7d50ea2217623485468f4b15fc3d2449d893a327a422c0031c7e0a4c68947bd86c61ef241dc475023a1d7241bc2490466092c6e44835a09a3c62418c0030549201e7528eab047a36fa3feceb304723b0a3f9c8c909e61fca343c68719cd1f3610882a68f9315e4021824b1e791f161c2839e8f7b000c15347af84324b8a3c5c377052a06fa3afc00306c60d4415343b38a4e3d4a1d7c3711f310eb61d983af075a39cc73e83e91d111d1e1b792ca8e871d3c3be473789da1cdc60f473d83be0e7239dc50709591cde37385428e33195c27f8f088e0b07d416f8eaa892347dc3af84908dfb36bc6d683e91b691bce27f83f88d9f0fac6da46b386e23c82352cc0919ad1a8e296869788c245ea343cf450a91116622c8f3f0db908de6d282368cdf009c40345c38ef216f677d915c8b6f4574437456f88da151a2b6c52f22bd15ae7c785408ac709ac10843f980322242010c56b1d8d006600c856307da0fe42b7856d004115be00c856307e60fe41d686311ced159e19b80928ac70eb41fc83af1ce10fe600c83e707fe0fe41d7856d1d01107e2c092d880430ebc1d680211db2101476a402187e60fb476e40198032178401043f5852606e21dfc391232d0ec628383a0828b105c2384021875a39d401083e91d1d00861d78e7e803300640108095075a05141d883f507ce36b21d8c14507620ebc1d684011ce10ec61d78dae828b0ebc1d68e751cfe0fac6d9403d89fa3fba015c4491d3d009e4488567075e0eb42b1856d004e39c473b83f707e636b473a802b0a921de436f8efb185641ac0a2819f032e) (ReplayFast.packedGroup 6 0xab404e85d985f60a5c52641e59a5610245e240e980060d7c1a886410636172413a80e917760bf40f240e980060d7c1a886410636102466a84bf01d1174e03b80cb0fb61724001857f04ea29b22bfc0cb00ee15fc2a645898632321c6498c4105f6299a2bfc0030b9209c43ed836306a21f7c7f18c8f198218bc15287c9149d153603b80030196172413887db14d9135e25f83f306b912fe69582fd1b0110c664982fd19710d766b182fd1a4d03a669580e919e907960018bbb178a2ef4074c23514cd032e65680cb0d121a4c03b80e90cfa000c34a836306a2143428d843103ca16342c484a5054e0d7468a8d21035a2f04685848708022cca1aec51b0a1a129400184bf09ae0d742a68cd519be333c200875a86bb146c28684a51a6a0d743ad454d8a9a0a4c6be8d491b221004891454d94a6293417e8d4d0802360226bc4bf00062f145dd88a323be2f6a25fc003097e2f141238bba83cb1a4c34a843100060d8c1a883590c4a135c0f691710c560a9c2a6857f03ca12fc5dd457fa506152a2a6c1ed22f220a226bc0190d261a5436444bf800609241298cca8863006413785d886bb34ac6918401178903a6001835106be03a2065ccad00ee000c1a8835f019603a633e831a819701dc65680e90d1201c433e850d0a36032c2c6804b07961fbc25440cb80320d44349843100061a541b1851f0a1a18ac31885dd0bc2175c153843d06ba12bc2b884430742009406540e980ee1a2433980e888631a2433e848d008e19cc3f980e8835b000c6838cc705fa3482074c0190a36145426e8ee506b20774001869506c61a4c31286310bba17842eb90d91c3e15c4218802501d2174c25f81ad1a1d12fe0f28828891b000c2468ccb19be0bfc621435d95462104919835c891b3ee417e83011891110e00187c9198e2fb414b8d1a861f274459c92451725083603982652075082e2dd82651c3d0796123823319d1037e0018ce105f6317203bc0770d1632b203bc48d191e01dc10586810cee1a3420e80df08120c3c6c18cf507ba168c6bf879b043d037e2468c8f00061a2c03b808304e6082c106862906c60d641658a5d14ea0d4416a8a530c5e1ef203bc48d191e0834345807707ba082c00186810cee107406f84d703ca300c681844319c107961ee841d06c60d64165820b0006168c2e6879303ca3dd42f48cc283cb168c1b1835100060a9403a841d07ba1e4c3c88f7501ce3fd431787c9097e079487d8faf17fe000480441e583ca000c66e8cdf0576178c31a883f2049135e03a8cc1066e452225fc00318f2336c0ca90fb22922ff206fc41d06c60d64165820b00062ef41398bdd17b22f6c0f285a7097e18d42e688270f26409431785e317ad01de647848d041a01dc26b86810d1a10742bf8bab25d6082c001804b01be334c67785cd0f261e447ba80e721f632445f98c2508663f5206fcbab00964bac10580030a3e1454286851b07e6335467a85cd0f261e447ba80e721f649c4616809d056201bc06f42d38006335414982d289af0c4426b42d3a5ce2eaa03bcc8f091a1a2c975820b000614541ac851b0d0219dc346841d09b20b4c3c987911eea039c39f80771a0633846c18d67192249c487d904f18720ac46018c81237640f203bc51b0a2a1364105854d0a36145426c800305a61e4c3c88f7501ce01dc6698cef21f632447fa8bf3184a31c4022806f032a024a03bc73f01ce1e2430e8cf5185a31d40ca80768c3b000c259901714fe3f2402c8337198645242f4d0fb17d5153600182730a9a2f345e984b314fd123664780030cee12342a68f590bd22eec5ee8bcd0af6168c2bf86810d1a3f845ed8bd30f2218d425987b90cc517a67ac830f191e12342a686770d1a000c6438cbf193e32a42bd9029201647222bfc57f17990c3e20483f7061d15fe1f9857e8a9b000c12582571775123633b800304c2155c2468099033e321c65f8ca91882326412585a31f25135e3468baa891b0984039909a883b000c2bd857719bd0b4e88585d10b46340a134c269080e10246b4420d841a323a10bd1690a990836345850d0a36083410b804b05a640ac8ac8621083a123413080730aae025c0cf86810951123628f85150a1a146c2468bfb17ea101443f448d800617a42468e3f19b21014429448d891a135c07d8d6c89af322c87d86f101ce168426b45e98006362466e8cff049615ec221d0fb0b4e427220ec68b041a0b4c81586210833225c65a8cad19a22f9a169c20d042e012c30e841925be0b4a20cc04b0a2a0d64930809285a70b4c345820d112e0c441b1835908320ac416582c90c16033c889841d052636146ae8cfb0af64b7220ecac9226a27c220cc68b041a085c44b861d05a6012c188841d0886106485f85e90572112c54a82931ab917a62258cee888742fc2f4441d8a3e143406f84430f922b146588ca3083a2f9a2f4c48d186230546198c250af60a4c03685e9159211444f8461d85a61a2c10b889700e601bc60780f508311236125823319f110666b68cf30af64b52169c68b041a085c44b831106c614541ac82d300e601d4038806f08320784164848d0572187442282930896357230ec0d513d512362468c3085a71a2c34682d2891b30a41f78c24883333e467783ef19e50b4e85f82a281bf14541ac80de842f0834188868b0006123431b82d3042e)) (q (ReplayFast.packedGroup 6 0x172413887db06b2000c1b18351191e18a431782cb054e21ba04ec077019600c4000867f083a19d43ed8c8b181e32fc2d380650f364072033c0310a99016629788848063032c2e480770006016413c809d00ce08ac2e08031239a2a0c52e86171969019e06585c900ee000c02c8279239a00c404e851506b2089c03c81e110150166018809d01963d642e4807300ce01647eb849c80b310646474031800601dc000867f0062048406580591eb2037a02cc0cb000219fc20e86750c5218bc02c80e9046217343c98f750006323c64392bb1961048604e8077019600047ac85c900060d441af91cd04f21ebc33f831b02b60c4452881ac81bf327c1f78ca2813b0064000867f00ee032c7ac85c90d2a1a4c04e8121239a07947e280df191d079606580010cea01642e48077239a0d4433f841d00060d7c18d85cd0f263d240f2821914d232e464c864b25fe21245dd41e58196172403b91cd06b20d44001835f000219fc18d836302b6123424d80550796157c86c415b81960af45344121813a03a6000867f00e6426c1a8850d00e6000481d8077091a000c1af831b01963d642e4851b095a03a43178217163503a61a8850d00060d8c28f82a723f2110c2228aa715462a941db8c9881bf1724001836306a2188431482a70b3a082431b8a52813b006403b80cb00020884349869503da088c2b8867500ce01641b18359059e02742e4800304f240dc03b835100060d7c000867f0636123400c80cb00023d64349869503da15c427285c90c66164c8d29163042e2ce459b8b31154614bc34b409d8b92000c13c82310cfe10741a8850d206e12341d0862f0b9a16746a0879300963dd4387844303ee321a033cf591ebe18a464f8ca30896303a02cc5a30b423652000c001019601dc00187011996092c683400181d23d6400040318862321a000c019013a00c40ad80e903da032c2e4807700061a5428f86930a2a143428d80012026169406f812103ca17142b886390ae612347f080550f221cfc82791d107ae31945dd805900ce414c085818f1822451c7ae41e58032146c28f80030a2a143480980df03da1a5434984d914fe2e5434885971f8a15c466e822308710486074809d0002146c28f80030a2a143480980df00ee032c018815b0b920d441af81210cba136459a8ebd0d2104860748001000601dc018815b03da1a541a8835f19c2171431c831b1635037e00184b109661d5c670400180ee00c40ad800306a20d7c090906706322c6c00c80cb0af601dc074815b0d261a540f680310242165c2b8859f0ba21e4439f87931eea419c28d85150b8a1364320809d01be079480b84b3000229fc5ca81e304464a1c5818a810f95079669382fb189d037e06f8d3682430064065807701d200c40f685c90d2a1a4c0f28593024215c20f2c077019615ec074815b0b9207946978d5d1b2216947f082fd0f261e447ba873f0d2207ec00083d709621d5a0f2c077019615ec074809d0062056c0f2835d091a16947f080550f221e6439f86c7209e324c17e8d0d18fe2f6c03e87ee83cb000c1af835100ee0c6c065815b0b921a4432e81e50f7a2a8a0f2c15b16720a4c59b8b250a5e0e24777915e813b00c40ad80cb00ee000c28f85150a1a146c66a8d2b0af6093c1028d571fc21e4c7ba8fa918a6419c6c084bf21be07dc01d809d20560792018c15b01d2032c03b80311a863d640018cd51a56093c2bd86931aae345c7f082f3097e1e4c7a48f75044a06e4241865b0b2207966be82931a2900c60ad80cb00ee081444b8c990af6079469385a5006208c41288bc50b9616943c987911e921cfc398904f189212bc63540318b4a15ec5e38fe11f262f143c98791189209a439f803083cb15ec127911b03ca0ab45e38d6304ea010c2bd86931e923dd411281b903f6120c179865b0b22084c6ae42ad8af61a4c5e68bdb1a2e3f8417987931e923dd41128caf0372120c32d85910bf22f5a0f2c1e5193d09d63c991c90cd6359a0f2c24f216e446c2bd86930b4a345c7f082f30f261e447a4873f044a413c241827518b619ac32d859103c909d663082698216063c02386d0840b3d6407441e598ae311c62e85a31119056e07480cb055a01dc06580e903ca056c32080030aee09a466a824f097e3d646ab85a5213a355c1f785c9040a000c66a81f705a63452134c1e502b61904001857708120fcc2028f5919a6135c5e68d53049e470c6ae86291ac2168478d87931eea07dc109c2931a1d07967ac821282b707b40f28d2b042634d41ff815b0b2e348a0f2c26903ca07b413a83f3080a0ffc1ee857f056e174c0ad92e91755174e2cb85911a910ade6ba82b71a990f761ff83f303da174c0ad85d90b2e0f746c945d987ba352a2e9c0190d2a1a4c5d58d631ac2165c7e2457f84ea0fcc00185a11eb22eac6b18cd320ce093c6278f1b1ef63ea213acd8104ea0ab67ac8baa84eb00640018cd5049e15ec0f686950d26165c833857118a6167c84f426983da10241fb84031b02355c4068d4283cb07b45e98bdb07e60ffc5e6880d179103a606585c900ee000c1b1835106be1f6c2bf82750ba609a40f280e90bd22eec5e98bdb07fe2f242cb90670c5e1ea418c8bb317ae2ebc15685d88bd3000c1b1851f06a21454286835f0a3610242018cd51b02350c2cb90670c5e1ea418c8c531afa) (ReplayFast.packedGroup 6 0x5ec7884459836a1a6a10ec25904390e562ba90328643168478d40238a7e158a00ac01500450c6e1308556844b0d5411240678b1e019a183c6011ee10bde1bd92308413181410442f586e6177a15dcdf91ac90ad61bf832085670d4c94e429d8a6647a2139c379053909be27f8c128277325c09d424780060c1a112c363044907be099911683770e1c1d641438502494a070cf0b191a1c6202dc73d0a8900e68b28776805300a442381ef03d600e494c82a91de60da41c0805b111102061da878080b721b4053880310ce0e146e681af014e07b40f58cc50dba1b943eb906b05ee0bf438e82b31c6d00e60148847111200e41c185ef05ba0dc434f82e50fae20943978636807317bc303805b00720e04040405b83e207bc01788690002016c1b38381100102061c2880306de06bc2f781ed03d647bc04087cb0faa0c94360831b185621b417a82fb0e3a0acc15a86211d51016e0578598807317bc0178f2903da322c15d86210b6900a64238039005207ac02d92990702202492487790fd622da02dc1ef03d617bc30388a700b60a940539115224207c40f5869f0d320dd432090d510e1016e1b483810d3e48ec40440298072211c00b81ef005207ac012805b03761fb4924877901c21b943eb91ef20d617bc32082a91de603144388143248a22ac2928efd116e153445840e183de07ac6628ce7014e3c74438405b8072211c00b801f0fda20241c0929900b60384417809303da07ac315827281c307b400b801f0462021404880e10d1620da070c1ed03d636ec315869480b7038400b801f00b608c404887ee81c307b400b801f03d60c9402d82310476091c12980911b75016e00b801f0126152a01cc84703de07ac01c80e100b6200c1c09299054a17bc05380c124ae1f4c3a7826f1eee1fd2137c5ef064a0cb41378f771065016e070801703de07ac01281bb072a0df402d8ef2872b0c9443683270652194a070c0e10376005c0f781eb004a0e541a48692872b03840dd81ed03de0b2c1ca81bb06de07bc0f5860705523bcc05386d10fca06fa1cac1eb222a188415440e183da07bc40183812532038431082ca81c3200c1c092990bde0e4440b83710f7100e642382e5072a07b40f580e10c0e00e4305866b107a20e423491e281c307ac401836f03da07bc88a82a9054a17bc1a482cb05920384305861f019e11641928337107a0e240404459839a172c91c88330a7211621cac37107024a642f782e5072a1ee419285d310511ee63dc91b0872b17bc1ca88070ff60cdc41e48078bde172c3fdc38923451ee68f28726872b17bc19283950b961fec3dc91e50fb91fee29c85cb907a20841c885ca8f730c940f681ef0d56182c16583910f711fce03490091fea3a623f7c1ed03d6201c11982491b8d1f9636f87df8ef21faa3a3c52d1f3503be1b783870a621d1c1cf80ef23291f6e1b791b88f930e2495547c186e62f3a2f4c5e910d908d60f681eb1bd637bc11a8df08f7b208c17282e110951ee62e988108f5f1b7c3bc854c8f3313ac5fb45b583de07c46598cb506cd0c6e1be81f103d60c6c2da83188f131b241ce475b8d920e7a3abc1ed03d6168c380c68b1f61196e2f792568c6f196c1ce4297852e37841498de282bb18dc19f815c8dcf14bc35546d19102203c46f84390ff51b3627985448d931cb435dc7510fd51a5e2988fa08d2b08fc6e1469380b64a62335c3370ba5196e19285d28ca709bc3f2463b812609ca31cc3890c6f457478788da8c3b10fc73f8e950986389a2f4c3271111176620790ea8ba7178491c45a38b4616c22e5c1ed03de48e430f82ca852f0a5c14a8e3884df005c00f809304dd16c60f681eb1c7639241198e548b4707b40f592771c8d081616782050591167616791710455164e00d80110189164638c8f791e15162612e8e1e8aff0e1c16e8ef91f41116622c8bce88b714cc23383d108b515ce237854882a7054c27691848ae348bc2b2c6e70fd5040e36681028ac711fc0b484dc8047008c00e83168a9b13b45fb451f9fa200547d6451b86e2455c1cf44d786de02b479c926289a714bc267c6bb22b912fe19a81a4893b1b7c77d9230892312a47f284a4891b185c3b144439dee3ba221cc38908630dac921442d8dbe3bec6158f150d3910761c48c168833047c2484415a07a075c24f841301c509162bc805f048a4434267404d8142013400c44079dfe0d240e443dd85c6417c8c14039850200e479a435f80f63da21aece8d1c0603cc6dc400f9856003c66243518f12130c3e0401980323c0a190c0191dc10c5e00c907286230064190428580320a12169c0190c750af600c912e856f006485c42ad8032194a144c01920c909d600c9254845700648a3422780320a22112c01922c1086600c8d86842f0064637421380323012104c0191845081600c91ce83f700648b141e5803234f20d6c019233d056e00c91a4824300647ab40e980323f3206fc0190ae100b600c802c81970ff48a640139ece3da42b284d509a610b41e48df90026105424f409d8aee4b0483840778b462d6a033c0490ac500c687583ba8003000433a809d00ce01dc06580310fb600042e4800306a20d7c13880df191603a4037903b0b1103a62d387db0006082488980e9080e38fc6bb857b0b6103a600185c904e20c5a06fc031191601dc00180310196))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe3c98320802705dc74282911d36004c74a83f300da12c407e803f1c8a166c02b8e1d099a3de40f18483084a39bc0c382b909ee09743b385df1ca5004e0098e0301fa00fc722805705223a6c2028e1c80db03f401f8e4500ae004c70182911d36387403684059f6a3a848f6826704ba3eb47378e530db238aa15fc23104aa0afa036c1771d0a0a4474d8e9507e6169407e803f1c8a166c02b81eb0026380c65e8cbf099a3de4241852503c612a42128e6f0f6e38ac15c825d1ca601b43e38e9f080a01bc20a44058c9e079215ccf850421078e01f8e45099a120c0bb8e8505223a6c74a83f30026380c07e806f0b36015c24a8ea10aee1a4413390a50422025c71582f302ea1da20bbc0fd007e39142cd80131c060a4474d8e1d197a32fc88984e107be3a7c7bc85c71ca608fc0f18e8d02ee3a5420290551d2a120c2588477084a39bc0c38f6d1f0d05de2cd83df0b8e394c270859f00de015c0bb835f012e12c426882671c561b5473741e38b3613847bc806f00ae47b42148267012641540bb81a509aa11dc24f87c281fb36e401f8e4501fa03dc746910f1bd100fe0098e0305223a6c70e803f04960ae42878e9d08aa1e4c7ba90fb03c637a4145805108763f5222acdb91d36092c2b384551d09159e0228c631ca5143e6dc80451ca63a6c125803f083e3dd43c9845518c63a1222ac3f70c110ae60228e531d36092c22a8f750f26318c15c8e8488ab092c87d81e3083e37a41458e9d08763fda15cc57b0b4a1732009c0131c8a0a4474d8e1d007e011472980ed1bd20ae4225cf591d090ae62d2824b0af640ac74e909d083d004e0788db9002609740398f4708a9004e0788db90b36033c1488e9b1ca60ae464880e70f22004c742844b1d1a1ea40768de880270a4474d8e53047e169c2cd8cbd197e0f7c03a85bf1d3e0b3428785670b9a0c842bb8e9d00263a822b3ce6f1ca60a4474d8e1d1c5605e436c892b1d423ed40d2450f84ce4a0222ad0231d0a17041f642918522380c73184551d0a1e1c0788db888ab0a44701845507f63a3222ac2910779106e3d087b087f7189c1f6c4551d3d0a46148806f1b72086e10d8e6285230a447228e6307da09ac6dc821b843603f474643ed8522391402b8e631ee63a14312802b1d1a43bc8f683ed1bd10afe15f8e6e852308cc7298e6305223a348778de901ee36e4132804b23d90fb607b8db8852308cc7298e6301fa36e4132909a832b06547374233808a398a10ac18f1c3905de27d835e818f0a4c74e404587da36e40638e850f0e3a6c2d3857b0466011496b8e02808b0fb46dc80c71d0a011473d8787009601d40f9821523da159c1384045808a0a44746404582ee380c0638e85008a444c74f404582ee380c1f68db9046616b41fd841b1bd2011484a86211d350fee0638e8507da36e403a83fb0b0d0a460bb8e0300860fb46dc80c71d0a08cc87090631d363a7c14881e30de23dd407387930fe6412471583ff219e3a52148c28b05260a4474e8de9086e3fda0bbc0c71d0a0fb46dc807503e6085403285811bd201148318e9f1ee63a6c28781771d29161e7b98e9a8b0301941f68db9018e3a1411990d70de2039c80484c1a0c63a7a1f6c4c107da3a6a260c4c11cf6161c02f85a7080622343e780fd1d3a3a7c264c6231d19130602f80c71d0a08cc1f68e9b098240246488e9f2226380a260c0350dfe3dd487d841f07e337a48158e9c87df438474243ed818e0f3e74281f981e2438470141958d1e3a52063c0c7032a07e46dc83f107d63a3473d821ba1de03dc6f441f9832a031c2d9806d046607e473d804307ce3a547f98e6f04361bfc7ba90df04db1a0c750421b8436332486882b11c0638ac037905b1f5907e6063858d032a012c1e58483046607e474683ed1d2a3eb47f98fb51f8638ac7378ea11c3a00fc08381790b0907e6063806d046607e20cac0c700da08cc2c98db90b023a340ca8e7b03f3470c8778e9d1bd207e41f786f0832b031c2c98db9079e08cc26084c91cde09b40ca80988b2703f47468035018e08cc2c986f1083e18de3168e9c8b2701b41f7c0e72012189c74f40c79d3618dc74d85b3046607cc10a83f707de0fa41f98db91d1a39ec74a80c70096143c87d806f0de2380c0738cc8818f3a6c0f982151bd218dc1fb83e907e636e473d8e95008a10cc2878593018e43f4293838109360e8231bc5b300da08cc884857b20291666073902f1922380a2c0c5b30466112c70185811d3615ec68885990f2240bc6f445818466112c701806f01f637a4022902f0de21ccc8788e7b2056426c74e826d0b02107c1498e6f007e07dc70e82fd20ce3a82264c4c91c3a114c85b8ea10d063a52264c2690e8213247e4462184661e1c26080711f5a02540498e9504da063c3108e6e89833a1411984c104da3fcc74a85d989be10fc53f44c19c56161c1198cbb1cde406437f8fc11e923dd425d84c1195e0fd488e84630bb1188685b8e1c8c03380c03c84491ee63a122efc73f1f91174e8278e2a89273874134879281f303e41148de9009a3872217c18502fe38740268e2a87930f241e5842f0852124c29145cb806e100439a45b58092436a212c09b04ce10922ccc24b2141163e8ae897a8ac71ebc6734557871214bc5ce444185521c5c220454b86de3e620bdc36f0e4a1c9c77b86df1dd2) (ReplayFast.packedGroup 6 0xac74d80411d0a16940098e7b0bb212bc7c98e1c80bb00ac74d805d1c8a092c731405d8462010401a8e5300e600ac74d80130092398c12a82bf1cde3a5404d90a5063610fc25583e309be2e4202ac24b057e0124722404180ae00d60158e9b006a08fc7314035806a3a740158e9b002639ec2bc8e6300823a148ea8e9f099200ac74d85a7002639ec2bc8d110f2240442cc8de88083398c02a80411c0501560098e7b00563a6c2bc80650f9e1302020c07504663914731804900563a6c0098e7b0af2444c74f87cf209201a43c98e2b1e92433c74a8ccd042a024a01ac2331c8a01240f5802b1d36169c0098e7b0af2173c3c987911e92039c0b78de9006a3a1494082671cc639bc64890271c0638ac0268fad1c3a1cc474a4035802639ec0158e9b0b4e15e42e787931e9205bc6f487910b32398a019c1970a3d00ae0158e5303c6017474a868f006a36e402e8e9521a638ac02a8e1d020e004c73d8041006639bc0bc84e304d9015601980550056394c8738e6f14da08ec731405d89ca00d46dc878700660174038843f09be2d5a02ec0351b72012402a80948067015401a8db9002639ec0198e9507ce1e1c7424055806a36e401580fd1ca500ce01a8db90066391402480551d0a01d42dc90c1012d015601a8db90066391402480131cf60f94746862723da01b201ac02b1ca6017401a8e6f002639ec0158e5300aa018470e818500be172c0fb4061806a39bc0158e5321ce078a02ec23d1cc501560ca80358056394c02f80131cf600dc65d82410066391402a80350dfe1c0c7a486c70e8a34c40458e9502ea060c0be8e1d1c56042c81886fb1d0a3a847e485830a660eec810840f090a20d202ac0131cf60fac02a4035806a015602a8e84806b00ac7298241203100ce0bb802b802639ec01a82651b72398c01583eb079d00ae0198e1d002639ec01a825f1c8a09946dc803704c639bc73181ed00c23a1407b8de900ba1b147ba814900f23a74746861f00550176078855300b901e60098e7b006a097c7228e6304ca36e401b82631cde052431b4061806a09946dc805583f2398a019c0131cf600d41328db904c639bc731825f1c8a08c402a86f90d8e03c470183ef07d600ca01ace6300f2391485e8db9002639ec01a8e1d01e2092470190e11d0a0fac030822908a607dc7374079a17a36e473180f1257e380a02ac24d02d900d62dd80351c3e36e201ac055010600d472290e900f20d7201ac0351c560154746809d0d1639ba04ec0131cf60ff42a986c51e92032c74e861f1d3e11340098e7b01963a7430f86011d3d00d601a84b10b7601f404e8f511d09027603e90e91c8a3e3473780131cf6015474683fd03da018407c80c71c0501b61f68e0280ab01543448e9480ab05fc6dc80131cf600d42588fdd1d0a0fac3168e9d03da10fc7c6807d1cde43a404e806d031239147018d1d00a905fe01a84b1041a3b9474a84af087d00d601a820b002639ec7c68e2b04221ce47b5868f0d0a3a54750840102fe121c27b4211802639ec34786851d2a329c750420b863636e20fbc6851d41031e0798e8c806b42f401a835d006a380c04ec3fb089500d685e8db91cde004c73d80791e5e43a47318e9f00da391401a8e8d21c218b47428e9d07d601842d583f51f660f5a01acf2f1d3e11242254013813a36e401a8e9b0026082c72940139cc6031c00980351d363f0c74a809d1b7207dc257843f09be011472290e71cde08ec53841f7806a3a6c04e8db901fb09ac0f140c7813a36e43c380351d35027601a821b1d3501b61298e6280bb38ac0268e0280ab01346f4403b84ae398a01ac01300aa419c750857700da017407e803b1b72031c722803521be3dd43c9809d22b23a741908e9f04223f840fb421187ee07de2908e84813b031c722805d0026419c750806d007636e401a90df1eea1e4c37b87b305fa120c24d809d08123a52063c01320ce017419285c9099a126c348403b81fa004c02a8073007639142cd84cd04ba084409c8096807708e474a80fd00ba01b400990671d4215dc128801320ce3a8417e90df03ee00ec6f4902b018e398a128cf750f261e3422542398026419c750805d00da15dc02a849b1f2e13348ac8e63082e391474e829305fa07dc37a8f750f421e4c8d785fa81fb394c00980fd093613340f1c2331c8903f602e83250b92004c833869080bb01b400990671d4215dc737805d1c8a07ac26680fd0906126c133825b1d2a398c6dc8e530812017c88587cf0f221e5c74f80e71ed6324407b8e031bd2444c026842f087e13da02ece6f00da004c8338ea10aee01540f182390466394c1308e631b7200d402e849b1f2e456420b8e9d083e0a4c37a8f750f421e4c2fd85510b9d01760f182611b7200d4731823900263a541288e2b00ba05fc07b859507e109460f68055021632740c8807d02e200b429f8251092e3d6426c425180aa3e5c5cd8fa48473078c0bb82611b720fdc22541e38466394c0f18db904a21a34036801300aa3a5411c8e2b1e8e3274880807d0abe406c1e5853f092e4bd2128c17517863d1c7424239881205fc48741e380260c6c0bbc2331ca501b6009823100da39bc07e8e4504a208e46dc831b1ca503f62cd874a80db08c4009805504b2093c1218db91c8a394c2da859b099a04e410840138026398a02bcf591ca5)) (q (ReplayFast.packedGroup 6 0x14bc1d583a90e221f2c8ae8876840311942a341d180121fa427a888e814714fc23b85270366076c77f840700c20d6405140098012228444e889903a21fa429783ab0752422427e8ca483a314bc1d283a70a8a1df43a48201075614bc1d49089067a01641a18c170ab615541d786630f761e7c2a287790e9a1ddc79f83a50a9e156410c85fb03a203b43c04201a4d222920f5c16509fa04c425f419588fe05a40948eb082af14b422b4009900a08040ca821d03d614ac0ba83a507520024454846d0a8245ec3bc884d0e9a0e048ba8422801314ac00680090756153c2ac83a707520dc410482190a8a42243bb877906863cfc3b08efb1f32131c34f81570da61e7c2fd846d041603b422b41eb874a0eac1d488d1117207ac42f85f901620b8c21387530e9e1c3413983450a661c4a0f5cf5b11b207ac04f8882843b04c4099821d11b207ac441421d826604bc1d283ab075214ac84483c71929086e1d283a90bf2109c3a787d31f3d0656100889d0a5608240ca81ef113a14ac108881b10260dc410c42118266071c92c8210832b22742958195212e3bb443d885706ea22b410cc3ab07520b8c84483431f31065644e852b1dda425c92c8219074a21cc0ca864b192a3c1c65b421987560ea42a281eb21121e0c42183430e5e0eb210bc7650eed08561718387172e234a108d035069602dc2408097005a0d2427f81bd837a0762106c391011607620cac3a507560ea43258194840308043f4420987560ea40d89088840312c444e852b0412222c1d283ab07520dc4844820d040232546528179093630f2106c3ab0752016c1a1908884170e941d4846d0a8a1d0c2114209913a0e9c1d5852b098e1af43bd85448403140465241fb836220620fcd079185507de84b8c970fed07c625b8c3e83db1cbc46441eb874a0eac8ae864b1f6d07967f784db0cce3fc20f1c36f0652415c67341d1874e0ea42318456837314f40e88387117d06b616e8158832b123c28241898a7e450a0c2c085065606320c1c09f14b603f453d417f811607820bec0fd125905de6b8813f06fe2b5414f831882df149c02b84ac82db163c4b9415b918a05267a287c0824307f4117411f89e645743ae87d50a061d4436640fd871a11a424640f985ba3e6a078c36d0f91039e1c081c881bf037c07388eb023e258a073c119023a273206fc9ab127a046c599403b8af6092c2e64017802e00ea026c0170099006600b80188197005c15a40c7802e0c4204ec017056d026e00b82ac812f005c1444095802e09d2045c017045501e600b821880db005c10b406b802e0822034c01703f5019600b81e480c3005c0d6405f802e056a02bc0170241015600b80de805b005c016402980d24072012c40f0539007e2f78f36802f007c030801700aa16c400f4017803e019400b805f0b45005e00f81eb00ca08c4012801707020dfc035884a802f0094032801f0462005c0f8802900ae007c0f580650052212c118806b8f7a21c40fa85e91d5500a60f6801f03d601943fe862b253100960328025051600a43ab801e804b007c00b80251096030c40482e1015a08d2032c01f00c307b40f5870080bf007c16f802880ab007c02a888880bb0dac3e4401f905207b400b801f03d619ac2f0863a80af04c48594055865a1f9a022c5310afd010e89d915c808308046a0403b8a4e048477e40359e8e37f2018c20705a500ae13b804904e1004e731803500563a6c0098e7b0062100c6dc83e91d0a01d41ff80551d2900d60158e9b002639ec01883e91d0a00d42bc879b00563a6c0098e7b0062100c6dc83e91d0a00ec7228e6320c60ffc74a804109a238ac3f98e530b8e1622020c02b1d36004c73d8031080636e41f490551d0900ee0208e6f0062004c73d802b1d360fa4742803507fe3a542018db90076065c0ce8e2b1c3a3ea437880e721a2015a01dc031002639ec0158e9b07d23a142018db900ea45246f48e6300563a6c0098e7b00620fa401d8e84808300ac74d80131cf600c42018db907d23a1403a83ff1d2a067c8a48e631bd244e4722803b808a394c2e380ed1fe2380a01bc3b103b900c60158e9b006236e401d80411cc61e4407380371d0a00c46dc802b1d3603c470191131fe23a7c2e3821f1ca500de01b80131cf600c46dc802b1d362f1c3468e94806f00c46dc802b1d36004c73d8cbb1cde010c01b8e85178e0ee47954043805641dc74d403780863a3473780131cf600c46dc803700563a6c2bc80f3043a380c71591131d3e16842e8855d0f2637a47a4805d1d2a441c6988e1d1ca607b4026405d806236e40158e9b002639ec26883e11fba15a4729804d048a060c70e4043802639ec0188db9006e00ac74d80410f263d240a28bb88083004c73d802b1d3615e47f085d11d0a00d60158e9b0b4e015a018c05f006a394c03980312076387402e80411d0a00ac74d80131cf63cac3c98f49194219fc75040319cc601740158e9b00823a142d280351ca6004c73d825d04c2391473780311e56428c249403184ba3914715806b00563a6c2d280131cf62234021857919763cac3c987911e923dd439f8caf0d7243ec0dc83d7082e103c23a8de9051614cc7fb83bd0061017e02e802b1d36010474285a5006a394c0098e7b1d2a017c12e82611c8a39bc85b8f2b1c3a1e4c3c882690e7e174a02fce9500ba) (ReplayFast.packedGroup 6 0x17849578a4681a709245c38af9138a28bc16d80d30d2e29dc3748ef70eee14c436f80e508d233142a180a71b3217845b990551c020fcc6fd424985ba26845898a050437086c379421f80f20a7410f8b4d05c627d49648ad0843f2da414e8b4d05ca087c0a1807904ca3b2c53884690a8e1ddc3bc82891df6182c10cd257014717bc2f084710c6501e614e823300f20864051824905c62654568885915a60e240a284690fd61d8c3bb87790c2618343ec8efb0ada456c92b8635001f15f40074249970e2afc8c889c48147028c5b48249137107b63f587790f0648940f6424984760dc43f587790f061cbc12a839d244a2c7a11dc37d0475028e5c389c50fd61de436f92070145086610c824915320b7455f424984920b7417289a11626298458a87eb0ef21e0c924872f03fa23249128ae0849309245c34145a40e3d144624079853a08cc10f807905c62e1c8ed80a381462dea03cc233043e0ad414e807905ca2b4442c8a5508d21fac3bb87790fb23bec8ad92570afa17bc56991e30ada182c309860d0c6a096c2f0879d0c66051481942b587220a041c082a1006e0834045809724123bfa01bc15f024600da03ccb87157e050c03c8b7a843f08cc14e8219056a0b741728b13153229847768f5b16122c3c58a88c50ef23bec8ad925722ba087a15ac29d04322be455f8eed16f608f45c441bf86e606fa077c0ef0de50ab62f79000826f04dc0d2429d96d22d3412a829c85430e04932400f801e40ca14fca150c9628fa14ec3710eb5098e796915c84b3096413140a38722466c23487eb0ef23bec14e8abf231e4a1c4e28641212e2cac8ae8b8109fe04cc81a8fed08f6028a14ecefb0dbe0e440a18607049a271492490ab165630ac83582a10696491408a8641170213fc45d84810f860f041e1808b08f201947aa42938a8e3d0c7cf4079971223143bc86df1df6481c7cf89c5157e0e0403c81c7165645745c042918dbe3772144cef70fb21e147e58a4684eb14e407f426d8afa19343d9825e84d7198c3b8825e84cb0e1c511400f8f420992002c005001d09a60028d5e84cf0014356400b800a002a132c0050e3d098e002876e84c30014812425f800a1db212dc0050d5d096600286b484a32f9404c424d872206d4303837d0502181486190030ebe02fc03291e10b3908d604c8db284672da44a78233046a2d34234824d05c603c45b5424d849a2ad406587eb0f061cbc128825587122daa128c8db163d093612682dd15d909361b88aed070a1d1a065c28107020e440da86052006482c03282cf0b3a037406d80cb23c109160458a56818303045cf424185c603c2065c50d019508ce119895b11e225bc1c484d71246090449a87eb0ef21e0c855872f06fa2324912894084830dc416e87c908de2592119c2411372093411982450fd61de436f90ab19ce0df45a2424588721fac3bc90ab06fa2c7a119d19b048a1fac67382330ef109361458249049a09441148b1484a348841bd852f07124a341d7920f2372146c0ac84f30e4a061c2be87d901fe40cc24c856c849b0b741728b1514c214bc21c8ae103fa49243ee87270ef215b44648c270d9a197419284e5161e092e2f08f8484932e2407e8af8848b1b7c3bc854509ea2dca120c24123222ad2120c9c513b2265417180f108de273a11ed2510eb211aa11dd0ab0fbd08d611a8b6884732e5c46d423594464b245a6423395362caa117d03308361932115c2e308d203c2114c6c91f4501161b88044843f19042f78be515c1087637980ef043703b407d927284330b8c93a420ba1561de2104c5650d2d07e60fe924880fb043c03e41f787120db423582d51de1007e02c801f1f2107861c28f9a80fb01f40b841d380ca0b3a0e8c4610c2e478a0e0cf9f1e8615ba0dccf450add00160e08005113a06bc1d583a90a5a06e438890890eee13942b781d111a906e644e81c10a5a2374002889d035e0eac1d481b90e2242243e5848b20d50746002837b113a06bc1d583a90e2206e436e87770f960454662854720d61a7c053845f0c8217bc8aa41c1913a14bc00283ab075246743bc854708ca223a0dec6670cca01520dcc005035e0eac1d481f8835b0e140d640a3a4b202dc05e8097037901b629a80fe809b070409e80a3009a01b403d818881eb14fc03081e0800b22740028804817b02dc05e802c801b071c1a49196801314c41b883870a8e0e7c07a81d2800b228400483a503720014273800d03ee08244668c971eb604cc45481d110f221541c48c95187a0b8c64289e10602320a104c00503ee13ac1048f5b206a029c10d88508413001427584e7118d07de27687e8801b001427588a5000a13b427384eb03ee0e240e888c70fe23bb41d28c95190a320c0998c3d10a221dc17d830105c61aca002c8b307120744104800511ae13c446540058ff20e9464a800d000a120c64b8f5b026621f442d8c85187a0b8c64189e103ea1612104c4f51195074629783ab07521c443bb87ea837307440dc81c70bce0da4320869d03f71aec3ea41b983a214bc00484e5112a06e40b2919723320d241c1839103f601ec07180a1039214247f7865d0d521aec3f041fb8a5e0eac1d383a909be197435487dd19361c1a0dcc4f109ca07ec78685070a12207429783ab075206c41c787070fba1ba4354865d09ba053c0dc41fb83f6))) (q (q (ReplayFast.packedGroup 6 0x1cbc255853b06de23243e482dd244a2b72255d2af1f46483c252c5e107df0b944c141e386e20d642368aff1396258459882dd03c50d6629785470f921de416e86df125e26746738ada86234ab422683ef07ea0d64393872d0dbe1d442a484f512d625143e088f281df0dc4069c3890a5e03bc1889245258e283c069839e862326ac188897881df273451a80d301dd127e5bc81451385126e5bf9207139109265cc8a430492275224ccb71137e49145924497970a2cbc92289c886030c3c2378b411622275416e83850fb6278417f83011b9a38fc0539296892b2dbc0a289be86bb0c941ae44938a5e1cb43a88547118a11bc4e5837b258e2e2a20ac325066e0cec227841488a72834516811d11fd0c660a3830f08de384c7458e691c4a05e417f8944853b124c52140d1829e034429e816d053a0c64506429d827614ec14e8a1081a3114c24985312592034461789c88927286408e8906888302fc91b8440891f39f474483e907ee39cc0258db0891b11bc27884f512da002c482448b946a13cc480448789e213d49648904890b051c70a8e8708de037a240c481090a0fa436744859d02100c6d744819ce239dc1fb8dac88ab06dc871445394863ba45c2444d96ee2c145c781ad13a1112e1fe86a888932e644ea8b85035a2c4221dce8f1cfe0fdc6d943e187c202e4016443981b2461a217c1fd1de5109e10d82aa883f107c67e44258a124322211c46124e5107e8a885e687c30f84016441b8712236a16dc2e505b62bf220ac2dd14c9102606b8afc8207040c2a444078cfe1a3418e440580064162200c38907fb0e3457243fb854a0d6c94586ec87eb047c4a943f1a55a254c46d8fa315c50fbe237846d171d05fe1c8817e823f0ca4591411d823a047a1f6c5eb060d0f9623b809b037a0f8e1e092b087c303a481643d788de4a120ffc28103fd0ef67ac91131e69028607e80a086bb0e241acc371073907fe1c081fe863702d40b04311a2ba00263e587d50fae3bdc3a8872f001103e61b580f882c3059c0b042b981fa280a10dc0b50435014e02982b905c34b245a840d192d62514068896c857315c402940d188da0d62005c53123c6151c93987770ef2034477d87d9187e3bdc774915b24ae18d42be800a842f14c410b854681432b6457b831115e902065bc915d164d014e04080a100a6289c776838105c2325c27c838906360ae41de8a1085730e2423688c50ef21e0c77d872f11b60ae495792570bc248b218dc3890a5e240c2368371255e3e6c2f082e511e90b862588eed143e288423691e3118a1ddc3ec856d0b521de477d925722b617d42f886430cc61eec40a826085731e0c39787791df6495c8ad920f1f4617bc32089db17ca27ea14ec3890a5e0dac46d83290e5a016c3a884f3063504ee1c4852f120a240c23688c506e21de47cd8efb05ca495c8ad915d11ea17bc3208be511f50206050805314623bb451588c50ef23bec3a6813b08ee149c64b84f901ce283405383750d3a190404084a482773bb4515846d11fe28b418c84f3141a3bb451588ff027628a404383b71ce639d46d6867f0c5e0942029c29d06ba0ae402982e123fa2c8a170ceed07524ab41eb837107c213cc58882e117310f869568af106e20b742968f9887af24dc296846905ba3b5a029c38107ae0ea405d81c300a61ed21ebd2ad12a60ef636488da86bb0a7415c8eed070212c41de80bb23fa070c029835d0f6a0ec21aeceed07021ed41ae43bd877a0a721d8c3d707622b7c0e88b3a87630e2429784f30d9a10747c887790f0616a477d872f1f460ec456e43d7927e074449443cf86e21f221dec2b907520ef407e8aea877b3bb41d483bd01fa2ba21dec46d23c623143bb87d90ada16a43bc8efb075212c407e83b186e21a7434f86470c8617c4432826a86bb0d741d880fd160d0ec61b5838908da23143e4878305ba1cbc46d893286bb0dac1c4852f06220d7419484f300b50d7607e8930853b2d441ae8eed07020ec405d91fd0386014c3da829c87630d741d48eed05720a741d883bb81fa2bda1d8ceed076203f457a43b986aa480407443b188d204ec2388e73076e0eae07e8af2875314fc1c88eff03ba05a4045435d857211a429785470ef23bec8ae8b4a8637231451c42e185ba11b43a340a18142289c17084fd1dda14bc18d8a0d14220dc41c4846d1f364abc17285e113b90c6e29784fd0702071c776831906360b941ae83a78bc20e9623492ae86bb27944f383598b86151a19ec5e1255d0c6e1c4852f06ea3e6c946846d0c9628e218cca2d14560c468ae8f43118909be23b852504dd05860b0802c85f7058409181a485c347f40988ef522de02d40168167057f13f425f42b98702149c27c80e7009a0e8215bc0b5014a142c07340a1853e0a848cc84fd232e0d541c0867722624974091802d01420254155429f89fa0a848cc81652406008c7f7807b0a1200b405080e6853b2c9c11e8ad88513096c3c8407d80fa0b22124c0af0de5087e2798f98843702ec01640fb8442023492740ed8bc20cdc92040d38a620e3c6ce8cc501f603b43614079853a01e410f80d3169a0b8c4ca89f504362b42069c079043e0a7411980d3169a09244eb8a45013e0e1c5a18fcb04cb1ba477b872506e248948d8424985ca4b244be89e908d21fac3bc8efb2156456c1be829f09fe) (ReplayFast.packedGroup 6 0x1fac3c1872f0ef23bec9648007020a456c92b86410bde25fc5f2920f05ca25c2082c0072282014c3f587791df603bc14083910c0a0194167865b237d03be3f587830e5e03bc07e899881df3e8c4d240df8a5a103c230845681a716bc1a840d185ba1f1201dd2c912e9002e1c4811a800f11a40058053000e037c06984710a4a00ec964852f0a8e1de477d86df09f20bdc06840dfa302037c075c5470ef215c477d86df12ee051417b85251455037e59789c90fd60dd43bc849d0dbe149424d40d389f200ec964852f0a8e1e0c39787790dbe478c30580d10a763b7c46480a71f4e03940c49225142103464b9805d255e0b942f0897080774b244bf83710fd61de436f849d0a76149451e400b88d2014c003800b09ca13f401d814b0a921de477d86df01a2478c07783af0c164b2416e84710c0e05b476f8eeb014e0aa426680d305023c9c1a482cf1e6a0ef496986310901034e4fd811911f100ee27e814b09fa1a2401d80d1227a478a068d2c9053900ee3468e690cfe13f40a38e1309ca15243bc8efb0dbe1ddc77b80d11c4a0c640bc92c90275002e0298007051612c406f817501a611c420b86070016126424b80eb09e23a4431486311cba3a4c74785a10aea0e543cf8793007617347208089047e36cc9698e4e81d715c4516400b820a03ac29783890a8e1de43c1872f01de13c40058371142625ec08dd225073903ae18784f12592290a069c1751d0e03ac06981890c16046c24c849709e21d8c1c78a2c8237396c74382e523c6046a0c4c60708820a0484685e10892489c28e82a882370c3c54585e101f6423483082a281a73a1c08d8e5b1d0e0924172849306ba39a41cb80d309e20cf496489e681d703ac30381890932125c2788571057106260c480ef09e2002c15c4189861e13c418040eb81d6046e24c849709e2127a075c21d071206b427880ee81bf014c003828b096203ac20b860701be046c0a5c3110ae2114a08dc105091a4b2424541059d2218a43188e5d1d263a3c17283950f2a0c8206fc1471d0e0734709848d01bd03ae0298147000e11c474381cd1c26121c06f400788d2001a062c41300c2006e27c80a122d5001e029800708ee14fc0da84f90036001c27c8053018a11dc29f81b5020a0c441c88eff077a13640a58471092a19cc15140c5800e11dc29f81b500a613e408d801b82ca07947f781890cce44ac7b3801b0022052c23880c501d5046e23b84f90a7e06d408283911dfe0ef426c80950236052e29283ed0141046e23886770ce639a431983f50c16478a082c05309f211dc29f81b50002078c29283ed0a46104c7fd834906aa02848b58061078602fc92d84a6814313e433383e4806b14bc8ec400788d2001c23886070a7e014c01a84fd020a1264050828107220ea477f9237017e0ef404c82a9099a052a050c4e50a921df4365847100020282082c4fd08e2181c29f810505020e441d48eff246e02fc1de80990552133408d814b8902175c31390d88237051c06f830f1c32382c7078ddf0f4a478a082c4e50a921df436584fd08e2000408d80a18c0e14fc0da86890142033c9259211077204140ee8349054e0aac26680a7085610d408084cb01061202082d2110a7e13440ea8fad2376120426682a8806b014c0038471006a041424b852f0a8e1ddc3ec82cb0c0e052c23f82ff017202fc016852f02ca0ff4354865d09be01ec8cc42cb82ca181c29f8391019a07947ca82ff017e05fa082c3d702ca181c29f80010c6218a40a5847f05fe02fc0bf81048297059429f8fef09b6199c33b912b1ece499c0d34105814e10ac05c80bf086a1154016814b059613c42a487790efa1e0c36f86cb0e5e3b7c20a81a7010601cc0468101020a3ad41f742cba55e2d9a01ac00708e2181c20b828b006a256474886310c523a3c74983950f3e1e4c190823106720d920b4c4f1129900d6303853f0c6218a40b4828107220ea40ee82cb246e02fc01a82ffa15e0aa20b4c7eb0f061cbc95783f082370c3c1b88358814314fc0ed8eff02d205ac1a483551e020f82003c053000e028427e81471c2619fc3468e8b1cd20bfc59489a9023624ea050c053000e02840298007232e0732050c49707060e443b180a10c16112484641cd92b21212003c0530962001c27e81471c261a2433f868d01be3a2c73482ff07ea478c30581cd07620e441de848f07510ec684683b0839b14fc25881db1dfe13440b4816b0722123c1f083b0800f014c2269199077e079423f80cf00a60f5c0b28175039a4844956814b087a13c42a487830e5e10540d3808323da040c11882dd000e197420e8af0887b146428481ad0c0e12ac949843c882b0d7420a44aba55e0c02224c60706aa0d242f085dd08821f320d6c1ad08920dac29784930a8e0e7425592250ef10f5e0b2830f0a5e0e241eb91e30a8e0b7430587770fb21aa432e84df1eb22b9c1c88f34889b051c2428e1301be13c427a894c83cb059429f81e487570f2c773402987561132003ce3509623b8c26f8f59000e3aec36b8703005106b659d8adf035a26b21ebc7c900ba0dbc4d54249861e13c4124421d87ae087451e81ad14110f5e4d2804512fd078e27c81e307ae0c4429785470ef21b7c4d892071856255c08c8b2686232ddc4af8b2f139213d434341e3a55a0c4429781e308de151c3bc87830dbe)) (q (ReplayFast.packedGroup 6 0x3e72068c35b069a0c72067c6b104bd01062768c270ef20e24297802f9df60dc48ad869f00b619042f783250d4a381c4c2402582de23143c1872f083611b41208a9f02de0dc40b788c50f061cbc20d87790dbe14ec77d874d0eee3cfc23691e30c1605ec03c80350cc2197c2768249071214bc02d80d1065a00bc4d3838110d60b6c56b8a6700b21a7414083911eaa07fc2f085ef0be217d41258bf9019e1d7c020825b005203ac1828227004a037c3c886b71ffe043c0698e0883fb140431892ae82df2d440b781fd118905be0bd919b063205ec03c822b09da05bc50d80cb043d05be0bd8079118a1de477d874d08da0e040d984ed067a2c6414883751696016434e85ef0c82087c14083911e4e1d7c05a802906ce0ed4178816f01ba3f7c052421f843e2b9219ec30900f10c660a289b0862311ac4cc4309943608ae1c78152843f2a142a241bd8716054a0bdc17b037a252a0bdc1bd000e0c241b8817b060208ac5658b9905c614b410f422b84562ac20bdc1bd061205ec180c38916c505ee0de830902f64414180830f86e21e22134c63504d23492180c329163905ee0de817b13690bfe39282b79dee44da0bdc1bd000e0bfc0de817b000e0c041878007184e13d415b417b800e06f455d9191138103a61b78531070e05ec2a2805b01d24612187c3890ef21e0c36f872f1dd623241cf818715621e2c02c4309837a2d22180c36d06de264a17fd1911595086648f918f11d906f623081bd000e0bfa0dec1bd048206f446287791df60dc48f1860b000e1f241728219149d06f623081bd000e2ab217fc52d03010bde30d921c85b30e241d6418185262ae20bdc36f05b205ec8d886dd0302110a16dc32d04390b66775836f02f6061c8d840b38ef21b7c05942cb99ce2c8a15dc4f513a10ae6297856b0d4d0ade4e5919115890aae1c688ce82f33e7c4fc40b3937a02cc55c40e982f22802029c0e900a50576194815c853b0c4c202417786b605da148c4e9107504661c38118850b001c03c428386f61272134c57d04d1009e273802684a31d7c7de424b87221672124c5370e6d08fe1c28389070e282211dc36f00b5007e1b8801e846f11445bf423583aa27b210ec3710ef21e0c77d872f24ae1a7446d85ef0c82282c5f289de840f151c5a481fd8ef23bec7cf8aac83f32c348288a9c83c70b646b541d5870a0b5446941cda54e2bf20dec52d0525026e04d84a8836f450432a8054835b2bf4561917316fd06261ba8fea830719dc34684de82fb0dc402d416d84e209dc0248092805f00bc0b6834e82971de405ccefb02f901ce0a584bc808f07f45e5804704e201cc18b80b50171011e02386ed1e2505f68a5829081e738140798dca82db17bc8fd414ba25a3ec20a3c91911c60514488412188ee04ec09080928277012c02384a6824301c403a9142823748ac155410d9c1a36846d581871b6503be36f8efb0eee0532075c1b7021902e60fe91531e3d02962388a6280a700b410d80a480770a0c15b4029881e1e047988420800f00a40038605017211dc8a0865709f201940778007017200a401d837d00a6046c8c0846901d6151c10589c8823713e4140853f07223bfc1d4816d237d02e601d80070052046c126918100a6181c3af82810312430c302837d22820194183851d00aa0d4c1ab85d70c6611a41e584350856151c3bc86df0172052c26584070902045495c40b98076046c01480070c0a4504032830708d206f430390c301720a047798189085e105c145812102c249f494084de824325640f1411b807611a40038029050218141be83cd08e2073473940c58a7e05940bf4029818a001c01480bf84de1642014c029000e031427e8335007607e408d8121017e06b2090c46f0a921ddc3ec865d0ce604840c18089027614bc225413b88120b6c081411b83f213c41dd92a280530314003803b08d213f4029813b08e200a408d81cd1db5046e278849f2545031600381d5007605f430384770cae13e406287c30efe2f9408d80e5000204b41f081830132051a0bec03b03aa11a402984f902fa11c401484f51d0d05f60be895e835b03940d68dfe83ab07543038417000e00ec145895903f211bc0f1867f0d1a1a240a58be503063a8c721808921ba133437e41f995e603f45bb41e39d0e3a4431486311d263a3c2d083950aea1e7c3c98d090b9a08c4044823483ab11a4029803b000e256409d847100523a1c73986891d12100c1f48db11cfa02647ac87a6839b2d2c5a483b7168d06b606a80d713fd06261be8f1682db0df41038c7b2161052e27e867f04a1051e1c9872b028e08dc184814b0ce63a8a0a5d14100fe145c7c285d70509051e34584bc81c70ccc12540cd9d1e39d468b8e7e817f059426f84251fde02fc23e86071dea03342af83d907960f8407180b92001033619a8ff1028e03341a987be817f0df410380bf026a0fea0a3c60700aa3d9c18380110c520eaa09dc3c50b2e0aea08dc65907c501fe23b84d900fe4012077c60725620c1c86180550866175c31940c58a7e06d427c865708ee1f0c29292b10efe000425083ed018900ee077803b0476001a08cc389144d03be01d87eb0ef21b7c29d87830e5e0dbc003837d255a0e7c1ce82dd05ca0c940778607052104163208be481df07e452f403b80a600ec082800700a60934077410580a6) (ReplayFast.packedGroup 6 0x3bfc0ec853f24320d340c3409d86fe036c06e809d04f908d61ad834d0469097e61a89b2846b162c89f4091846a024211dcdb51b6e013c6d642379cc2395c8de8e0a846b44b46a2402792ca258c0138966845b080c6a2422781b6037418b80c70666083a10cc07d22220c72064c6ef044d02be0648219015e379206fc0df0459078e22f86310a92041c04c8e8f0ef239fc6d986df04ae0fdc0ca41bd88be18c42a4810701323a3c6e787791cfe36cc1fb86df032b243c53a8a7d21f2261a0c3c4470eea01f61ad807c81eb104c07a417988ee0b9a0a6c391032a462c0458a5701e9052e2b08d5481b34a2418f40458a2205041e184ac807306040148039008a036421c810589d62522077c4e71299036601c80b911f901164a380398052060405c81bd00720e14276801f0a56036464b854d0ef21e0c77d872f03c60114303814b22b604144b840d980720e14276801f0a5615343bc87830dbe1cbc0228eed01b2052c4bd40d9a1f225d2022c235007306f42768260805301e40148181017200e402280d9000e2a4c3b587270e5a3bec3a888c502f100e6022803901dd01160a6804501fa28f20a6c237145500161bd8531236e46142a28f450009052e11d8325029503be003926c805301e41608029051a0604077826f050a0dc4298845120da45b43748ef705aa1b7c77d8777132e053456740ef85960b040148181051a0e2c14280ef04be04540c387db05aa11446cf418786e2061a165c029051a10e40c042c1850a462c294910506fe00a41468181087213940778ef5066a04c40e580b7017a05840d3808d14a245b2077c43908a245b416a84c48053060414682d1005209bc16082850a6211448368ac313921ba477b837901dd00a6165802909ea0b32168c181220a0b0401484f1059b11445bb42cb88a2257a160c45117090a361468078855727cc27889f0851b02e40c08a1b000e3ab4364876a84c30aac51840d981b2108a0c0cae5259206020a5c37d029615120aac38706e214c40d884e7256e3f9c0be91850eee1de416f81551df60cbc8ad92570e36190c14682e8830302e44fe406384c20602002c063000a3c42134c5f304d107e6232854705061de205cc1f901722b92156c27700563eb2066c0cd1c8109c6138802b23ad09f616990b284673d0c95b422f998a47bc05382ac8453139c2758b7083f302e40fc410388d2035c08141f981fa2d420fbc52f0a8a1de477d8f91035e0dec02c869d0cda003a0f5c4ed09ce25b2084c4ed09d6259a075c38d04fa0ddc0d78bf71f2201643bb87790f06183c2fb871d0dbe19b407581091e210446175812d02221f0a0edc36d05aa48320c3c187132e239430b8f9109ea26420c3c38505aa07dc479852d05763e6207fc52f1f2203fc3738187248d06861c484d681770e241d783cf09ce11b40d040b9845208cc56b81db066a02ec142833513320df405c87790f322b9a0edc1eb00f214ac0ed81f9153a425c4d2919309d62c120edc1db05c62a420f5c1eb255a08bc54e84d7134908be27e81db074e49aa0edc469079d06861b8852b073e278428d87250fb208ba05dc13122de354405d80b50a0e025c0ed91f3034108be2be91770d56197c11742918c7a1d5422d425f8cae485a119c233125603f44a94233a55a097c1b8801f05220c941148af10a5e08cc2a684ed0eee1de47cc80590fb20b8c2f78a911c0e3bb4188423384660a1454882e309ae0ebc4cc84f3220a2baa148d2ad061d09ce27a857284bf08a456b42598c1a184c13042558696044a085c10b1f8d09261938704843f0b44253421d824a06820f4c16509fa06a20f3c1e703d21c720fec37b06f22392058c40f0bf20b8c0588f7d21d61d4c1a2870d04e5074613e82d50581060638d832e82df192c20c415d86f610b2083c10707b5043e182824a820f0d7c2df8f59059902be05880af11c90016083800481a70f4c1ea8258803f00945b1810f004a05ec0698b5f09da153420e87790cbe198477d83891f220bcc297802502f60dc48ad925700b615f42f1832d112629bc12d85e10f5a007c326845f090607f2069c02501a615343c1872f08362c72069c17b004a0e242978b3d06e20ca4069805a823f309c02c87790dbe1e2a087c025169103ae1c690910e42197c33080ce81bf0a1c01640d389ea2e32059c3d1168d00e629880390add00a606c926e804b05ec012846d00f214ac0148180805f047c19d82e3157100a60b7817b00f211b4124802f004a02cc01480cb144d00a62368c1b0f061cbc3bc8efb0e9a1c543bb852b023e2c8c1c0836b11b60cfc1a1815d22b61a7c5b386410bde103c01485271a821c441da81f308e618fc25640b380f211b460d87830e5e3e8c578404186da0dac555402f804a05bc0bd802f16d602cc2a6402f80822dac29584ed137a0dbc2a2877906fa00bc85592ac805f15143c1872f0ef20e74196802e8083010429584ed0a8a1de436f82cb1379010612a8040808f0df4140883108b101065a2843113b100960b7817b004a11b446282410f061cbc0698041008e293c0bd807909da0e242f08471003d011e46287830e5e034c2368079049207441c487791df6011c065821c808f296419985e122b61904023404182de23143bc86df0a7611b412080411319034e196844e808305bc0bd807908da00941c4804105ca)))) (q (q (q (ReplayFast.packedGroup 6 0xdf414086570722006406d80dd003a091c15280311896031a018cfd30282111c02881dd0a221cea00ec0dd01b600746258316803b0df41409215238e007200cc0190666011a00cc17b0cae0062015c2f30072093400a401d86fa0a041c881b50032036c06e808b057a0bac00191c080330a041c881d904c201f466b4015802a0ccc00c80f0802b004400c8657003a4a5429684691ae211c400a401d85e600e41c881d905e600e40088019003a17840bd80790a56195c1c8807d00623f6416784690c52005200ec17b00f214ac00f84690055006600c801105e600e432b8391003a00cc045868d022100ce29283c302823d2c256844723e1007617980390722076417980390022195c00c8333003a0e4490c8287214a00cc027813f236649e2027c0c31b3100ce3468018803b14941e181411e960072018c657069a0c7433c807080330bcc01c80110cae006419180310bc214940da806b01b60374045831705d611ec096811103ae33b42568033055a00041e48027009d01ae17980390722076417980390022195c00c8323006217841c8908f00fa3f640618eff0a2201ac08887c31fa201c63c7827680d700cc6cc401985e600e400c8010808b0e2407f40198a4a195c1c88019027e462c0bb809d063e486464680708033149432b839100e6006417581dd008a083200cc5250722111c847806b01860d6c1a691532166484c64680191bea1112039c4f902f20ea2038d1a1095901ae130808b08f604b406c40318cae0e440da853f09f20444000808b01ea3dfa00ac01f015d00461798039072206d400a8011050210bc2ff806a802300440bd80790a56007c23489471236090400f829312d5009e11185db04ed005600a91cb05e600e4008817b08d2009c251803105023c4c1064027804e00541798039072202440388fde802b00440bd82f30072007c1c881b5002a11a401882810196094412381470bde01cc3468488808f0a04130403182f60bcc03c801f008e03bc04940158022005423480270061011e484891904822432018c2f3007203c406e80db06fa032c90a87b50062011a078c01f05e611a40bd80790a5600ae049802b01df251c16f80f112a5009e008817b00f214ac01340939212247449382e5017500560088015002211c2038c01102f60bcc01c80790a56007c1c881b506b60d341b182810a8e1de43c187090e5e246c4a3836d00560b7c1cf827b0bf20c02015c01f05262442013c01f0c82151c3bc8efb22b6251a00ec391088e076200ac17b0a02026400f807901de03ca008c2f300720e4400885e1000200748c58015243e024a00ad18b06660e440da8f0504f209dc11182210192005200ec2f3007200441998027005601e42808107021608b4049801d00e20832085c3330bc208c417986550ca20194876816d0126088c2c48447009619a421f80cc80570ccc2f083910a7e45041d48eff005608b416382c3044606dc02f85ec804f0bcc01c800100220ccc2f08391036a3c1413c8277040613341118f590752120403c85010a560324348865d0cd20bb423485010a8e009c3bc810d0626097a064c651062a0322039c5b703f6495a00ac015048a0c5a027c24d0cea19fc027808b058e0d8402f8632809f0e440ec8eff211e08640b880c3069a0d8410289a2802300441bf82f30072093402785dd0bae1a2c312867d056644fa027c2f3007200440a6807900e60c9434686810132013c08585b7074a07aa085c2f300720004079918b06fe0934113826f0c0618ca027c2f30072053403c819505e600e40a6810708be04a42a4877b0f061b6c397918b0a520bcc227810b128e10cc042818d1ba6375c6ec804f1ba104a61798039029a19bc1798039231614a40a6837f049a042c05b812901e6037411380c70c06000c137863281e737540798d9a825310cc0838dd314d9042e1bf81cb1ab204a4045407385e600e4008814d00f2061c03982f3007200440c3918b049a02740a6866f0215061e1bf8b7c8217140422e40738a0206546e7401185e600e412683910022175c34586250cfa08d486c401185e600e41268073013201e408582f300720e4425e8011030e1a34902855f041e12240cac4e709da25320c3c4bd030e390c86290a8802312f47a38391036a0044223902303b207742af85c505861454009843f046e1a34123848882170264179803900e619bc126810b032a1a3422e8e5d0e1e078c93d419585e600e4039866f049a061c387901f0a0206f2085c0790a5619bc2a287790dbe0bcc01c810b0d1a39740f1810705460652085c0790a5619bc2a287790dbe0bcc01c8501020e11a40ca81bd091d01ce17980390a7e1dcc1c89141044a042c0398f47204600042af809905e600e41c8853f03ba1dcc039906900263bfc161824d036a08dc3468247091225641728da8846f0bcc7218c8d10c21204185823704a608ec6d0425384a6095c73642258bba175c312822521b1042e1798039072214fc0ee83a9049a042c346809908d23b4c2a48db31d0e1de431786df1d220654146917f191a014414b410b81320bcc01c853f0ee60e440ee83a9049a11a476985490ef21b7c0ca827d051a323408586ed063e436433f8f6508750a3624084d11b663a3c2018e7484fb18a48d4848e84df0e440da80db01ba0b1415e4261872248640ec41878722) (ReplayFast.packedGroup 6 0x139c29584690086002455586a3167d0106004804100e201e48cb83bf070602e4952839f0b7a1c9a038c06b08ea139c2958469008611a40048aab01622cfa035c01d0a5201ac8cc8165232e0efc27e924b0692072405e925d00f6060a035c07909ce14b426780091645009e16e83b2803b009c00e91911565013e07e8a96804f26dc00ec01d004e4914025c00923222a82013c01d004e02e43f291f6804f00740258079004e49141c4852f02ca002426b8469006a4aa432e82e509fa008c52691a70189009e00487e5004d012e004852b09ce4adc3bc86df23ee009c1c4854b008f0b8c54f4027a3ee460c555401d808e007401389c8808f007402380b906d614b44c583b2808f0e141c489a48067263401989b0803b0efc296801d0a8a1de477d800922ba269a019c2d9137900a62e192b6804f263c67b899a803b139c03c401589ce010a004c2f3001202e40138033002200a42958181003a011c2a292b709d6012c7858d7103e6029c00a8a28809713ac51a40478f061cbc0ea8a1a803b0bcc00480b9004e2a4c01980290302004400e84e509d6139c02380e101c619745149177146d011e51686e312f5007629585450ef21e0c36f872f003a075407589768067009c1798009017227e41798009004e02e44f78a93017600a2013c06b05e6002401481811e9e3bdc39281d5004d00560ea870b03b50026008800901c213fc32b83350272005405f80fb034a164408881728013005401980090fd61e0c397804a8013005400489ec806700540048011006627bc5168047009e28bc29581c1212e28aa027c009002a004401989ef0a5a013c0e08a2a808f004419a813106fe03ec2f08071230207045158529039602dc05e83171dea19045178233250d00260138093002200cc19a807300f201ac048918b00fa1394004915b0c82011c8be40938066004419a807300f201ac098837f01f617840388027012214a40e580b7062e1904004915a812314c403e84e703822d7203ec36d05c63f9a027c4fd066a3bd4098837f009d01ce019806b004e004409881bb0e4a3bdc774814f057d009e013838f16a101c6101923e809f462c29490b303960d4c1ad80b7017a05847ef81a6806700cc027806ba59215c4561404fa32200cc96485711391012e171811911a500ce0258033002a46444bd84f112f1012e00a82ab006700544ba8033009314b48c94033802a27b2018c2e505c62602015d1911361009e2348216802b0e440088015212e45bc0988f0d0a0e3bfc7fb8335252a19fc0d540158722004419a8015004e00c40d2815f0056023c04b808b050e33b416481d304ba194418f402b8022005401880270722465c19a802b009100c60928135006500ae17980110722465c03c80e1004e005419a86410caa19f488f802b00620494019c18f041900c617980110722465c03c8335002a009c07086410cfa195488f802b0ca201940d286ed02be092a015c04b20aa00ac7358e8f1c82093c066402b89d600c2013c01500220e440ce819703b2077406d80dd0a22009c047802b0419009e008819d066a0c3433f831e802b00441c88335036a005401381ab035204d404b8287053a459a013c01500220cd40138331009e064c6768032809f0874106403386620cd41c8815f0326022c068804f1dfd009e0088015066a009a00ac01107220cd42968015035606a4092813502c6022c06f401589ca15143bc80150dbe00cc3448e431d4632347a38480806711a40198cc5137e274417283ce8063139c01840278cae19541c881b50cfa009c13c80030191013e0e985111d99012618f8049008f083c85d814b0d2100ce55780ad136500563bc86df002a293a018c9cd1e462b1a015c2d3022500568c189848023001400888fd2592251a002c01f000a0df417980390022050c14284ed0056005408c8152805700141798039003e0a142768143082e004450d8031144d00562988545041626c2002c015003e00ac0828004805705ec29689690382248a00ac02b000a00544a484eb129d00560158011002a325c2928033120e23cc4b3853103f100ce297894904021de414188e8802b00140158169129100161798011002a14b4015804f192e120c01980470009013e1798011002a14b4015804f008e25b44af896f02aa249a023c94f036215143bb8ef7071e3e4460b872307f214f200ac02b0022013c4a985310a8a1de477d8015036212c44a3837124ae456c3368046809f23dc483882b11fd00ce0fe88f7120e23fc470811f075d00164af87ff11e60e1c002402b805613cc27a8033192e2d52019c033005613d402780e91365013e00884f5143900ce01584f5168d00ae01981b10a6200ac1c383710a8a054c3bc87831df619b4397925722b6011c0dd8ab8808f15f420e8f910b5218d42f1826a80572d4401985310a8a1de477d87771dee06c41c7822b1f22305c29e85a902a200ac64b8aad110e2d2c1bc928704d20162015c2f31df61b7c55689b10056331414791ee806700cc0088a26806700444f6852f0a8a1e0c39782d90022286a018c52f0a8a1de477d86df00220e241d7841d24ae456c7c885a90bc618d44ba878b03ed00ae2d48efb20d618d477d837b23de41ac336871d0afa178c067401d92fe460c4fc4019803e252a00ac387128d0046179803900220054015817b036a)) (q (ReplayFast.packedGroup 6 0x2c00889390072002c003804f00c2050c23482411235018601c804f06d6002c4a5846d118a0f3c8f1877905ca182c77d890b01461a7a027c00b128d010e0458a5700c100e64a9800b801600e4056804f000e003415a8015008601dc04e846d08de28ca04ec52b000e0a042a3877914163bec05d925705ca17bc21789de80ef013c00a8007001a0ad450f802908da288402e84ff05ca4abc2f089de809f001c00682b5143500e60058007001a0ad4513400b815a15c40d8801508d203543f581cf0eee002c2078b6280173cfc29587110976055a003c00b000e00e405c804f013a14bc05383290712106c39386df19ce05f427a899c809f013c053800b007202e4035c6c90835013e035800b000e00e405c8afd06520a143f5804f254101ae0058039017214ac276806b014e0ca41c4817c807f00fc15c8661051201da01fc259007d01ae005801f000e00e405c8afd06d60ca42348c1b0ef21e0c38a872f11b60cec19f804f01820c0c88b400b800e002c4958015850a0032005c039017201ac00a800b0fd5005604e801500d600e405c80a7071202fc0038039017213fc234805d094a4aba053c00715c902760038af0802b01ac01c80070172027406281ed002901ae003806b016224aa035c00700d62baa00ac469002a2bda04ec007007202e4588806f134901ae01c80290171001e07e8006802f190400b40278fca339a003c03901720dd4003806b050a013c01380a716ed01ae01c80b906ea001c29584ed0a9a01ac3bb87790efa22f42048f3f1df61b2c3a484690d3a1a7c5bb86450c92021c05383d108b649a4080903f0c220322003c953007202e40038375004d001e01c80b9001a0a14014852b0086001c20b83750186272445e8b85035e13fc29284090fd61de477d815d0d3a1a7c23986450c921c1c2f28b770bf60274064c79d0c2a096a003c03901720dd4061800700f214ac01380c793924a445bf81b9037d030e01c80b906ea030c058802712bd030e01c80b9018602b44b6915d0fae1cbc4af81d51dda249a061c0390172001c03c852b00522e642368b85070a03e2013c52d070a009a01cc039019227f201cc0c90186031c01c80cb01fa241c50c8ce70dbe1de4066c273146d032e07e897e818f03f40068285019228c411f82dd1f3a11bc51b40c381fa03240618907018e27e416b80a7146d030e064800d050a032c52180c3147a28c4236823f05ba3e72065c00d050a032495b87830e5e3e8c518402b8a6200aa064c57104122bc2063ceed003d03160c08029133d030e0f7800c802b14ac00a40bf80b61faa058cf5b001902be364833a815b3bb4006400782f6001c00640aba26e2d42053c08709ea040a03ec37305e607cc38b92b500f90276275829081270dac19382e5073102467f49127038902060b087d1005901f6370914e80e713b447440719ed2449403d81d880df139c23a816e80d70ca41c2817c80171ddc3ec800b08d6257c03588f280171e0c397877906ea24b4473800b126d01ae1c2805b86e61de47b18782809f4a940e6404385160032002c175000900e61798038803f05d400f4025882e0092020c46d231a481a019cdf3052a37b2018c52f00650036018800d0fd61ddc77b8b51245e286a018c7eb0eee3bdc018800d226e27b2019c38900b500c6234800d0a5a0b8c1b681191f3500ae3ee86e90ef215140f8853c803b1de477d915d136d003600e803100f214fc0b29007001a00cc234865d006a00ac5564033806600c403c801d08d20034020852d009e265a020c033006201e400e800d23220102019c01d006201e40b281b50a4a11dc29f801b0bfa10443d54031808600c4019801d09fe2ab4035846d156101ae1e792af05ca17845274043806600c4234852b0482081a018cab9006200740199035038e029c1b4852b001211a4021806b05c6151c7cd87790f060d043848efb0e5e0a6419d82fd250d01ae8ed8b7e8087476c59f4033803a0844018c4690066010c018852b009e0024035815b156101ae0a28aa4809f00245658aab0292151a018c469006214ac2a387830e5e1df43a487791df61b7c3bb81af009e007429284170906002427f8189198a3c4405380a9015647bc34e815d0bde15f423990010e220ed42f285fb0f3a1e8c3d9806b022e4894322806f11922ab2037c8631592099c06984eb1f12102a035caab1542193431a80348063013c4cb8469003a263c27f83cf255e1784018404f88d2010e021852b231e09044d840438a56463c4de40338a56151c3c1872f006501064cb91db13a500f6106812703490076021801d007a01042348241009d010e00e80b9007a2b3c588837505ae14b423481e11709010657b8cf715790076234803d003a00dc004804106ea0e8c3bc8efb0d3e2d742fc8ab280832a9c8ed8b3a807b0104035806f008601e400e9199232e0d248378509080202e4297803d0cba098c354404388d2139c02180b880df01ac02083bf00f2139c03784e709a501be29784690a821de43c18efb0e5e002403780811f3e2a82037c00907120eb454f406b803a14a401b806b2332465c9258349039202f4037807b02ca060c0f4406b803a010403c84e7006e134c05c40438a5e010a01bd259006e057c1228096806f0e4410681dd024600dc2888254808301ac0208071077e06b2038c06b00f2) (ReplayFast.packedGroup 6 0x2c03c829f054200ec0b0920309fa10948c483810742009403a81a9066e0c94776801f9b8a007c002402782ce01ec901401f86760bfc00f4025825e048c029401f8002281c51d823d149100760008a7280170004002800b003a00dc51280010016001400e8143042a2ada00ec001003a2d8400091db156d007600082b5144a00040d8853716c22db42078463226e035437486eb19e21c1c35f84b908ad006e15b87ca8033000404f401580022c82005c00115de00040058005002214d455b80d703a100460008b6c80173bb4000800b16d900360008ab6801708f45b0400980022892003c00115dd00165a78001801a0014000800b000e0024126828100220e440da837d2006181403282cf237e17bc00a852b08d2151c8f28778801b003400280010016001c004824d06322d22006c0050002002c0038009049a0a040088391036a0df4801860500ca0b3c8df85ef002a14ac23485470ef23bec92b80010022005429580050016001c004824d139201045a4400b8002004400a852b0012001c1be800b001a006485587dd0e4e1de450d920f17ee4adc8af82e509ca288432e80e313bd0066006800512e9003600080090022001c002800b002a0a2c1be82f300563bec85589b10176456c92b82e50c8217bc5f2898480170b845134001800200340058019003a068454f401980160dec0d7800d00020a2c1428019071202ec172801b258a13b42a68045083a01643bb87790bc6198432f81e71df609b4835401b8002006a00ec0010095006e234838906f606bc29591e3006a151c2d4865f0eee1de43c181e71df61cbc83591ef119215f42f180628033000458c400d80022c8a005c005134e0006005800d004a0064000801b00f2007429282830fbd007600d8285248a009c8c88920803713ac27687eb06e61de43c192250e5e17544aa400180320094006800b09ca00141ba801d00f2000400f84f309ea273429284770fd615c43bc801b12f1007e000852f09ca001447584f108de23bc2a385710a4a11dc3bc88e100373bec0da853f0d3a3dfc32084110922006a00ec00500e50066012800d003a056c00c401d803e0072012c00d0016009408482852322367a012c005057623ca006c025005200bc00a852b000e0034140860700620e242ab87e300b61aa430585470cba0c1c22f8441211a17842eb85dd0cfa046c913805506920aa41b0821280630034003800b002a13ac14084e5006614942b88031145100ce1148014805f009401481ed004a00a40ad8b48805300a4012800b002a13ac003800d05021394017852516ee4b2451b803187221fac3bc86df1df60574117847b08f20f0c1e0808b03a500be005801509ce2d9a014c025002a14ac00280c7002a14ac02084690a8e0c0402d40258016005427584e5005200144df8469004900a600a84eb000a2742012c05d255e0b942f08986803b0014474400b8016007401280290a5e15143bc86df19ce48940ef89468053002c012852f003a00141ba85450f061cbc4d88005007e1752012c00b003a00cc014828500f200940bd847709f20fd4292815d07ba1c9c01789268053158c4a9401d803a00545fb87790dbe453c77d922505ea41ac32082f909fe39ac720833700f9007601980150a5600141ba85450ef21e0c77d872f13621a741c48031083a024c32084ff064a19744c285e10d21005e09b803c8017002c29785450ef21e0c36f872f002e47dc91288c91695005e002800b0a5e00742a2400b8052005c0058014802f005c2968038805300144ea811d00520054479403f865223a201cc285002a15143bc86df19ce47dc8c98920806700144de40178ac6005a012c00513920124561401780de25b2005c005137a01bc5b34005802e002c002801f000e050c0128033007213d42348241154500e601280330016007c0038143002e001402383ae8067002c00b8005163100960058017000a2c8a00bc00b003e001c0128329007200cc01f80170a5e0e2420d87250e4e1cb43ec8efb0ea2457c32e817d22b61534272864100f245ac23b816b00ae1f0a00bc0070016007c019803f0072050c01281b3008601e429f84f900023dfc01784110e4e028477d807f002e456a021c54d0f061cbc0174033804a002c03580070016007c0a18033004a0ca44fc82e306761cb43a880cc8073001c005801f028600940358329023a00e4567403f81b6295a01cc2e3015d00be002802e8067002c012832906d646c439687510a622172012cb510016007c294800706ea009427284ed09ea01e402784770fd615c43bc8efb0d3a190495884a914520f0c095853f008605fa012c0070016007c1ba8b510a5e14a40ba81b30a8a1de477d869d0c82013c000802508d200cc03c84f908ee3bf429f92b1027a04ac0268f7f0242022c214881e8067002c5a88007003e050c027837500b214bc2a287791df61a7423486450c921df43a48005155a17cc0198231168e02cc4438087007100ce234801f02ea44a404c803314ea20b404383d1007300fc20640338656021401c402580162d44003801f0286013c1ba80590a5e15143bc8efb0d3a1904324877b0db614a40028175004a018403c84f908ee3bf42348e87256204543148631190a10cc0c28e931d1e00cc157832080c3002c1848b50809f04745a5403983ea36fc3468dc08017))) (q (q (ReplayFast.packedGroup 5 0x9c4111805e806310cc21b8e710e1e15e41408031054e0974726403f805a399a013c01901ee018c0138337007d009e0008026807f020c2f08279099a00fc73b80591d0100fe02e803f1ce1015e003846b0021014602b8e811d1e014473b405780ae016c0328e7080af39fc02b8e74807f100c01f406587fe00fa031c089007d0186277803e80bb0fdc01f405b87e600fa02cc3eb007d015e1f4803e80a30f9c01f4043a45e02aa019cf65006500c62d38030807b00240288038805300a401c4037807a010c12480368043008425a84b31c6501567178021096e3b22029c087007d00ee233803e80673f7482582c8805b0f4401f40278066009c0164035806a0cb4195803a806b00cc194803480a3013c1c38238809f006400a4031a04e090c3cd402f806200ec1b7802e80630dac1b98030808f011c01d404d800a0b8c006404b87220e040ff810f00d100a61948014804f009c014400f8bc6003a000c0011e9901260009234808b000444d404380022492020c00116c100fe0008b58807b00044a1403b80022cb201cc00112a100de0008916806b00045354033800229e2018c001138d00be00089ae805b0004547402980022622013c3891b9900960008b64803f00044dd401b800a0004005807909fa007c00d9199232e0efc856924b069200940168529039202f492e8027064a1974014402d803e002c03c801b232e0d248cc84fd20de14240f2401b803e002c03c84fd006204cc2f381c7206a33f400d834b00a202dc017808102c201d40168671240500c6000803113ee292450b8a4105c6192c9464031800242d4000803080370004320801b0d422b0200dc3710c8200cc00d869c806700044fb91db147500c600d91371dee1c941d68aa922ba2b32017d259034637dc05b8160805b149c0998477206a13ec09d841f05f606940b380bc80570004560925f16590096000829a803f002c03c801f05020a84776838109fa009433380951e4e0a9c05a86770002002c03c816105f606a4016847107be02340338f4d00563eac72a402b80020a8c5ba4025801601e4776838109fa009401581230322066c21281c90436009c052402b85420e041d081c306361092012c00b00f2007c150838109fa0bec01280b501ce070c212818f1e4e18bc80f402589fa0584016920303520f641ef401f8002002c03c80250cba007c8cb838300560c9419b8dc500520012015c00b00f2009400f8095232e0d548cc924b070213f492e842680530dc41cd87250fb244cc008401f801601e401282a11dda13f4072803b0cee0004005807902c20bec0d4802d011a3d3400f4025801601e414f80e50002) (ReplayFast.packedGroup 4 0x1e4008806d0c16015c1c8801d02860a045fc8471009618ca00ec0050032006c01c800906e201241ce87250fb201e402b87290db60134083801d029e008200bc21b002d000e00181211121000e23b8003190a3dfc10f92b2801305d4004400b809e002c0028011004a18e401c40278032009a010c0290d1a19dc01040299d7e00a4716402180420152014c4b509863b0433a8ec4804f006c19c80270a523bb404880130036395471c8035006e00aa013c01308e200ec72d401d80c2014c0c5400d80823df4006401787222fe4140838100963c9a004c0290009001e00280190036007c003804f00120994021400b8032006c00c8017003d001e00382dd0009001e0058006802f005492280248017002c009c00505ca0072005c00b077e0e4407d80131dfe076417b85110a0e057c7a8804d05ee03ec2f080ed1eaa0f84314861914c6063c028809b078d004e19b85e1077e01e4005839101b6013414080ed0066025c00b861d02960f2c028400b877e00641c88079001613fc0388027005a000401f81990cf6067c0098da3098636ba016c3bf00f2002c27f839100e2009c00c85e1066e00fc01d802d1d0236bc73e8197033a023c23881d903ba0834711851102260d2c17780310a0e144c02c84451e4e3ed426680471d060bf471e40598c0e)) (q (ReplayFast.packedGroup 3 0x6400083990e4e3bec36f800700f245dc03686610cbe0114013801f0a76460c8f7800f20d5001e001801306e2012400c80010732002c0038027003d001e39386df0a760a0c292804080070014001801f0092001c01c8431009d001e001801f000a012426b8019005e001c1cf81590a36278439287270fb2015c36f8cc5015230ac2be81af0562005417c827f068d000e0028019003600f4008800b003a11dc27c853f000a006400d803900120dc4024839d0e4e1d3439287d90a4e06cc2f080570a7209d48af860b0cba008c26c80170006003200bd0ed002d00760028019003600e4004837100920e7439287d90bc2) (ReplayFast.packedGroup 0 0x50022000c00983710092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27918 : (runProg 6 (evenMask 217) (s27918,get4 s27918 0) p27918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h8 h16 h27 h39 h46 h62 h72 h80 h88 h91 h100 h103 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s27918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z5225 u100 100),Z922,Z922⟩,⟨Z1833,Z6092,Z1833,Z1833⟩,⟨Z2770,(R (R Z7076 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z130 65),(R Z4450 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R (R Z5377 u100 100) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),Z6288,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7455 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4927 u100 100),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1327,(R Z5544 u100 100),Z1327,Z1327⟩,⟨(R (R Z2290 u100 100) u112 112),Z6440,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3503⟩,⟨⟨Z575,Z5073,Z575,Z575⟩,⟨(R u93 Z1534 93),(R Z5732 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),Z6644,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4250 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,(R (R Z5251 u27 27) u91 91),Z968,Z968⟩,⟨(R Z1945 u46 46),Z6132,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7297 u16 16) u80 80),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4511 u27 27) u91 91) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,(R Z5432 u96 96),Z1138,Z1138⟩,⟨Z2180,(R (R Z6318 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7486 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z483,Z4959,Z483,Z483⟩,⟨Z1358,(R (R (R Z5593 u27 27) u91 91) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z6484 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3596⟩,⟨⟨(R Z612 u80 80),Z5109,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5874,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z5293 u112 112),Z997,Z997⟩,⟨Z1973,(R (R Z6176 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2946,(R (R Z7404 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z293,(R (R Z4552 u96 96) u127 127),Z293,Z293⟩,⟨Z1172,(R (R Z5459 u96 96) u112 112),Z1172,Z1172⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨Z3337,(R Z7636 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z505,Z4985,Z505,Z505⟩,⟨(R u29 Z1474 29),(R Z5637 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6542,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3644⟩,⟨⟨Z714,(R Z5139 u96 96),Z714,Z714⟩,⟨Z1755,(R Z5984 u88 88),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6799,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4352 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5334,Z1023,Z1023⟩,⟨(R u39 Z2032 39),(R (R Z6236 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3016,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4904,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u8 Z1213 8),Z5515,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2240,Z6396,Z2240,Z2240⟩,⟨Z3454,Z7776,Z3454,Z3454⟩⟩,⟨⟨Z542,(R Z5012 u100 100),Z542,Z542⟩,⟨(R u93 Z1496 93),(R (R (R Z5675 u27 27) u91 91) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨Z776,(R Z5197 u96 96),Z776,Z776⟩,⟨(R Z1815 u100 100),Z6036,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4146 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,(R Z5234 u127 127),Z927,Z927⟩,⟨Z1838,Z6106,Z1838,Z1838⟩,⟨(R Z2785 u126 126),Z7182,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z160 8),(R (R (R Z4470 u27 27) u91 91) u96 96),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1083 93),(R Z5398 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,(R (R Z6298 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7462 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4937,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5553,Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R Z6454 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3528⟩,⟨⟨Z585,(R Z5083 u112 112),Z585,Z585⟩,⟨(R u29 Z1557 29),(R (R Z5742 u96 96) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4266 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z984 u91 91),(R (R Z5258 u96 96) u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1951,Z6140,Z1951,Z1951⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7301 u16 16) u80 80),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4519 u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1144 u88 88),(R Z5438 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2185,(R (R Z6324 u16 16) u80 80),Z2185,Z2185⟩,⟨(R (R Z3234 u61 61) u64 64),Z7497,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4966,Z491,Z491⟩,⟨Z1425,(R Z5601 u96 96),Z1425,Z1425⟩,⟨(R u109 Z2364 109),Z6504,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3616⟩,⟨⟨(R Z616 u80 80),(R Z5116 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5914,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4324 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R (R Z5306 u112 112) u127 127),Z1001,Z1001⟩,⟨(R u39 Z1983 39),Z6192,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u62 Z2964 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4564 u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1195 u88 88),(R (R Z5472 u100 100) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,Z6358,Z2212,Z2212⟩,⟨Z3359,(R Z7658 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z509,(R (R (R Z4992 u27 27) u91 91) u100 100),Z509,Z509⟩,⟨(R u93 Z1484 93),(R (R (R Z5654 u27 27) u91 91) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6552,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R Z721 u80 80),(R (R Z5147 u96 96) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1761 u100 100),Z5992,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2628,Z6812,Z2628,Z2628⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4386,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1030,(R Z5342 u100 100),Z1030,Z1030⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6248 u88 88),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7436 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4909 u27 27) u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1278 u27 27),(R (R Z5523 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,Z3462⟩,⟨⟨Z551,Z5023,Z551,Z551⟩,⟨Z1500,(R (R (R Z5693 u27 27) u91 91) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z6604,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3726⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5202,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z6048,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4190,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z5238,Z933,Z933⟩,⟨(R u109 Z1905 109),Z6116,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2803 39),(R (R Z7193 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4476 u27 27) u91 91) u100 100),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,(R (R Z5419 u27 27) u91 91),Z1107,Z1107⟩,⟨(R Z2159 u46 46),(R (R Z6306 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3102 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4943,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z5571 u127 127),Z1348,Z1348⟩,⟨(R u109 Z2318 109),(R Z6462 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3555⟩,⟨⟨Z594,(R Z5092 u100 100),Z594,Z594⟩,⟨(R u93 Z1593 93),(R Z5768 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4276 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5267 u96 96) u127 127),Z989,Z989⟩,⟨Z1962,Z6148,Z1962,Z1962⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7336 u88 88),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4530 u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1148,(R (R Z5445 u27 27) u91 91),Z1148,Z1148⟩,⟨Z2189,(R (R Z6332 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩,⟨⟨Z497,Z4970,Z497,Z497⟩,⟨Z1453,(R Z5608 u100 100),Z1453,Z1453⟩,⟨(R u45 Z2386 45),Z6518,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5127 u27 27) u91 91) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4331 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R Z5316 u96 96),Z1005,Z1005⟩,⟨(R u39 Z1993 39),Z6204,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2976 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4603 u112 112),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1199 u88 88),(R Z5494 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨Z3417,(R Z7671 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z513,(R (R (R Z4997 u27 27) u91 91) u112 112),Z513,Z513⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5662 u27 27) u91 91) u96 96) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),Z6570,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3677⟩,⟨⟨(R Z747 u16 16),(R (R Z5156 u100 100) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u39 Z1770 39),Z6000,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2652 u60 60),Z6841,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4426 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),(R (R Z5357 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z6260,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112)⟩,⟨(R u124 Z3082 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u8 Z359 8),Z4915,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1304 u91 91),(R (R (R Z5531 u27 27) u91 91) u127 127),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,Z3488⟩,⟨⟨(R Z562 u91 91),Z5057,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5710 u96 96) u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2521 113),Z6614,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5212 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6064,Z1825,Z1825⟩,⟨(R u62 Z2742 62),(R Z6971 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R Z4083 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4207 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u27 27),(R Z5246 u127 127),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1936,(R Z6124 u88 88),Z1936,Z1936⟩,⟨(R u120 Z2817 120),(R (R Z7197 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4491 u27 27) u91 91),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1116,Z5425,Z1116,Z1116⟩,⟨Z2176,(R (R Z6312 u16 16) u80 80),Z2176,Z2176⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z471,(R Z4951 u127 127),Z471,Z471⟩,⟨Z1354,(R (R (R Z5587 u27 27) u91 91) u96 96),Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R Z6472 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3581⟩,⟨⟨Z601,(R (R Z5103 u27 27) u91 91),Z601,Z601⟩,⟨(R Z1627 u16 16),(R Z5801 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4294 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z5278,Z993,Z993⟩,⟨Z1967,Z6164,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R (R Z4535 u96 96) u112 112),Z283,Z283⟩,⟨Z1154,(R (R (R Z5453 u27 27) u91 91) u127 127),Z1154,Z1154⟩,⟨Z2203,(R (R Z6340 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3328,Z7582,Z3328,Z3328⟩⟩,⟨⟨Z501,(R (R Z4979 u27 27) u91 91),Z501,Z501⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z5616 u100 100) u127 127),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6534,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3637⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5132 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1733,Z5974,Z1733,Z1733⟩,⟨(R u113 Z2604 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3850⟩⟩,⟨⟨⟨Z88,Z4345,Z88,Z88⟩,⟨Z1009,(R (R Z5328 u27 27) u91 91),Z1009,Z1009⟩,⟨(R u39 Z2001 39),Z6220,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2992,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u39 Z320 39),(R Z4655 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1206,(R Z5510 u96 96),Z1206,Z1206⟩,⟨Z2236,Z6380,Z2236,Z2236⟩,⟨Z3430,Z7735,Z3430,Z3430⟩⟩,⟨⟨(R Z535 u27 27),(R Z5005 u96 96),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5667 u27 27) u91 91) u100 100) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2500 49),Z6578,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3684⟩,⟨⟨(R Z771 u80 80),(R Z5182 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1811,Z6016,Z1811,Z1811⟩,⟨(R u120 Z2661 120),Z6866,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4435,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),(R (R Z5368 u96 96) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2115 109),Z6276,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3087 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u8 Z366 8),Z4923,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1317,(R Z5536 u96 96),Z1317,Z1317⟩,⟨(R u124 Z2271 124),Z6428,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3495⟩,⟨⟨Z568,(R Z5063 u100 100),Z568,Z568⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5718 u96 96),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2525 49),Z6630,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3759⟩,⟨⟨Z906,(R Z5221 u127 127),Z906,Z906⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,⟨(R u62 Z2754 62),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4142 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,Z5228,Z923,Z923⟩,⟨Z1834,Z6096,Z1834,Z1834⟩,⟨(R u120 Z2772 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z141,(R Z4451 u112 112),Z141,Z141⟩,⟨(R u93 Z1076 93),(R (R Z5381 u100 100) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R (R Z6293 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3092 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4928,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1328,(R Z5545 u100 100),Z1328,Z1328⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3505⟩,⟨⟨Z579,Z5074,Z579,Z579⟩,⟨Z1553,(R (R Z5733 u96 96) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6648,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4254,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5252 u27 27) u91 91),Z969,Z969⟩,⟨(R Z1946 u46 46),Z6134,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2869 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4512 u27 27) u91 91) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5433 u100 100),Z1140,Z1140⟩,⟨Z2182,(R (R Z6320 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3228,(R Z7489 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z486,Z4960,Z486,Z486⟩,⟨Z1359,(R (R (R Z5597 u27 27) u91 91) u127 127),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z6496,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3613⟩,⟨⟨(R Z613 u80 80),(R Z5110 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5886,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4319,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R Z5297 u127 127),Z998,Z998⟩,⟨Z1974,Z6180,Z1974,Z1974⟩,⟨(R u62 Z2952 62),(R (R Z7405 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4554 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1186,(R (R Z5463 u96 96) u127 127),Z1186,Z1186⟩,⟨Z2209,Z6352,Z2209,Z2209⟩,⟨Z3339,(R Z7637 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z506,(R Z4986 u112 112),Z506,Z506⟩,⟨(R u29 Z1475 29),(R Z5638 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6544,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3647⟩,⟨⟨(R Z718 u80 80),(R Z5141 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1756,Z5986,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z6800,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4365 u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1024,(R Z5335 u112 112),Z1024,Z1024⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6238,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4905,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u8 Z1215 8),(R Z5520 u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2241,(R Z6402 u88 88),Z2241,Z2241⟩,⟨Z3456,Z7801,Z3456,Z3456⟩⟩,⟨⟨Z543,(R Z5014 u100 100),Z543,Z543⟩,⟨(R u93 Z1497 93),(R (R (R Z5679 u27 27) u91 91) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z6592,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5198 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z6040,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4148 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R (R Z5235 u27 27) u91 91),Z930,Z930⟩,⟨Z1840,Z6108,Z1840,Z1840⟩,⟨Z2787,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z165,(R (R (R Z4471 u27 27) u91 91) u96 96),Z165,Z165⟩,⟨Z1095,(R Z5402 u127 127),Z1095,Z1095⟩,⟨Z2152,(R (R Z6300 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7465 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4940 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R Z5554 u112 112),Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R Z6456 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3531⟩,⟨⟨(R Z590 u16 16),Z5088,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5754 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4268 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z5259 u96 96),Z985,Z985⟩,⟨Z1954,Z6142,Z1954,Z1954⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z7305 u16 16) u80 80),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4526 u96 96),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1145 u88 88),(R Z5442 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2186,(R (R Z6326 u16 16) u80 80),Z2186,Z2186⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7501 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z492,(R (R Z4967 u27 27) u91 91),Z492,Z492⟩,⟨Z1427,(R Z5602 u96 96),Z1427,Z1427⟩,⟨(R u45 Z2383 45),Z6508,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3617⟩,⟨⟨(R Z617 u80 80),(R Z5117 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5938,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4326 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z5313,Z1002,Z1002⟩,⟨(R u39 Z1984 39),Z6194,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2965 62),(R (R Z7413 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z298,(R Z4567 u100 100),Z298,Z298⟩,⟨(R Z1196 u88 88),(R Z5480 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2217,Z6360,Z2217,Z2217⟩,⟨Z3395,(R Z7660 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z510,(R (R Z4993 u27 27) u91 91),Z510,Z510⟩,⟨(R u93 Z1485 93),(R (R (R Z5656 u27 27) u91 91) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6556,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3671⟩,⟨⟨Z722,(R Z5148 u100 100),Z722,Z722⟩,⟨(R Z1762 u100 100),Z5994,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6822 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4421 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,(R Z5347 u112 112),Z1031,Z1031⟩,⟨(R u8 Z2043 8),Z6252,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7437 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4911 u100 100),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1286 93),(R (R Z5525 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z6412,Z2247,Z2247⟩,Z3464⟩,⟨⟨Z556,(R Z5028 u127 127),Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R (R Z5697 u27 27) u91 91) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z6606,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R Z6947 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5240,Z934,Z934⟩,⟨(R u109 Z1906 109),Z6118,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2804 39),(R (R Z7194 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4477 u27 27) u91 91),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1108,(R Z5420 u96 96),Z1108,Z1108⟩,⟨Z2164,(R (R Z6308 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7470 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z455,Z4945,Z455,Z455⟩,⟨Z1350,(R Z5572 u112 112),Z1350,Z1350⟩,⟨(R u109 Z2319 109),(R Z6464 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3559⟩,⟨⟨Z595,Z5093,Z595,Z595⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5773 u100 100) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4278,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5268 u100 100),Z990,Z990⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7341 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z267,(R Z4531 u96 96),Z267,Z267⟩,⟨Z1149,(R (R Z5447 u27 27) u91 91),Z1149,Z1149⟩,⟨Z2197,(R (R Z6334 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3324,(R Z7567 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z498,Z4972,Z498,Z498⟩,⟨(R u124 Z1454 124),(R Z5610 u100 100),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6520,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3632⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5128 u27 27) u91 91) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5964,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R Z5317 u100 100),Z1006,Z1006⟩,⟨(R u39 Z1994 39),Z6208,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 Z2986 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4604 u112 112),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1200,(R Z5498 u127 127),Z1200,Z1200⟩,⟨Z2230,Z6368,Z2230,Z2230⟩,⟨Z3424,Z7712,Z3424,Z3424⟩⟩,⟨⟨Z519,(R (R (R Z5001 u27 27) u91 91) u127 127),Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R (R Z5663 u27 27) u91 91) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),Z6572,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3679⟩,⟨⟨(R Z748 u16 16),(R Z5164 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u39 Z1782 39),Z6004,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6849,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4427 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5358 u27 27) u91 91) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7445 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4920 u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1307,(R (R Z5532 u96 96) u100 100),Z1307,Z1307⟩,⟨Z2255,Z6420,Z2255,Z2255⟩,Z3489⟩,⟨⟨(R Z564 u91 91),Z5060,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1506 29),(R (R Z5711 u96 96) u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,Z6616,Z2522,Z2522⟩,Z3738⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨Z1826,Z6068,Z1826,Z1826⟩,⟨(R u62 Z2743 62),(R Z6975 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4211 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R (R (R Z5247 u27 27) u91 91) u96 96),Z959,Z959⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R u120 Z2820 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z4493 u27 27) u91 91) u112 112),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1117,(R Z5426 u112 112),Z1117,Z1117⟩,⟨Z2177,(R (R Z6313 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4954 u27 27) u91 91),Z472,Z472⟩,⟨Z1355,(R (R (R Z5588 u27 27) u91 91) u100 100),Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R Z6476 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3582⟩,⟨⟨Z605,(R Z5104 u96 96),Z605,Z605⟩,⟨(R Z1628 u64 64),(R (R Z5810 u112 112) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),Z6724,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4309 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,(R Z5280 u112 112),Z994,Z994⟩,⟨Z1969,Z6172,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z290,(R (R Z4536 u96 96) u112 112),Z290,Z290⟩,⟨Z1155,(R Z5455 u96 96),Z1155,Z1155⟩,⟨Z2204,(R (R Z6341 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3331,Z7605,Z3331,Z3331⟩⟩,⟨⟨Z502,(R Z4980 u96 96),Z502,Z502⟩,⟨(R u29 Z1468 29),Z5618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6536,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3639⟩,⟨⟨Z671,(R (R (R Z5133 u27 27) u91 91) u112 112),Z671,Z671⟩,⟨Z1735,Z5976,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6793,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4347,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,(R Z5329 u96 96),Z1017,Z1017⟩,⟨(R u39 Z2002 39),Z6224,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2997 u126 126),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z340,(R Z4656 u112 112),Z340,Z340⟩,⟨(R u8 Z1207 8),(R Z5511 u100 100),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2237,Z6384,Z2237,Z2237⟩,⟨Z3434,Z7741,Z3434,Z3434⟩⟩,⟨⟨(R Z536 u27 27),(R Z5006 u96 96),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5671 u27 27) u91 91) u100 100) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2502 49),Z6580,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3708⟩,⟨⟨(R Z772 u80 80),Z5194,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6020,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2663 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R (R Z5372 u96 96) u127 127),Z1042,Z1042⟩,⟨(R u109 Z2116 109),Z6278,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3088 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u8 Z369 8),Z4924,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1321,(R (R Z5537 u96 96) u112 112),Z1321,Z1321⟩,⟨Z2272,Z6432,Z2272,Z2272⟩,Z3496⟩,⟨⟨Z569,Z5066,Z569,Z569⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5719 u96 96),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3760⟩,⟨⟨Z907,Z5222,Z907,Z907⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,⟨(R Z2757 u56 56),(R (R Z7073 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4102 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4143 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z5229,Z924,Z924⟩,⟨Z1835,Z6102,Z1835,Z1835⟩,⟨(R u120 Z2773 120),(R Z7111 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z158 8),(R Z4452 u112 112),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1077 93),Z5383,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2144,(R (R Z6294 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u124 Z3093 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4930,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1330,(R (R Z5550 u100 100) u127 127),Z1330,Z1330⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6450 u88 88),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3506⟩,⟨⟨Z580,(R (R Z5076 u27 27) u91 91),Z580,Z580⟩,⟨(R u29 Z1555 29),(R (R Z5737 u96 96) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6656,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4258,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,(R (R (R Z5253 u27 27) u91 91) u112 112),Z972,Z972⟩,⟨(R Z1948 u46 46),Z6136,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7299 u16 16) u80 80),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z244,(R (R Z4515 u96 96) u100 100),Z244,Z244⟩,⟨(R Z1142 u88 88),Z5434,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2183,(R (R Z6321 u16 16) u80 80),Z2183,Z2183⟩,⟨Z3229,Z7490,Z3229,Z3229⟩⟩,⟨⟨Z488,(R Z4961 u112 112),Z488,Z488⟩,⟨Z1413,(R (R Z5598 u96 96) u100 100),Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z6498,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3614⟩,⟨⟨(R Z614 u80 80),(R Z5114 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5894 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R Z5298 u112 112),Z999,Z999⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨(R u62 Z2953 62),(R (R Z7409 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4556 u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,(R Z5464 u100 100),Z1190,Z1190⟩,⟨Z2210,(R Z6354 u88 88),Z2210,Z2210⟩,⟨Z3352,(R Z7641 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z507,(R Z4990 u127 127),Z507,Z507⟩,⟨(R u29 Z1480 29),(R Z5642 u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6546,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R Z719 u80 80),(R Z5142 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1759 u100 100),Z5988,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2616 113),(R Z6806 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4373 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R Z5339 u127 127),Z1025,Z1025⟩,⟨(R u39 Z2035 39),Z6240,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3028 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4906,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u8 Z1218 8),(R (R (R Z5521 u27 27) u91 91) u96 96),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2242,(R Z6404 u88 88),Z2242,Z2242⟩,Z3458⟩,⟨⟨Z545,(R Z5015 u100 100),Z545,Z545⟩,⟨(R u93 Z1498 93),(R (R (R Z5688 u27 27) u91 91) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6594,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5199,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R (R Z6042 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2687 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4152 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,(R Z5236 u96 96),Z931,Z931⟩,⟨Z1843,(R (R Z6110 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u39 Z2801 39),(R (R Z7191 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z175,(R (R (R Z4472 u27 27) u91 91) u96 96),Z175,Z175⟩,⟨Z1099,(R Z5403 u112 112),Z1099,Z1099⟩,⟨Z2156,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2156,Z2156⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7466 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4941 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5558 u127 127),Z1344,Z1344⟩,⟨(R u109 Z2316 109),(R Z6458 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3534⟩,⟨⟨(R Z591 u16 16),(R (R Z5090 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5755 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4269 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z986 u91 91),(R Z5261 u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1956,Z6144,Z1956,Z1956⟩,⟨(R u120 Z2878 120),(R Z7332 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4527 u96 96),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1146,(R (R (R Z5443 u27 27) u91 91) u96 96),Z1146,Z1146⟩,⟨Z2187,(R (R Z6328 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3317,(R Z7505 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z495,(R Z4968 u96 96),Z495,Z495⟩,⟨Z1430,(R (R Z5603 u96 96) u112 112),Z1430,Z1430⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6512,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3618⟩,⟨⟨Z618,Z5120,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5942,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4327 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z5314,Z1003,Z1003⟩,⟨(R u39 Z1987 39),Z6196,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2970 u60 60),(R (R Z7414 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z4595,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1197 u88 88),(R Z5489 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2220,Z6362,Z2220,Z2220⟩,⟨Z3399,(R Z7667 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z511,(R (R Z4995 u27 27) u91 91),Z511,Z511⟩,⟨(R u93 Z1486 93),(R (R (R Z5657 u27 27) u91 91) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),Z6560,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3672⟩,⟨⟨Z724,(R Z5150 u100 100),Z724,Z724⟩,⟨Z1763,Z5996,Z1763,Z1763⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6823 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4422 u27 27) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,(R (R (R Z5353 u27 27) u91 91) u100 100),Z1035,Z1035⟩,⟨(R u8 Z2045 8),Z6256,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u124 Z3080 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u8 Z356 8),Z4912,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1287 93),(R (R Z5526 u27 27) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2249,Z6414,Z2249,Z2249⟩,Z3465⟩,⟨⟨(R Z559 u91 91),(R Z5041 u127 127),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5701 u27 27) u91 91) u112 112) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5210 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,(R Z6056 u88 88),Z1823,Z1823⟩,⟨Z2731,Z6952,Z2731,Z2731⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4205 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5241,Z936,Z936⟩,⟨(R Z1920 u103 103),Z6120,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2806 39),(R (R Z7195 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4487 u27 27) u91 91),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1111,(R Z5421 u100 100),Z1111,Z1111⟩,⟨Z2170,(R (R Z6309 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,Z4946,Z459,Z459⟩,⟨Z1351,(R Z5576 u127 127),Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R Z6468 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3564⟩,⟨⟨Z599,Z5096,Z599,Z599⟩,⟨Z1611,(R (R Z5778 u100 100) u127 127),Z1611,Z1611⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4288,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R Z5270 u100 100),Z991,Z991⟩,⟨Z1965,Z6154,Z1965,Z1965⟩,⟨(R u49 Z2895 49),Z7370,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z281,(R Z4532 u96 96),Z281,Z281⟩,⟨Z1152,(R (R Z5448 u27 27) u91 91),Z1152,Z1152⟩,⟨Z2198,(R (R Z6336 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3325,(R Z7571 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z499,Z4973,Z499,Z499⟩,⟨(R u124 Z1455 124),(R Z5611 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2394 45),Z6524,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5129 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,(R (R Z5970 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4335,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,Z5321,Z1007,Z1007⟩,⟨(R u39 Z1996 39),Z6212,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2987 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z4619 u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1203,(R (R Z5502 u112 112) u127 127),Z1203,Z1203⟩,⟨Z2233,Z6376,Z2233,Z2233⟩,⟨Z3427,Z7733,Z3427,Z3427⟩⟩,⟨⟨Z525,(R (R Z5002 u96 96) u100 100),Z525,Z525⟩,⟨(R u93 Z1490 93),(R (R (R Z5665 u27 27) u91 91) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z6574,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3680⟩,⟨⟨Z767,(R Z5177 u127 127),Z767,Z767⟩,⟨(R u39 Z1783 39),Z6008,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6856,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4428 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R (R Z5363 u96 96) u100 100),Z1039,Z1039⟩,⟨(R u45 Z2084 45),Z6268,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R Z7446 u16 16) u80 80),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u8 Z363 8),Z4921,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1310,(R Z5533 u96 96),Z1310,Z1310⟩,⟨Z2260,Z6424,Z2260,Z2260⟩,Z3491⟩,⟨⟨Z565,(R (R Z5061 u27 27) u91 91),Z565,Z565⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5712 u96 96) u100 100) u112 112),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2523 49),Z6620,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3756⟩,⟨⟨Z894,Z5216,Z894,Z894⟩,⟨Z1827,Z6072,Z1827,Z1827⟩,⟨(R u62 Z2751 62),Z7009,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4215 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u27 27),(R (R (R Z5248 u27 27) u91 91) u100 100),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1940,Z6128,Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4495 u27 27) u91 91) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R Z5430 u127 127),Z1119,Z1119⟩,⟨Z2178,(R (R Z6314 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z475,(R Z4955 u96 96),Z475,Z475⟩,⟨Z1356,(R (R Z5589 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u109 Z2324 109),(R Z6478 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3589⟩,⟨⟨Z606,(R Z5105 u100 100),Z606,Z606⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5846 u112 112) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,(R (R Z6733 u16 16) u80 80),Z2574,Z2574⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4310 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R Z5284 u127 127),Z995,Z995⟩,⟨Z1971,(R (R Z6173 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z291,(R (R Z4549 u96 96) u127 127),Z291,Z291⟩,⟨Z1158,(R Z5457 u96 96),Z1158,Z1158⟩,⟨Z2205,(R (R Z6342 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨Z503,(R Z4981 u100 100),Z503,Z503⟩,⟨(R u29 Z1471 29),Z5619,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),Z6538,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3641⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z5137 u27 27) u91 91) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1736,Z5980,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z6794 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4350 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R Z5330 u100 100),Z1018,Z1018⟩,⟨(R u39 Z2003 39),Z6228,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2999,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z343,(R Z4671 u127 127),Z343,Z343⟩,⟨(R u8 Z1209 8),Z5512,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2238,Z6388,Z2238,Z2238⟩,⟨Z3451,Z7742,Z3451,Z3451⟩⟩,⟨⟨(R Z537 u27 27),(R (R Z5007 u96 96) u112 112),(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u93 Z1494 93),(R (R Z5673 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z6584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩,⟨⟨(R Z773 u80 80),Z5195,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6024,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6894,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4447,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R Z5375 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z6280,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7453 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4925 u27 27) u91 91),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1322,(R (R Z5541 u96 96) u127 127),Z1322,Z1322⟩,⟨(R u124 Z2278 124),Z6434,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3498⟩,⟨⟨Z573,Z5067,Z573,Z573⟩,⟨(R u93 Z1531 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z6636,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3761⟩,⟨⟨Z920,(R (R Z5223 u27 27) u91 91),Z920,Z920⟩,⟨Z1831,Z6084,Z1831,Z1831⟩,⟨(R u120 Z2763 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4104 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4144 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z5230 u112 112),Z926,Z926⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨(R u120 Z2776 120),Z7145,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z159 8),(R (R (R Z4469 u27 27) u91 91) u96 96),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1082 93),Z5397,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,(R (R Z6296 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3094 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4936 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5552,Z1335,Z1335⟩,⟨(R u109 Z2313 109),(R Z6452 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3525⟩,⟨⟨Z581,(R Z5078 u100 100),Z581,Z581⟩,⟨(R u29 Z1556 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4259,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z983 u91 91),(R (R (R Z5257 u27 27) u91 91) u127 127),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1949 u46 46),Z6138,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2872 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z247,(R Z4518 u96 96),Z247,Z247⟩,⟨(R Z1143 u88 88),Z5436,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2184,(R (R Z6322 u16 16) u80 80),Z2184,Z2184⟩,⟨(R (R Z3232 u61 61) u64 64),Z7495,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z489,(R Z4965 u127 127),Z489,Z489⟩,⟨Z1424,(R Z5599 u96 96),Z1424,Z1424⟩,⟨(R u109 Z2362 109),Z6500,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3615⟩,⟨⟨Z615,(R (R Z5115 u27 27) u91 91),Z615,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5910,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4322 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R Z5302 u127 127),Z1000,Z1000⟩,⟨Z1976,(R Z6188 u88 88),Z1976,Z1976⟩,⟨(R u62 Z2963 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4563 u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,(R Z5466 u100 100),Z1193,Z1193⟩,⟨Z2211,(R Z6356 u88 88),Z2211,Z2211⟩,⟨Z3357,(R Z7653 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z508,(R (R (R Z4991 u27 27) u91 91) u96 96),Z508,Z508⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R (R Z5653 u27 27) u91 91) u96 96) u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6548,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R Z720 u80 80),(R (R Z5143 u96 96) u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1760 u100 100),Z5990,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2617 113),Z6807,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4374 u27 27) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R (R Z5340 u27 27) u91 91),Z1029,Z1029⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6244,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u124 Z3033 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4907,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,(R (R (R Z5522 u27 27) u91 91) u100 100),Z1254,Z1254⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,Z3460⟩,⟨⟨Z547,(R (R Z5020 u100 100) u127 127),Z547,Z547⟩,⟨(R u93 Z1499 93),(R (R (R Z5692 u27 27) u91 91) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z6596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3725⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5201,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,(R (R Z6044 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2688 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4170 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5237 u100 100),Z932,Z932⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6112 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2802,(R (R Z7192 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z181,(R (R (R Z4475 u27 27) u91 91) u100 100),Z181,Z181⟩,⟨Z1105,(R (R Z5411 u112 112) u127 127),Z1105,Z1105⟩,⟨(R Z2157 u46 46),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3098 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4942 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5566,Z1347,Z1347⟩,⟨(R u109 Z2317 109),(R Z6460 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩,⟨⟨Z593,(R Z5091 u96 96),Z593,Z593⟩,⟨(R u29 Z1569 29),(R (R Z5760 u100 100) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3774⟩⟩,⟨⟨⟨Z35,(R Z4270 u96 96),Z35,Z35⟩,⟨(R Z988 u91 91),(R Z5262 u96 96),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1961,Z6146,Z1961,Z1961⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7334 u88 88),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4528 u96 96),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1147 u88 88),(R (R (R Z5444 u27 27) u91 91) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2188,(R (R Z6330 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3318,(R Z7506 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z496,(R Z4969 u100 100),Z496,Z496⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5607 u96 96) u127 127),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u45 Z2385 45),Z6516,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3619⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5122 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4330 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z5315 u27 27) u91 91),Z1004,Z1004⟩,⟨(R u39 Z1989 39),Z6200,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2975 124),(R (R Z7416 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z300,(R Z4602 u112 112),Z300,Z300⟩,⟨(R Z1198 u88 88),(R Z5493 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2223,Z6364,Z2223,Z2223⟩,⟨Z3413,(R Z7669 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z512,(R (R Z4996 u27 27) u91 91),Z512,Z512⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5658 u27 27) u91 91) u96 96) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),Z6564,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3675⟩,⟨⟨(R Z746 u16 16),(R Z5151 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨(R Z2651 u56 56),Z6832,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4424 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R (R Z5354 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u8 Z2048 8),Z6258,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u124 Z3081 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u8 Z357 8),Z4914,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1299 93),(R (R (R Z5527 u27 27) u91 91) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2251,Z6416,Z2251,Z2251⟩,Z3467⟩,⟨⟨Z560,(R Z5046 u127 127),Z560,Z560⟩,⟨(R u29 Z1503 29),(R (R Z5708 u96 96) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5211 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z6060,Z1824,Z1824⟩,⟨Z2734,(R Z6959 u88 88),Z2734,Z2734⟩,(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4206 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u27 27),(R Z5242 u112 112),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1924,(R Z6122 u88 88),Z1924,Z1924⟩,⟨(R u39 Z2807 39),(R (R Z7196 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4488 u27 27) u91 91),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨Z2171,(R (R Z6310 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u62 Z3176 62),(R (R Z7474 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z465,(R Z4947 u112 112),Z465,Z465⟩,⟨Z1353,(R (R Z5580 u112 112) u127 127),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R Z6470 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3566⟩,⟨⟨Z600,(R Z5101 u127 127),Z600,Z600⟩,⟨Z1617,(R (R (R Z5782 u100 100) u112 112) u127 127),Z1617,Z1617⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4293 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R (R Z5276 u100 100) u127 127),Z992,Z992⟩,⟨Z1966,Z6156,Z1966,Z1966⟩,⟨(R u49 Z2908 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z282,(R (R Z4534 u96 96) u112 112),Z282,Z282⟩,⟨Z1153,(R (R (R Z5449 u27 27) u91 91) u112 112),Z1153,Z1153⟩,⟨Z2199,(R (R Z6337 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3326,(R Z7572 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z500,(R Z4978 u127 127),Z500,Z500⟩,⟨(R u124 Z1459 124),(R (R Z5612 u100 100) u112 112),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2395 45),Z6528,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5131 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1723,(R (R Z5972 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4343,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R Z5322 u112 112),Z1008,Z1008⟩,⟨(R u39 Z1999 39),Z6216,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2988 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4651,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u8 Z1204 8),(R (R Z5509 u27 27) u91 91),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨Z3428,Z7734,Z3428,Z3428⟩⟩,⟨⟨(R Z533 u27 27),(R Z5003 u96 96),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1491 93),(R (R (R Z5666 u27 27) u91 91) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2499 49),Z6576,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3682⟩,⟨⟨Z768,(R Z5178 u112 112),Z768,Z768⟩,⟨Z1789,Z6012,Z1789,Z1789⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6863,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4431 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),(R Z5367 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7447 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u8 Z365 8),Z4922,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1311,(R Z5535 u96 96),Z1311,Z1311⟩,⟨(R Z2266 u60 60),Z6426,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3493⟩,⟨⟨Z567,(R Z5062 u96 96),Z567,Z567⟩,⟨(R u29 Z1508 29),(R (R (R Z5716 u96 96) u100 100) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3758⟩,⟨⟨Z905,(R Z5217 u112 112),Z905,Z905⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R u62 Z2752 62),(R (R Z7068 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4236 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z962 u27 27),(R (R Z5249 u27 27) u91 91),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1943,Z6130,Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4496 u27 27) u91 91) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R (R Z5431 u27 27) u91 91),Z1127,Z1127⟩,⟨Z2179,(R (R Z6316 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z478,Z4957,Z478,Z478⟩,⟨Z1357,(R (R Z5592 u27 27) u91 91),Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R Z6480 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3591⟩,⟨⟨Z611,Z5108,Z611,Z611⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5856 u112 112) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,Z6741,Z2575,Z2575⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4315,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,Z5292,Z996,Z996⟩,⟨Z1972,(R (R Z6174 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2942,(R (R Z7403 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z292,(R (R Z4551 u96 96) u127 127),Z292,Z292⟩,⟨Z1167,(R Z5458 u96 96),Z1167,Z1167⟩,⟨Z2206,(R (R Z6344 u16 16) u80 80),Z2206,Z2206⟩,⟨Z3335,(R Z7634 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z504,Z4982,Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z5624 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z6540,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3642⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5138 u96 96) u100 100),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1737,(R Z5982 u88 88),Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6795,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4351 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,Z5331,Z1019,Z1019⟩,⟨Z2030,(R (R Z6234 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3011,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4706 u112 112) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1212,Z5514,Z1212,Z1212⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨Z3452,Z7748,Z3452,Z3452⟩⟩,⟨⟨Z539,(R (R Z5011 u96 96) u127 127),Z539,Z539⟩,⟨(R u93 Z1495 93),(R (R Z5674 u27 27) u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩,⟨⟨(R Z774 u80 80),(R (R Z5196 u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6032,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2667 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4449 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1065,(R Z5376 u100 100),Z1065,Z1065⟩,⟨(R u109 Z2122 109),Z6284,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7454 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4926 u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1323,(R Z5542 u100 100),Z1323,Z1323⟩,⟨(R u124 Z2284 124),Z6436,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3500⟩,⟨⟨Z574,(R Z5072 u127 127),Z574,Z574⟩,⟨(R u93 Z1532 93),(R (R Z5724 u96 96) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),Z6640,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩,⟨⟨Z921,(R Z5224 u96 96),Z921,Z921⟩,⟨Z1832,Z6088,Z1832,Z1832⟩,⟨(R u120 Z2764 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4117 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27918 ok27918)
