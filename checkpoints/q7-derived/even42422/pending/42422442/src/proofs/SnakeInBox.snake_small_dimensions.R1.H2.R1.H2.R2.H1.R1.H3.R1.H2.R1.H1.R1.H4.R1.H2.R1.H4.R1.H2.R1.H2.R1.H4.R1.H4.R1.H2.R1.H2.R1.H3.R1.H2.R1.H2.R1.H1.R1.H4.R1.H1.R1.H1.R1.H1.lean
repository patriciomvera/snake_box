import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s22943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659287601196) (lf 57349) (lf 57349)) (node (lf 134702322573461) (lf 891797948437413910) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 7305793440084505690132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204310421687)) (node (node (lf 13624500363) (lf 131953475846196) (lf 13624500363) (lf 13624500363)) (node (lf 516139) (lf 16845930564) (lf 516139) (lf 516139)) (node (lf 942181) (lf 91270471270436) (lf 942181) (lf 942181)) (lf 3547567)) (node (node (lf 118209782145171) (lf 9372081006510169096264) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581247) (lf 8560036922513145774088) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465800) (lf 129754720993336) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3277145)) (node (node (lf 11745468587) (lf 1107970729612066824) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 7674737324360576057356) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856913489) (lf 98966650126366))) (node (node (node (lf 2483134469) (lf 7896026214343152943150) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508503) (lf 1130512369127571492) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007711) (lf 8560027923010472411158) (lf 1007711) (lf 1007711)) (lf 8121131113)) (node (node (lf 2080497675) (lf 9298059833138968330294) (lf 2080497675) (lf 2080497675)) (node (lf 2056363) (lf 1130538761970434152) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 108862657576996) (lf 7315693605) (lf 7315693605)) (lf 3473693)) (node (node (lf 1269899) (lf 2031736) (lf 1269899) (lf 1269899)) (node (lf 56630687883271) (lf 108860778528776) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129722466349) (lf 8707908145663846449220) (lf 62129722466349) (lf 62129722466349)) (lf 3228003)) (node (node (lf 12684992677) (lf 1044920335097200652) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323589) (lf 9076473702282449567758) (lf 130306155323589) (lf 130306155323589)) (lf 7852679251) (lf 105563719991326))) (node (node (node (lf 1105927) (lf 1425454) (lf 1105927) (lf 1105927)) (node (lf 135802505322663) (lf 1071947981182058534) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 9002839852772854530070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089211)) (node (node (lf 149538950201356) (lf 112163071557696) (lf 149538950201356) (lf 149538950201356)) (node (lf 16980091061) (lf 16846340214) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 7674728331454972461094) (lf 7047274567) (lf 7047274567)) (lf 3457325)) (node (node (lf 99517413499013) (lf 138554572243056) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 5534689831825006821388) (lf 4899528773) (lf 4899528773)) (node (lf 132507057627309) (lf 129755660517446) (lf 132507057627309) (lf 132507057627309)) (lf 3457393)) (node (node (lf 16040452263) (lf 891797947900542990) (lf 16040452263) (lf 16040452263)) (node (lf 7583965261) (lf 107761669537806) (lf 7583965261) (lf 7583965261)) (lf 139104933028083) (lf 139648580960286))) (node (node (node (lf 11208417415) (lf 9297978767246163886132) (lf 11208417415) (lf 11208417415)) (node (lf 4362543157) (lf 1130534360702631992) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 8707908120375079010326) (lf 6376054815) (lf 6376054815)) (lf 1148555360443678942)) (node (node (lf 1237015) (lf 9298077857433082495048) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 81372987424776) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 135251071254566) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 126455515504774) (lf 747682759421771784) (lf 126455515504774) (lf 126455515504774)) (node (lf 7047028745) (lf 6125057699778824273932) (lf 7047028745) (lf 7047028745)) (node (lf 140203907735787) (lf 135255903092846) (lf 140203907735787) (lf 140203907735787)) (lf 3539325)) (node (node (lf 12282405043) (lf 828747553519894548) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 7231862348601457147924) (lf 16309215443) (lf 16309215443)) (lf 66528440148023) (lf 100067101294636)))) (node (node (node (node (lf 1106053) (lf 131952938975276) (lf 1106053) (lf 1106053)) (node (lf 103915996881045) (lf 1130534358420930582) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 8781532965983954173972) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204310192311)) (node (node (lf 106501) (lf 8855401024664405458996) (lf 106501) (lf 106501)) (node (lf 1548467) (lf 1130534361642156102) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 9002839860469435924516) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 1237141) (lf 136353133035596) (lf 1237141) (lf 1237141)) (node (lf 1459208065542299652) (lf 7674674271766769500168) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 7315742795) (lf 135252279214136) (lf 7315742795) (lf 7315742795)) (lf 3391835)) (node (node (lf 15772016811) (lf 698136016963354636) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9076734909961325903884) (lf 15772246155) (lf 15772246155)) (lf 132507192107241) (lf 9297969747952281223198))) (node (node (node (lf 4630814725) (lf 105564793733166) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730988573316399126) (lf 1107975678689460260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 9076536757075279380502) (lf 1810635) (lf 1810635)) (lf 136905775554793)) (node (node (lf 96217938911367) (lf 9371864823832450269238) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575917) (lf 1130537662727225452) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 9076843009546522525732) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 1288081172555022350) (lf 136353804124246) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1468229559387742214) (lf 8707908112678497615880) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 110016382146554406048989228) (lf 129755526299716) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211625)) (node (node (lf 15906349229) (lf 1098963530625744908) (lf 15906349229) (lf 15906349229)) (node (lf 121509793800333) (lf 7231862345302922264590) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275) (lf 7527172388865490616350))) (node (node (node (lf 4764852231) (lf 136351119769646) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 1130538757541249062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 7674728322658879438870) (lf 794717) (lf 794717)) (lf 14020088513050138345532)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 8559919828922833928200) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 107763280150566) (lf 7449927719) (lf 7449927719)) (lf 3359031)) (node (node (lf 125356406571173) (lf 9150666042126304673878) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729796874311) (lf 8559955859918876213260) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127393965) (lf 135253218738246) (lf 139104127393965) (lf 139104127393965)) (lf 3309941)) (node (node (lf 8781505959233624260750) (lf 1130533258372415502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 8560226076996030562318) (lf 7584096337) (lf 7584096337)) (lf 139104933028021) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 12416639157) (lf 12349300792) (lf 12416639157) (lf 12416639157)) (node (lf 15101321375) (lf 129752439291926) (lf 15101321375) (lf 15101321375)) (lf 9408965512754617893054)) (node (node (lf 10256777031044682629126) (lf 131954818023496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325175) (lf 8559964864919107715080) (lf 17114325175) (lf 17114325175)) (node (lf 108807751488355205487820872) (lf 107764488110136) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342661)) (node (node (lf 2617548809) (lf 882790748243132424) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035271) (lf 90169349013516) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735727) (lf 3506559)) (node (node (lf 16308953267) (lf 1130531059751780372) (lf 16308953267) (lf 16308953267)) (node (lf 7986667603) (lf 6789149498030877360148) (lf 7986667603) (lf 7986667603)) (lf 69826975031351) (lf 9298023798844391161900)))) (node (node (node (node (lf 1204359) (lf 9372080991117006307372) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 1130538756467507222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885321) (lf 114359142055956) (lf 8120885321) (lf 8120885321)) (lf 9150697582724241866934)) (node (node (lf 112711552835723) (lf 105565330604086) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564851) (lf 16845946950) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 8560172045895129923620) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 12416376969) (lf 136353133035596) (lf 12416376969) (lf 12416376969)) (node (lf 125907840344261) (lf 7674728314962298044424) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 9002902928456405270596) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 59926403915789) (lf 747682759690207244) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 129751768203276) (lf 59928820162629) (lf 59928820162629)) (lf 16175194321) (lf 100066161770526))) (node (node (node (lf 13221568645) (lf 109962840309806) (lf 13221568645) (lf 13221568645)) (node (lf 135802505339063) (lf 1130504672680280102) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 7305658333195195957270) (lf 1827019) (lf 1827019)) (lf 136905708437736)) (node (node (lf 95668115988618) (lf 131953610063926) (lf 95668115988618) (lf 95668115988618)) (node (lf 8389107765) (lf 1130537662861443182) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 130852890460196) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 138555109113976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 127552476479496) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639757) (lf 8560226107782356140102) (lf 139104127639757) (lf 139104127639757)) (lf 3178861)) (node (node (lf 1433647) (lf 10403020812) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9076536752677232869390) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157) (lf 8855355976573503766558))) (node (node (node (lf 79187223900077411688054791) (lf 138550143057966) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 9076653868811560468630) (lf 1130511270958104632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 9076680872263355498518) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703836)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 6051171642093026263048) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 114360350015526) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1368103) (lf 698136016694919176) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 6124994649384040972300) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368015970476) (lf 129756331606096) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309943)) (node (node (lf 16174817453) (lf 1130537656418992142) (lf 16174817453) (lf 16174817453)) (node (lf 132506252353741) (lf 129751902421006) (lf 132506252353741) (lf 132506252353741)) (lf 9298276040563618513076) (lf 9372062969021915398174))) (node (node (node (lf 109960357789828) (lf 112162266251316) (lf 109960357789828) (lf 109960357789828)) (node (lf 16711622839) (lf 1044942876092203076) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 135249997512726) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 14429642899) (lf 136352864600136) (lf 14429642899) (lf 14429642899)) (node (lf 9371810785588483047582) (lf 7305649318299359805448) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136905372803301) (lf 9076689898154307928120) (lf 136905372803301) (lf 136905372803301)) (lf 3260743)) (node (node (lf 7046750217) (lf 936833943771676680) (lf 7046750217) (lf 7046750217)) (node (lf 114912455598217) (lf 7305739392490930634764) (lf 114912455598217) (lf 114912455598217)) (lf 9372026984762366017710) (lf 7527046288075924013086)) (node (node (lf 31339638464533) (lf 16845537300) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 8707610881700160389140) (lf 7986667543) (lf 7986667543)) (lf 136905775538359) (lf 9298059827641410191404)))) (node (node (node (node (lf 872488965) (lf 7379517380278345973806) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424645268) (lf 828752501791981604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 189124053827670) (lf 6125057705276382412822) (lf 189124053827670) (lf 189124053827670)) (lf 8121147509)) (node (node (lf 918828891447050372) (lf 109963377180726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466539) (lf 1071984265065775208) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 8707755005684329529380) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 1515657) (lf 9372081008709192351820) (lf 1515657) (lf 1515657)) (node (lf 1026932878649892996) (lf 107761266884616) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 8707800059272789360708) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 11068532865973856010252) (lf 1130511268005314572) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082885) (lf 6789068429939049660430) (lf 114912724082885) (lf 114912724082885)) (lf 16175145169) (lf 9371765731446508404766))) (node (node (node (lf 11074183301) (lf 9371846805035894243374) (lf 11074183301) (lf 11074183301)) (node (lf 100617327796375) (lf 1130512369261789222) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 7305739397988488773654) (lf 2056403) (lf 2056403)) (lf 136905574121656)) (node (node (lf 5435940877) (lf 8855337980866691924032) (lf 5435940877) (lf 5435940877)) (node (lf 12953559221) (lf 1130538762775740532) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 8560118003799113007142) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 15033958558) (lf 136353804124246) (lf 15033958558) (lf 15033958558)) (node (lf 1035945575462789254) (lf 135249057988616) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057823949) (lf 114362497499206) (lf 132507057823949) (lf 132507057823949)) (lf 3309933)) (node (node (lf 11142328850567594819598) (lf 738675560569667598) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 91268994875406) (lf 1712209) (lf 1712209)) (lf 68727329300533) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 7379517383576880857140) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136309) (lf 1044936279022436408) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 9002902903167637831702) (lf 6510338135) (lf 6510338135)) (lf 9335178535360133824700)) (node (node (lf 1243022085866012676) (lf 9372062987713613070400) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523341871) (lf 9076437670186895654920) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 127554489745446) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 100617059360903) (lf 698140414741495816) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 7674521151578461880332) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 9076897090125446414440) (lf 69826572574767) (lf 69826572574767)) (lf 3375485)) (node (node (lf 16107700398) (lf 1130485979774369812) (lf 16107700398) (lf 16107700398)) (node (lf 131956429430988) (lf 8707538824106122330132) (lf 131956429430988) (lf 131956429430988)) (lf 1135043461982748852) (lf 7527082324569524437036))) (node (node (node (lf 9597722763) (lf 131953475846196) (lf 9597722763) (lf 9597722763)) (node (lf 16711688377) (lf 1130534361507938372) (lf 16711688377) (lf 16711688377)) (node (lf 15101305041) (lf 8560036937906308562980) (lf 15101305041) (lf 15101305041)) (lf 3318163)) (node (node (lf 14429642887) (lf 9150548940839411433544) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702584) (lf 90169080578056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052579048063176) (lf 114361557975096) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178833)) (node (node (lf 7046897673) (lf 1071941932593037320) (lf 7046897673) (lf 7046897673)) (node (lf 936859236700815496) (lf 8560172032700990390284) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144045712696983726) (lf 95668115193886)) (node (node (lf 93091568025198314593337380) (lf 828747553654112278) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 8707691946493453205524) (lf 118211661586583) (lf 118211661586583)) (lf 136905775440087) (lf 8265060173910305767468))))) (node (node (node (node (node (lf 155653) (lf 131952938975276) (lf 155653) (lf 155653)) (node (lf 103916265447589) (lf 1044920335768289302) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917328870719638) (lf 7674728321559367811092) (lf 999917328870719638) (lf 999917328870719638)) (lf 135805995245751)) (node (node (lf 7453250302387237781643) (lf 136351522422836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 1130517868967493702) (lf 417835) (lf 417835)) (node (lf 876647) (lf 7231952429390097743908) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 100615985488007) (lf 1671244) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581241) (lf 8707610875103090622472) (lf 1581241) (lf 1581241)) (node (lf 1117024664621449416) (lf 130854232637496) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293529)) (node (node (lf 11611234443) (lf 1130538755527983112) (lf 11611234443) (lf 11611234443)) (node (lf 1486246156249423882) (lf 8560181039900245147660) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 62129722695761) (lf 98966650126366))) (node (node (node (lf 4630618117) (lf 8855256906177794457646) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 1044925283906158628) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844770111562) (lf 8707601875600417259542) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 66528306077753)) (node (node (lf 2080497671) (lf 112162400469046) (lf 2080497671) (lf 2080497671)) (node (lf 2056347) (lf 15570526312) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 114360215797796) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 156136825651220) (lf 2064508) (lf 156136825651220) (lf 156136825651220)) (node (lf 1468220762355195910) (lf 8560226073697495678984) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 68726792429645) (lf 9003056050843736145988) (lf 68726792429645) (lf 68726792429645)) (lf 3260771)) (node (node (lf 11611185293) (lf 1130533258238197772) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 82472901722126) (lf 114912724033677) (lf 114912724033677)) (lf 16577896691) (lf 8855301933377975222302))) (node (node (node (lf 4764803079) (lf 117659421818926) (lf 4764803079) (lf 4764803079)) (node (lf 135802505322647) (lf 1130534359494672422) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 9076626829067826954262) (lf 1810525) (lf 1810525)) (lf 2056435)) (node (node (lf 149538950201352) (lf 9371864829330008408128) (lf 149538950201352) (lf 149538950201352)) (node (lf 16980091053) (lf 5534653800828964536328) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 8560172046994641551398) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 125906229502117) (lf 139654083887216) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 6124985642184786214924) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 130855172161606) (lf 139104127590605) (lf 139104127590605)) (lf 3482023)) (node (node (lf 12819226767) (lf 936833944174329870) (lf 12819226767) (lf 12819226767)) (node (lf 62128917192777) (lf 7674737325460087685134) (lf 62128917192777) (lf 62128917192777)) (lf 136905641320629) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 7379562419573154644020) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023605) (lf 1130537659237564472) (lf 66524816023605) (lf 66524816023605)) (node (lf 8523603999) (lf 9003056025554968707094) (lf 8523603999) (lf 8523603999)) (lf 1148555360443678910)) (node (node (lf 47830836371475) (lf 9371864833728054919240) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114341567) (lf 7231799291609604079624) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 7305793459875714990136) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 126456052375686) (lf 1130494775062216712) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912455614661) (lf 6789140486433576091660) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090799) (lf 135256305746036) (lf 132507192090799) (lf 132507192090799)) (lf 3359103)) (node (node (lf 12148170899) (lf 1130504671472320532) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7305649324896429572116) (lf 14430134419) (lf 14430134419)) (lf 69826975260759) (lf 7527136367765052981292)))) (node (node (node (node (lf 1138821) (lf 136350985551916) (lf 1138821) (lf 1138821)) (node (lf 134702859460757) (lf 1098963531296833558) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 8560181044298291658772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805189939383)) (node (node (lf 368653) (lf 8855446060660679245876) (lf 368653) (lf 368653)) (node (lf 1548459) (lf 1130537660177088582) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 9076626836764408348708) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 10134659209) (lf 138552156323916) (lf 10134659209) (lf 10134659209)) (node (lf 11953940561512800755716) (lf 8560117987306438590472) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040960235) (lf 7674737355146901635140) (lf 16040960235) (lf 16040960235)) (lf 3490139)) (node (node (lf 15771984011) (lf 1130481581190922252) (lf 15771984011) (lf 15771984011)) (node (lf 128656552321162) (lf 114358605185036) (lf 128656552321162) (lf 128656552321162)) (lf 16175194349) (lf 7084369466302363254814))) (node (node (node (lf 9463472261) (lf 105564793733166) (lf 9463472261) (lf 9463472261)) (node (lf 101717107957927) (lf 11007123492) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 90170020102166) (lf 2056413) (lf 2056413)) (lf 136905775554745)) (node (node (lf 783713206178758790) (lf 1490998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532541) (lf 15838961772) (lf 532541) (lf 532541)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 1288081174635470870) (lf 139652339056726) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 127008023060679) (lf 8781695088973470040072) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 130855037943876) (lf 139104396091627) (lf 139104396091627)) (lf 3228009)) (node (node (lf 15906218125) (lf 1130537656284774412) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 7305649321597894688782) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243) (lf 109961766567966))) (node (node (node (lf 2617434119) (lf 138550143057966) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 11141341222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 8560172038198548529174) (lf 8389369933) (lf 8389369933)) (lf 114852565098911132447113276)) (node (node (lf 12013723795) (lf 139650862661696) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 9076428662987640897544) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 8560181054193896308774) (lf 7986798663) (lf 7986798663)) (lf 3424567)) (node (node (lf 125355869642884) (lf 9372081032898448162936) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047028807) (lf 8707529812508821061644) (lf 7047028807) (lf 7047028807)) (node (lf 9298240007368016167116) (lf 9003056057440805912656) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342709)) (node (node (lf 12953444525) (lf 1071941932995690510) (lf 12953444525) (lf 12953444525)) (node (lf 12396716473473078755400) (lf 9076734911060837531662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 136905641205941) (lf 139648580960286))) (node (node (node (lf 598025) (lf 109963242962996) (lf 598025) (lf 598025)) (node (lf 136901614297269) (lf 16845832248) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 130851950936086) (lf 17114587351) (lf 17114587351)) (lf 3162371)) (node (node (lf 10256777044238822162438) (lf 139651399532616) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819226783) (lf 82472499068936) (lf 12819226783) (lf 12819226783)) (node (lf 136905372803303) (lf 7674737348549831868472) (lf 136905372803303) (lf 136905372803303)) (lf 3162439)) (node (node (lf 7046750245) (lf 1130511267736879112) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614601) (lf 7231871351402665394188) (lf 114912455614601) (lf 114912455614601)) (lf 140203773485231) (lf 3539327)) (node (node (lf 1089971177462849682) (lf 1130533258775068692) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5839151127) (lf 7231871355800711905300) (lf 5839151127) (lf 5839151127)) (lf 113038991888536552793096246) (lf 7527172396562072010796)))) (node (node (node (node (lf 1204363) (lf 98967723868206) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759956) (lf 10403102742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967241) (lf 9003056024455457079316) (lf 8120967241) (lf 8120967241)) (lf 9372058511608756486326)) (node (node (lf 112711552835717) (lf 9150449851752004452406) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564843) (lf 1044949473161969744) (lf 1564843) (lf 1564843)) (node (lf 133056612319460) (lf 8707745998485074772004) (lf 133056612319460) (lf 133056612319460)) (lf 3293461)) (node (node (lf 1220745) (lf 138552156323916) (lf 1220745) (lf 1220745)) (node (lf 112713432342661) (lf 8560172030501967134728) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943787) (lf 9076689904751377694788) (lf 16040943787) (lf 16040943787)) (lf 3408225)) (node (node (lf 11068316684945203691532) (lf 828747552983023628) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 134149814779916) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721) (lf 7896026205547059920926))) (node (node (node (lf 10000375941) (lf 109962840309806) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 882796796832153638) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 7674593214670058078230) (lf 2056415) (lf 2056415)) (lf 136905708437688)) (node (node (lf 95668115988614) (lf 136351656640566) (lf 95668115988614) (lf 95668115988614)) (node (lf 499757) (lf 1108016360619688046) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 134151425392676) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 1581215) (lf 139654620758136) (lf 1581215) (lf 1581215)) (node (lf 126458200129735) (lf 129751499767816) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127639725) (lf 8707800060372300988486) (lf 139104127639725) (lf 139104127639725)) (lf 3195245)) (node (node (lf 61026049777679) (lf 16845471756) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 90169483231246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727597867123) (lf 9298077834343338311710))) (node (node (node (lf 9597689991) (lf 139649654702126) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 891813891691561016) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 107762206408726) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703804)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 6124958618387998687240) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 8707908129171172032550) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 3691372583) (lf 1130481580922486792) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 6789077436038792790028) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 130855843250256) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3449251)) (node (node (lf 12886327468) (lf 1107970730014720014) (lf 12886327468) (lf 12886327468)) (node (lf 132506252353737) (lf 6051207677487115059220) (lf 132506252353737) (lf 132506252353737)) (lf 1135043461982863540) (lf 9372080983420424912926))) (node (node (node (lf 1138699) (lf 112162266251316) (lf 1138699) (lf 1138699)) (node (lf 12953526453) (lf 1130531062973005892) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 6789149506826970382372) (lf 6510338129) (lf 6510338129)) (lf 3260675)) (node (node (lf 12282224791) (lf 138551887888456) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 8560027915313891016712) (lf 1581121) (lf 1581121)) (node (lf 132506789388489) (lf 108863999754296) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 3825508361) (lf 1044920334828765192) (lf 3825508361) (lf 3825508361)) (node (lf 128106595131529) (lf 7674674273965792755724) (lf 128106595131529) (lf 128106595131529)) (lf 1080995317913796782) (lf 94568603549726)) (node (node (lf 64325255864357) (lf 738675561106538518) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 7305739396888977145876) (lf 65426781003799) (lf 65426781003799)) (lf 140204444672231) (lf 9371846803936382615596)))) (node (node (node (node (lf 1409359877) (lf 7527091332868290822190) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 828752499644497956) (lf 1499191) (lf 1499191)) (node (lf 189124053745736) (lf 6789140491931134230550) (lf 189124053745736) (lf 189124053745736)) (lf 8121147497)) (node (node (lf 112161729912970) (lf 7896107283534492270646) (lf 112161729912970) (lf 112161729912970)) (node (lf 1466523) (lf 1130534363923857512) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 8781541981979301953572) (lf 7047258181) (lf 7047258181)) (lf 3326231)) (node (node (lf 101165137297544) (lf 1753174) (lf 101165137297544) (lf 101165137297544)) (node (lf 125357748953220) (lf 7674737322161552801800) (lf 125357748953220) (lf 125357748953220)) (node (lf 68726792478797) (lf 9002947964452679057476) (lf 68726792478797) (lf 68726792478797)) (lf 3539297)) (node (node (lf 11611234469) (lf 891797947766325260) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082829) (lf 8707529813608332689422) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919587536) (lf 7379562407478526738462))) (node (node (node (lf 13221666949) (lf 112161863598126) (lf 13221666949) (lf 13221666949)) (node (lf 135801968418983) (lf 1044926383417786406) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 7674674279463350894614) (lf 1728667) (lf 1728667)) (lf 1024123)) (node (node (lf 5435940873) (lf 9150485886046581620800) (lf 5435940873) (lf 5435940873)) (node (lf 12953559213) (lf 16375832692) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 8707691956389057855526) (lf 15369543845) (lf 15369543845)) (lf 3162407)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 6051171644292049518604) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057823917) (lf 9003056051943247773766) (lf 132507057823917) (lf 132507057823917)) (lf 3211631)) (node (node (lf 11745452199) (lf 828747553117241358) (lf 11745452199) (lf 11745452199)) (node (lf 5436448841) (lf 7674674275065304383502) (lf 5436448841) (lf 5436448841)) (lf 13724936103172250681396) (lf 131951999451166))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (node (lf 4362543159) (lf 1130531062167699512) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 108861718052886) (lf 8523620447) (lf 8523620447)) (lf 2089087)) (node (node (lf 12147925139) (lf 112163608428616) (lf 12147925139) (lf 12147925139)) (node (lf 8523341855) (lf 78074452492296) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 127005875364007) (lf 1130485978969063432) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 8559964867118130970636) (lf 7047094345) (lf 7047094345)) (node (lf 69826438324271) (lf 134155988795496) (lf 69826438324271) (lf 69826438324271)) (lf 3391869)) (node (node (lf 16107700396) (lf 738675560972320788) (lf 16107700396) (lf 16107700396)) (node (lf 131956429430984) (lf 82473304375316) (lf 131956429430984) (lf 131956429430984)) (lf 2023543) (lf 98967589650476))) (node (node (node (lf 13624254603) (lf 136351522422836) (lf 13624254603) (lf 13624254603)) (node (lf 1116998273120780468) (lf 1130537660042870852) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709958095056) (lf 8707610890496253411364) (lf 123709958095056) (lf 123709958095056)) (lf 3350935)) (node (node (lf 14429905047) (lf 9298122893429356281928) (lf 14429905047) (lf 14429905047)) (node (lf 175926223028284) (lf 6789149491433807593480) (lf 175926223028284) (lf 175926223028284)) (node (lf 1117024664621465828) (lf 9003056044246666379320) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244369)) (node (node (lf 1333122668064718856) (lf 1130534357481406472) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8560226109437932765320) (lf 8707745985290935238668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1974385) (lf 9371729702649489375262)) (node (node (lf 101716973740197) (lf 1130504671606538262) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 8781478922788425629716) (lf 135804116164759) (lf 135804116164759)) (lf 136905775440055) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 155655) (lf 139649520484396) (lf 155655) (lf 155655)) (node (lf 101716973625493) (lf 1130531059885998102) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 8560172037099036901396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204310323415)) (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025017898) (lf 1130531063107223622) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1594336947366314084) (lf 7305739405685070168100) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490055)) (node (node (lf 118209782210711) (lf 117661435084876) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 9002758780282980319240) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 9076897063737167347768) (lf 1925227) (lf 1925227)) (lf 3342681)) (node (node (lf 15772000427) (lf 10402988040) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 9076689873965052117004) (lf 15772262603) (lf 15772262603)) (lf 1657386792662138960) (lf 8855247890182446678046))) (node (node (node (lf 2483200005) (lf 9371765740242601426990) (lf 2483200005) (lf 2483200005)) (node (lf 93694038668630720082395158) (lf 1130531060825522212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 8781388851895389683734) (lf 1827037) (lf 1827037)) (lf 8121131065)) (node (node (lf 3154370575) (lf 112162400469046) (lf 3154370575) (lf 3154370575)) (node (lf 9224227824150015983770) (lf 16846225512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 8707908128071660404772) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 156136825651212) (lf 2080894) (lf 156136825651212) (lf 156136825651212)) (node (lf 1468229558448218118) (lf 9076734907762302648328) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 68726792233005) (lf 127556503011396) (lf 68726792233005) (lf 68726792233005)) (lf 3309923)) (node (node (lf 15906218149) (lf 1071941932861472780) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323533) (lf 6125057700878335901710) (lf 130306155323533) (lf 130306155323533)) (lf 16443662547) (lf 9150449838557864919070))) (node (node (node (lf 1543626759) (lf 123156980039726) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 1098969578946330662) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 101165136543766) (lf 6510321741) (lf 6510321741)) (lf 2056427)) (node (node (lf 149538950184968) (lf 1572928) (lf 149538950184968) (lf 149538950184968)) (node (lf 1135012671898681516) (lf 6789032397843495747592) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7986864231) (lf 8707745999584586399782) (lf 7986864231) (lf 7986864231)) (lf 3457327)) (node (node (lf 125906229436549) (lf 139654620758136) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 6789068428839538032652) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 9076897071433748742214) (lf 139104127590573) (lf 139104127590573)) (lf 3228021)) (node (node (lf 16040452239) (lf 1044920335231418382) (lf 16040452239) (lf 16040452239)) (node (lf 6510223433) (lf 8560181040999756775438) (lf 6510223433) (lf 6510223433)) (lf 139104664576181) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 7527136372163099492404) (lf 13356032135) (lf 13356032135)) (node (lf 8120705081) (lf 1107986673805738040) (lf 8120705081) (lf 8120705081)) (node (lf 15101321431) (lf 9076843001849941131286) (lf 15101321431) (lf 15101321431)) (lf 1148555360443547838)) (node (node (lf 30238650327047) (lf 1638472) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819292335) (lf 7305586267904576503816) (lf 12819292335) (lf 12819292335)) (node (lf 8121098345) (lf 7674728341350577111096) (lf 8121098345) (lf 8121098345)) (lf 3260741)) (node (node (lf 1035927981531652230) (lf 828747552714588168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 7305649320498383061004) (lf 128106595147973) (lf 128106595147973)) (lf 140203907735783) (lf 3383707)) (node (node (lf 16308936883) (lf 1130512368053829652) (lf 16308936883) (lf 16308936883)) (node (lf 133055269986450) (lf 8560027921910960783380) (lf 133055269986450) (lf 133055269986450)) (lf 69826975260727) (lf 105564659515436)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (node (lf 134702322458773) (lf 1130537656955863062) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 108861583835156) (lf 6510272585) (lf 6510272585)) (lf 9372063017957968363734)) (node (node (lf 630797) (lf 9298239976024551850036) (lf 630797) (lf 630797)) (node (lf 1548443) (lf 1130538759688732742) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 101166076067876) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 1237129) (lf 139651667968076) (lf 1237129) (lf 1237129)) (node (lf 1459221259681832964) (lf 101164197019656) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15906726091) (lf 8560181070686570725444) (lf 15906726091) (lf 15906726091)) (lf 3539291)) (node (node (lf 1053937981860438154) (lf 1130484879725854732) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 9076842996352382992396) (lf 1679437) (lf 1679437)) (lf 132507192074449) (lf 7527091324072197799966))) (node (node (node (lf 10000343173) (lf 9298023799943902789678) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669491) (lf 16845668388) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 6789149499130388987926) (lf 1810587) (lf 1810587)) (lf 136905775456441)) (node (node (lf 86871016292486) (lf 136351656640566) (lf 86871016292486) (lf 86871016292486)) (node (lf 8389140541) (lf 16846258284) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 8781713118765142343716) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 1288081174635470862) (lf 138554572243056) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 118210990497927) (lf 9003056017858387312648) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873101) (lf 134153572876356) (lf 132507057873101) (lf 132507057873101)) (lf 3260777)) (node (node (lf 130303739076749) (lf 1107970729880502284) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 8560027918612425900046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16309182643) (lf 9298059819944828796958))) (node (node (node (lf 4764917767) (lf 139649654702126) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 16845684774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761933) (lf 8707745990788493377558) (lf 761933) (lf 761933)) (lf 139104664527069)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 76974940848136) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 108862791794726) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 125356406513796) (lf 698134917183275016) (lf 125356406513796) (lf 125356406513796)) (node (lf 4899528713) (lf 8781316788803793485836) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007368016167084) (lf 9076843033735778336848) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619)) (node (node (lf 16174669997) (lf 1130534357884059662) (lf 16174669997) (lf 16174669997)) (node (lf 123709085556937) (lf 114358739402766) (lf 123709085556937) (lf 123709085556937)) (lf 139104664461493) (lf 9298122870339612098590))) (node (node (node (lf 13490004103) (lf 9150485879449511854132) (lf 13490004103) (lf 13490004103)) (node (lf 12953526455) (lf 1130512371275055172) (lf 12953526455) (lf 12953526455)) (node (lf 14967038111) (lf 9076897045045469675542) (lf 14967038111) (lf 14967038111)) (lf 3187075)) (node (node (lf 10256777044239291965446) (lf 117661166649416) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325167) (lf 6125057697579801018376) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 8560181064089500958776) (lf 132506789404873) (lf 132506789404873)) (lf 3211591)) (node (node (lf 3825524745) (lf 891797947497889800) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 7674593209172499939340) (lf 128106595147913) (lf 128106595147913)) (lf 140203773452463) (lf 7084324430306089467934)) (node (node (lf 1482805) (lf 1130534358286712852) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 7674593213570546450452) (lf 7986667591) (lf 7986667591)) (lf 140204444672243) (lf 109962706092076)))) (node (node (node (node (lf 80273610948740) (lf 98967723868206) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002839869819446395028) (lf 16845553686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248956272712) (lf 127553281785876) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 2039929)) (node (node (lf 94567463469188) (lf 9371810780636921724982) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564827) (lf 16846028880) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 107763145932836) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 1515669) (lf 139651667968076) (lf 1515669) (lf 1515669)) (node (lf 125358017413317) (lf 8707745983091911983112) (lf 125358017413317) (lf 125358017413317)) (node (lf 15772246187) (lf 108864805060676) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 11068532857727317475340) (lf 1130504670935449612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 5534689832924518449166) (lf 59928820162573) (lf 59928820162573)) (lf 16175177961) (lf 9150404802561591132190))) (node (node (node (lf 11074117765) (lf 9150485876150976970798) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 1130511269750145062) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 8560036930209727168534) (lf 1826971) (lf 1826971)) (lf 1121531563521933496)) (node (node (lf 783713206178758790) (lf 138550679928886) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 1130538762373087342) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 7305739406784581795878) (lf 15906676901) (lf 15906676901)) (lf 3260709)) (node (node (lf 1843359) (lf 139654889193596) (lf 1843359) (lf 1843359)) (node (lf 117661167575174) (lf 130851011411976) (lf 117661167575174) (lf 117661167575174)) (node (lf 130307900154029) (lf 9002947965552190685254) (lf 130307900154029) (lf 130307900154029)) (lf 3244397)) (node (node (lf 11142112669538808283150) (lf 698139315632504846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 7231871352502177021966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329415221) (lf 9371864810638310735902))) (node (node (node (lf 10134560903) (lf 9298239972726016966702) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 1130512370469748792) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 7674737329858134196246) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732)) (node (node (lf 3556941843) (lf 139650862661696) (lf 3556941843) (lf 3556941843)) (node (lf 8523341879) (lf 6789041405042750504968) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 9003056034351061729318) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 56628003266567) (lf 698139315229851656) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047028805) (lf 7231799293808627335180) (lf 7047028805) (lf 7047028805)) (node (lf 9298240007367613317292) (lf 134154378182736) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3187075)) (node (node (lf 16107552940) (lf 10403037198) (lf 16107552940) (lf 16107552940)) (node (lf 123159329734856) (lf 6124994653782087483412) (lf 123159329734856) (lf 123159329734856)) (lf 1117027414004498612) (lf 8855220876281263800364))) (node (node (node (lf 1006739467) (lf 1474612) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184565) (lf 1130533261996294212) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401457348688) (lf 7231871364596804927524) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3285391)) (node (node (lf 14429708439) (lf 139651399532616) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702584) (lf 8707601867903835865096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136904835899593) (lf 8560226100085774745656) (lf 136904835899593) (lf 136904835899593)) (lf 3162443)) (node (node (lf 7046897701) (lf 1130531058946473992) (lf 7046897701) (lf 7046897701)) (node (lf 128107132035209) (lf 101164465455116) (lf 128107132035209) (lf 128107132035209)) (lf 1144046262788374702) (lf 94568603549726)) (node (node (lf 64325255864341) (lf 747682760361295894) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 7674674278363839266836) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672215) (lf 112161729380396)))) (node (node (node (node (lf 4630585349) (lf 100067235512366) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 882795697320525860) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956272712) (lf 7231862349700968775702) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 66528440295481)) (node (node (lf 112161729912964) (lf 8855337975369133785142) (lf 112161729912964) (lf 112161729912964)) (node (lf 2056371) (lf 1099005862830047336) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 9002902910864219226148) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 1302683) (lf 1835104) (lf 1302683) (lf 1302683)) (node (lf 125358017388676) (lf 8560181037701221892104) (lf 125358017388676) (lf 125358017388676)) (node (lf 68727060930637) (lf 9076734940747651481668) (lf 68727060930637) (lf 68727060930637)) (lf 3162467)) (node (node (lf 11611234445) (lf 1130512367516958732) (lf 11611234445) (lf 11611234445)) (node (lf 130305886871749) (lf 6051207674188580175886) (lf 130305886871749) (lf 130305886871749)) (lf 1990771) (lf 7527136360068471586846))) (node (node (node (lf 13221798021) (lf 112161863598126) (lf 13221798021) (lf 13221798021)) (node (lf 135801968418967) (lf 1130531060959739942) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 8560117995003019984918) (lf 2056395) (lf 2056395)) (lf 1040507)) (node (node (lf 5435924489) (lf 9371846814931498893376) (lf 5435924489) (lf 5435924489)) (node (lf 16980123837) (lf 16846323828) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 9002839861568947552294) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 3557138469) (lf 139652339056726) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 6789041407241773760524) (lf 1646665) (lf 1646665)) (node (lf 139104396091597) (lf 9076843028238220197958) (lf 139104396091597) (lf 139104396091597)) (lf 3244399)) (node (node (lf 12819226791) (lf 882790748645785614) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 101164599672846) (lf 62128917192781) (lf 62128917192781)) (lf 13724918087124272316468) (lf 136350046027806))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 1130533261190987832) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510338079) (lf 9076734915458884042774) (lf 6510338079) (lf 6510338079)) (lf 14093884496544902398014)) (node (node (lf 12147925125) (lf 112163608428616) (lf 12147925125) (lf 12147925125)) (node (lf 12953575607) (lf 7231790284410349322248) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 130853024677926) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 100067236438150) (lf 738675560167014408) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436416009) (lf 9076473701182937939980) (lf 5436416009) (lf 5436416009)) (node (lf 69826438291503) (lf 135255500439656) (lf 69826438291503) (lf 69826438291503)) (lf 3416479)) (node (node (lf 1466419) (lf 747682760227078164) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653896) (lf 6125057704176870785044) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 69827109511255) (lf 7084369473998944649260))) (node (node (node (lf 11476787339) (lf 138550545711156) (lf 11476787339) (lf 11476787339)) (node (lf 516157) (lf 1130538759554515012) (lf 516157) (lf 516157)) (node (lf 843877) (lf 9002758795676143108132) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 100615985488019) (lf 9298167929425630068808) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028280) (lf 7305658325498614562824) (lf 175926223028280) (lf 175926223028280)) (node (lf 1080992019110461640) (lf 9076843020541638803512) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178841)) (node (node (lf 1400875) (lf 1098963530357309448) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 8781532961585907662860) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946281) (lf 7379508364282998194206)) (node (node (lf 99517816152213) (lf 882790749182656534) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 9002839851673342902292) (lf 135804653068487) (lf 135804653068487)) (lf 136905775308983) (lf 9371864818334892130348))))) (node (node (node (node (node (lf 1161938600137375748) (lf 117659287601196) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702591025317) (lf 1130533258909286422) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 8707745989688981749780) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310323383)) (node (node (lf 106507) (lf 139650057355316) (lf 106507) (lf 106507)) (node (lf 1564861) (lf 1130533262130511942) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 8560118002699601379364) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 7896026205551422750854) (lf 131955086458956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1459221259950293061) (lf 91268592222216) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 7449976939) (lf 134152767569976) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 11745452171) (lf 16845438984) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 8560226075896518934540) (lf 13758980235) (lf 13758980235)) (lf 1657386792527921232) (lf 9150395795362336374814))) (node (node (node (lf 4630683653) (lf 7379562416274619760686) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855654) (lf 1071946881670430756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 9002749780780306956310) (lf 1810643) (lf 1810643)) (lf 8121032761)) (node (node (lf 96217938911371) (lf 8855355989767643299894) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575925) (lf 1130534364192292972) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 9003056033251550101540) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858438) (lf 114358336749576) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 110016824881924623630630988) (lf 9003074065242245660740) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3178857)) (node (node (lf 12684992653) (lf 1130534357749841932) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 6789140487533087719438) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515) (lf 9371810767442782191646))) (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 1130537658029604902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 7305793441184017317910) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675216444)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 7231754255613330292744) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 8781532975879558823974) (lf 7449927751) (lf 7449927751)) (lf 3391797)) (node (node (lf 98967590576260) (lf 139654889193596) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436416071) (lf 7231790286609372577804) (lf 5436416071) (lf 5436416071)) (node (lf 130307497500845) (lf 134153707094086) (lf 130307497500845) (lf 130307497500845)) (lf 3277173)) (node (node (lf 131403384971407) (lf 1130531059349127182) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 9076689875064563744782) (lf 7583965257) (lf 7583965257)) (lf 139104933028069) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 105565196386356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288719541) (lf 1130538758749208632) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 127553416003606) (lf 17114603743) (lf 17114603743)) (lf 1148555359906676926)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 7674521149379438624776) (lf 12819292319) (lf 12819292319)) (node (lf 7584161865) (lf 8560172056890246201400) (lf 7584161865) (lf 7584161865)) (lf 3293509)) (node (node (lf 3825524773) (lf 1130504670667014152) (lf 3825524773) (lf 3825524773)) (node (lf 110514274869385) (lf 8781388846397831544844) (lf 110514274869385) (lf 110514274869385)) (lf 132507192058031) (lf 3408255)) (node (node (lf 12282388627) (lf 1044920335634071572) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 90169885884436) (lf 1761367) (lf 1761367)) (lf 69826975162455) (lf 7896071249239915102252)))) (node (node (node (node (lf 1138823) (lf 9372026947921477763116) (lf 1138823) (lf 1138823)) (node (lf 6936804533563976614036) (lf 1107970730551590934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967255) (lf 8707800032884510294036) (lf 8120967255) (lf 8120967255)) (lf 9372063017957968363702)) (node (node (lf 5167751181) (lf 7379562420672666271798) (lf 5167751181) (lf 5167751181)) (node (lf 2056381) (lf 13288824902) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 7305793448880598712356) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 1515671) (lf 131955086458956) (lf 1515671) (lf 1515671)) (node (lf 1459221259950268420) (lf 7305793433487435923464) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15906726059) (lf 8707755023276515573828) (lf 15906726059) (lf 15906726059)) (lf 3318163)) (node (node (lf 1417261) (lf 738675560435449868) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 127552744914956) (lf 59928820162635) (lf 59928820162635)) (lf 16175194345) (lf 100066161770526))) (node (node (node (lf 11074084997) (lf 7527172397661583638574) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091751) (lf 828753601303609382) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 7231871356900223533078) (lf 1827027) (lf 1827027)) (lf 136905641238713)) (node (node (lf 95667109314694) (lf 139650191573046) (lf 95667109314694) (lf 95667109314694)) (node (lf 499765) (lf 1099009161364930670) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 129753378816036) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 10671546511) (lf 139654083887216) (lf 10671546511) (lf 10671546511)) (node (lf 127007083520135) (lf 9076842994153359736840) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507057873069) (lf 135253084520516) (lf 132507057873069) (lf 132507057873069)) (lf 3309929)) (node (node (lf 8707709974640019669132) (lf 1130538755796418572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 8781388847497343172622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224480056519836713138) (lf 112160789856286))) (node (node (node (lf 4765048839) (lf 131953073193006) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 882806692436803640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1024093) (lf 8781532967083465801750) (lf 1024093) (lf 1024093)) (lf 139104664527037)) (node (node (lf 14161436819) (lf 131954281152576) (lf 14161436819) (lf 14161436819)) (node (lf 8523358271) (lf 5534662808028219293704) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 8560226090190170095654) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 1026919682631049348) (lf 1130480481410842632) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436416069) (lf 6051207673089068548108) (lf 5436416069) (lf 5436416069)) (node (lf 8855504637150434525356) (lf 127557308317776) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277175)) (node (node (lf 16174817455) (lf 1098963530759962638) (lf 16174817455) (lf 16174817455)) (node (lf 132505178579145) (lf 127552879132686) (lf 132505178579145) (lf 132505178579145)) (lf 1135043461982863588) (lf 9372026940224896368670))) (node (node (node (lf 13490004101) (lf 9298059832039456702516) (lf 13490004101) (lf 13490004101)) (node (lf 136902151184567) (lf 1130517868833275972) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587295) (lf 134150485868566) (lf 17114587295) (lf 17114587295)) (lf 3195139)) (node (node (lf 12282159251) (lf 131954818023496) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 6789140484234552836104) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915977) (lf 9002902921859335503928) (lf 136904835915977) (lf 136904835915977)) (lf 3227975)) (node (node (lf 7046897703) (lf 1130512367248523272) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035269) (lf 9076545758776975998988) (lf 128107132035269) (lf 128107132035269)) (lf 1144046262788374758) (lf 7379472335485979164702)) (node (node (lf 64324987412501) (lf 1130537656821645332) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839052823) (lf 8560036929110215540756) (lf 5839052823) (lf 5839052823)) (lf 136905775538391) (lf 7896107278036934131756)))) (node (node (node (node (lf 1089541) (lf 7084369475098456277038) (lf 1089541) (lf 1089541)) (node (lf 9002857884217955877012) (lf 747687708499165220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 189122443133000) (lf 129752305074196) (lf 189122443133000) (lf 189122443133000)) (lf 66528440393833)) (node (node (lf 112159649513604) (lf 109963377180726) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056383) (lf 1130533264412213352) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 8560181053094384680996) (lf 7315726437) (lf 7315726437)) (lf 3211543)) (node (node (lf 12416360585) (lf 9372026965513663807564) (lf 12416360585) (lf 12416360585)) (node (lf 112163609419908) (lf 9076680864566774104072) (lf 112163609419908) (lf 112163609419908)) (node (lf 9224444023324234301610) (lf 8560226106682844512324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 11068532865973856059404) (lf 882790748511567884) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 6051198666989325418510) (lf 59928551661581) (lf 59928551661581)) (lf 16175177937) (lf 9297978755151535980574))) (node (node (node (lf 13221601413) (lf 9298059828740921819182) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669463) (lf 891803996086911014) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 91269531746326) (lf 1728715) (lf 1728715)) (lf 136905708339384)) (node (node (lf 1006739465) (lf 109964048269376) (lf 1006739465) (lf 1006739465)) (node (lf 1024061) (lf 16846274670) (lf 1024061) (lf 1024061)) (node (lf 16443547845) (lf 7674674288259443916838) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 1843393) (lf 131955757547606) (lf 1843393) (lf 1843393)) (node (lf 126457260597382) (lf 134149546344456) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104396091621) (lf 9076734941847163109446) (lf 139104396091621) (lf 139104396091621)) (lf 3260781)) (node (node (lf 11142328842320922066958) (lf 1130485979371716622) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 8560036925811680657422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727597867061) (lf 1294366))) (node (node (node (lf 11208302727) (lf 9372026949020989390894) (lf 11208302727) (lf 11208302727)) (node (lf 3825655861) (lf 936849887965347896) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 8560181045397803286550) (lf 1826911) (lf 1826911)) (lf 1139548160517701820)) (node (node (lf 3556941829) (lf 9150548936441364922432) (lf 3556941829) (lf 3556941829)) (node (lf 4228243487) (lf 8559928836122088685576) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 9076843010646034153510) (lf 16577847527) (lf 16577847527)) (lf 3473729)) (node (node (lf 10847144912193109417990) (lf 1130484879457419272) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899512329) (lf 7305586270103599759372) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 135253889826896) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 131954281660588) (lf 16845488142) (lf 131954281660588) (lf 131954281660588)) (node (lf 131955422757064) (lf 7674521155976508391444) (lf 131955422757064) (lf 131955422757064)) (lf 1135041812513980596) (lf 9371729710346070769708))) (node (node (node (lf 5033287691) (lf 117659824472116) (lf 5033287691) (lf 5033287691)) (node (lf 16711622837) (lf 1071964473856475204) (lf 16711622837) (lf 16711622837)) (node (lf 15101321425) (lf 7305658340891777351716) (lf 15101321425) (lf 15101321425)) (lf 3293443)) (node (node (lf 12282159239) (lf 8855401035659521736776) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 9002749773083725561864) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803273) (lf 9002947957855609290808) (lf 136905372803273) (lf 136905372803273)) (lf 3293515)) (node (node (lf 7046733833) (lf 1130533257969762312) (lf 7046733833) (lf 7046733833)) (node (lf 1044949476249747652) (lf 7305793435686459179020) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1144046262788341934) (lf 9371720695450234617886)) (node (node (lf 64324987297813) (lf 1130494776001740822) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 8560117993903508357140) (lf 135804116164807) (lf 135804116164807)) (lf 140204444672183) (lf 112161729380396)))) (node (node (node (node (lf 1409392645) (lf 100067235512366) (lf 1409392645) (lf 1409392645)) (node (lf 65424767508519) (lf 891802896575283236) (lf 65424767508519) (lf 65424767508519)) (node (lf 189124053827656) (lf 7305649325995941199894) (lf 189124053827656) (lf 189124053827656)) (lf 8121147449)) (node (node (lf 1171471) (lf 9150485880549023481910) (lf 1171471) (lf 1171471)) (node (lf 1400987) (lf 1130537662458789992) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 9076689887159191650340) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 1269907) (lf 1966192) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 9076689871766028861448) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 114362363281476) (lf 68727060930605) (lf 68727060930605)) (lf 3195235)) (node (node (lf 15906218155) (lf 936833944040112140) (lf 15906218155) (lf 15906218155)) (node (lf 112713566560397) (lf 7305586271203111387150) (lf 112713566560397) (lf 112713566560397)) (lf 7986913395) (lf 105563719991326))) (node (node (node (lf 7231862348606289805445) (lf 8855355985369596788782) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642742935) (lf 1130533259983028262) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 8707691947592964833302) (lf 1663131) (lf 1663131)) (lf 2072827)) (node (node (lf 149534520999944) (lf 112163071557696) (lf 149534520999944) (lf 149534520999944)) (node (lf 12685058221) (lf 16510050422) (lf 12685058221) (lf 12685058221)) (node (lf 7449944167) (lf 101166210285606) (lf 7449944167) (lf 7449944167)) (lf 3457321)) (node (node (lf 10773348927599370608644) (lf 136355548954736) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453701) (lf 8559928838321111941132) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091565) (lf 127556637229126) (lf 139104396091565) (lf 139104396091565)) (lf 3285391)) (node (node (lf 11745419407) (lf 1130511268139532302) (lf 11745419407) (lf 11745419407)) (node (lf 6510223437) (lf 8781532962685419290638) (lf 6510223437) (lf 6510223437)) (lf 13724936103172250566708) (lf 138549069316126))) (node (node (node (lf 13355835527) (lf 8855256909476329340980) (lf 13355835527) (lf 13355835527)) (node (lf 8120639543) (lf 1071957876786708536) (lf 8120639543) (lf 8120639543)) (node (lf 8523604055) (lf 114359276273686) (lf 8523604055) (lf 8523604055)) (lf 14093884496544365527102)) (node (node (lf 98966046916740) (lf 8855355999663247949896) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575599) (lf 8559955857719852957704) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 126456052433063) (lf 1130493675550572552) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729796874249) (lf 82472767504396) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143666995246) (lf 135255768875116) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3506557)) (node (node (lf 3691421747) (lf 1130494775867523092) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 6789140490831622602772) (lf 5839151123) (lf 5839151123)) (lf 69827109511223) (lf 7379517379178834346028))) (node (node (node (lf 13624270987) (lf 139650057355316) (lf 13624270987) (lf 13624270987)) (node (lf 499755) (lf 13154607172) (lf 499755) (lf 499755)) (node (lf 876645) (lf 9076545771971115532324) (lf 876645) (lf 876645)) (lf 3514795)) (node (node (lf 118208171532435) (lf 9372026963314640552008) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223011896) (lf 7674593206973476683784) (lf 175926223011896) (lf 175926223011896)) (node (lf 1117020816129425608) (lf 127555697705016) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211609)) (node (node (lf 7181033515) (lf 1130537656016338952) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249747592) (lf 107761535320076) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856946257) (lf 7527082316872943042590)) (node (node (lf 134702322573477) (lf 1130511268676403222) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 101165002326036) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421719) (lf 1409068))))))
set_option maxRecDepth 524288 in
private def p22943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b0e00980949d83136419b4ebf8a16152a73cc4b31cf136261728d889d7b015c7314ebb870e0eca115c22b0549020e1c3815b038206ec0df849301060eac28b4dc7848a371a34dc66f0dd903ae34d80ea9d7308d475bc4df02bd3ad60b18161045606f2759c49b06193ac66c682f49d5f387422080cd07c93ab60d581da9d570fbc4734ea980c60cea753c2c105490596030824502c93a961198db09cef017c19d4e6389be398a3abc0651b850ff61fe8e768e77018c1ff83388e3f157c242873b0eae1c7a703c45b1c0d3a8e2c784fc8e671d5c3994ea1806201c274fc4a30b791cf63a6873c8d9b1d9436682849d3b0c0c0ed4e9b818e3a6601380d89d2f168c3064e958952142c2c4854e8ea312442b9470589a60db419b46e18bfa0932368c02708361bfc38187570e1e1b843a8830d090217aa34dc69b0da21c12749c5fd080d3a4624485729d1f134427d4e8d886e10c42004e8b87de0c9a744c027018e0c3407586df0d2b1d5434a4e878066037a742c3f10bd539e601b8e789d07086c0754e818dc21d5c37f841e9cff141c2944e7d818e03aa73dc12f015937b60df8dec9cdf12a47374e7987560c621d4c3a9073e110273bc3f7088139d626383249ce717b42494e7180863962737c59509f539b61b284fc8e931d5c38f8484833f152c2a7864f033d1b9e3a486e69cd7134c1b28e69895a13fa733c079015d399625484fa9cc708d40b14e618a1615ca6e5c5891b95393e727854a9cbf1a7c3544e5d803a393272dc4d51bf5396626583ed064d395e0e08dec9cab00ec08d419d834e06741524e539b661bb2728c4310759393e24885ce9c9b128c18644098c1e15ac2494407880e10bc2044dc980ca3722725c5a3096e124a724c6990de1391e26583f5064d093e26e8059067109361268291049d3916255862f09fd390e2e781e50aa91a6639f86988433017c19b421584320a2410a4d759aea04aa6d8c0651b61390607a846d08091a4e215842505d219922ecc5f70d25174e01a81468aab176424585d28aa3155424485509c7f0f3422883b68d831d0c36042318b6e234a116c231045a0a9271ec2e5048d38ee71d8e3d1c7633d271ec6251a9538ee313862119ed026603c809882cb137c0b24e39815e060c03c81ae8ea7114418e46cb8ea61b2a71bc60f0c1a09142014e3580f202b2719c183002938c626683249a0b18843138d049c5f013c19346b58d6a1d1e39f87469c5b07841524e2b89b6124a714c6eb0df1389e24986430b521102712c4cf09f536ae6d5813e9c470b2c17b46eb8eaa1baa710c42d087e0eba70ec6431c39387e24d83510615067e0cf82a49c3b16942204e1b81ea11b4098409d88de0bbc333409b8136002c04e4e198c8211ac30486648e030b2c3804e17855a111c22c8e1588ea0bec709c7170e321b62708c64105c6199a32bc4550cad383e31f86550cae168c25884929c1b00bc25c8207029919c601d83168cdf001c338866e9c1714441c54e0180c63802704c6410bda199421785ae9c0f11d432f8e058ec61c42701c0011ba138061ff8dc49bff12b418a4dfd895e13f26fdc23302c537e613886368d270ba433146798cf21a4a6fbc4e102c137d62cc83690a0137ce10680de9be311c409c4def89be18da059c12f016537b626a8160816706fc0594deb802602b26f4c1e9054904a634181289bcf07841244701855a0bea33ac6750e02106a334c6410cd1379601e80149bc7073c09c4de189660e9c18e468f8eae1a3a4e6c2b902711d2633c8748939727344e584409bbf12ec01e83189bbb1c3c3734ddb8b320762359c6ff0eae1aca6ecc3e70835375e09780b09bab0da435cc4d3066d19ee33d86b89ba7048404141bd837a06ec1524dd188363694186472d8e5a373e39f87009b9b01fc05646a783ea220a341c6830d4d372e285856e9b93138419b4dc789be058a6e2c4dd067536b66d684749b87138419d4dc189c205926dfc451079a0eba6dec6e50d231cfc34847358e9a1cd26ddc5a30b9d36e622883ae9b6f114c1608db58c7e195a6d9c7570dc136c627081629b5f1a7c38946838d061c4423a4dad8eb61c4a6d5c6e70e1e1ada6d4c4550769369e28c85869b4b1b843ab86fe8cc719043314da38dc21d5c3944da1823a04840564827859e0b644134d9f89ae15ba6cec4d109f1140e243860e8a03140424385029b37123c248856e9b33121c244856e8e831a8c3af467d8cfa1d026c5c2b31b15365e3b187589b1f0abc6c74d958532072235dc6bb0eaa1b7a6c9c3870881364631f82c30a92196238ec63b0e39363e31d844f0b6e191a060c67d0d1603026c6c6d50d3f1d7434f468d9b060bda33fc67f0d191b1e3ae86c69b17113c28f86489b1307846c3c181057e0a926c2c44f0245360e3ad86d490330b2c16488188e3b113c3234577896e0c6a2bac575091a15da058c0b1001e02ca36dc2f70d031a0436d466d8cda1c7424246c58e861b12361c7650d851d6e3ae875a9b03014c0564d7f859a0bec6bec12d1af71b4c6bcc7650d4d35de0968d758ed21abe38c86ae8ec71d943b14d73890a1c9c3aa871c9ae30bec6b7c7630eca1b4a6b6c2cb1ad70aac17d808b0db20494351c67f0d4535a604581250ff7030417fc69f0eba1a2217ec08b011a1fea13ec2ff04fa0bf26b3c4490556048a6b2c3850759) (q (ReplayFast.packedGroup 6 0x370c77b4083994602e402380570e9e1d3419e810d17c6287c5108c9706ee326c60f8b65006212fc76c8c9f09be05840b182e50476067404d809506220eac0418c990b3a125c77d85071ae53b662ed83f10c6e24a2751c0491cea0c8c1f78c24983312342a54be3808e015c6e14bdd9d46307a37dcda309d116266cc8e2480ef133c254858909f5011e5d980770e9a0cf476c836d06e6011c63b8c750092043460c83ef06461bb4378868f0d3204640898c7317ba3a6c12c8e7c86130fbc60c40479db201dc023874d067a3c2471886ed0dde1bc46d986fb0d32373c3a68373067a328c08681131dea249c2bd859506123c1c1e54309877e2f9c0138308924f18546518be3082e0f244934be387de3a845e984d117c613ea784ca1b0e993b6676c80769e0f0e446574ef7992e189c6424ed9823232ac3138c8c80ef1d3419e807706da3bdc5d28bab1db213340868b9d07de19d41934f03883e36941844ef78e9a01dc1b6833d1dee31dc024810d18320fbc19186758cea1bc277bc74d067a3c0c77b4f058b1e3892781c10d1c621bc46e78c2b1e030fbc20d4ef5823204340898ef5183a2f8477fc3ef1cf93bf625584d10c5213ea77bc74d00ee286e1b68ca080ef01dc50d8ba49b37373c3784b619cb20fb477b48e79b36184a03bc74d00ee0ddc018833d1946239c63c8c770092130419286eb0e4e3bec63d84b301722d841d5831c91cf04644734ef988a61942473c0770e9a0cf477c8c87192e38c43788699008e04340898c2117ca0fbc4734efb892e160c2744ef982de323277bc6f11b9e107203bcc8100ee286e5d6816f02322e9a239c4d9067501de08c8cab19461d3419e83671dee0434023816f0226306c50d8bdf018e009c36e86df0dca19ac3488dcf00ee01d474d841f08360abc224812508e60fac37a869c9d033a0436e4ef7992205bc6414ef5983a08746414ef39b4a0c1a755c451075935a60118d689c930a1c1284c9d8062323e25683188ebb134431684fe8e9b322c647874d005604343ae8b9d17560fbc026811302322e5c76f8ba7174a08742668e7d1c920c9a473c21d1cf91d760868c8f1916239c089874d023200ac76f875d1d5604346154be3895a12ac60e8c2711f3009c726475d983e321463b821d0eba1c3c64d81b3112e20c417288f88ebb32145f184ab042a1d7464e48e791ce015c3a68ef1805601c2750c3ed1851239e08c8c8b191e043408988e7174e2eb40b78ba491cf239c60d8eab1909239e75088e71de20fbc63b4ef1808a08740b78c9717ca38c41f78eef8de21a6473e4ea19d423082647cc8b191d3bae42180e7103923e647c81c89dbf015c0384c8f99460d1c6504b6389a218a474b48f98532091a44dc1e701a11d3647c810d19461d345b1889b17392d8e65188f90e9a04345b18ee702263b7c0228ca31d56323c5b28be3004601d41c980c7061219ac36f4edf81722d3a5b1cca311f21d340868b631dbd3ba602b874e9d470fbc1f88c9e96c7328c47c874d021a01641278725023209347518ee901722d8c0b78b609dd332a463c82231dd53a8e6108c1b1d4305bc60c474d8e9a01643918ea291f304347748b9d1d42226e44d8bad1dce3aac5d5489b973a226c5d5804d07de130419386f11b9e04645d386270835226e5ce8059049e1c945d88ba504460fc430d889b11f23bb6138824c9dd70fc444d4ee999163a840868ca31dbf239c76f80b907de2d3a76fc0b916c9322e02c83348eab1d54645861b190d3a866518edf1d423b9c1a38baa9dcf01643914ea19d42016465180b9068e2d92772c46f02613b7e6518edf00b21cfa771c3871ba53b8650f8a2108813b7e65183350e7d3b16254858909f93a8e1ad834f192138de03d839f1c15362e26083248673136419c4d698726387a3b2c6390b4618da3aec1f510d51d5630f862719511d3e0e084db02c11d361a78347191d1d0e34880068e7f0d6c1a38c968e4b138419c472389a60ce2041c1210105067e258819e8813135c204472189be38da38cc2b31ad11c5e263855e8e1f133c751464b8c76192a32ec63d0cb91c3631d8d8a8c8f18ec32346498c76192232fc63d0cbd1b761aa8ec48d4b1b7435246cf8e321b3a028c71900a11c2e38c87168ce71c3c33946778e1e19da381c70f0e051bce38786f28d7f1d0c35f468b8e861a2a342c75d0d090a163ae82848deb1d9437a46c98eca1b22384c73f0e9d1bee3a686fa87071d541c1466b8eaa19aa242c72509091c1e39184848def1c8424244238e1a108a37ac70708451b3e38584228d0b1c2421143838dea0e0a339c6f707050a16367828480a31a1402840078ce6001a335c66b000d19de33b80069dbb13641994e75809239d2738c34d1ce138c60278e309c37047470d46578c7e195a6fdc0611bf53b6e26a8dfc81a3047c06845af8c8616ba330c6410cc1199632086648ccf190433345178c8a145a32ac63f0ca9194e31f86528ca318fc3284131823a04c232cc63f0cb11c7615b871c9b8f01846e3473b89ba1cea72dc0611cb537b602e8dec9c330ba470c409d8c8202726e0c0651b81364622a8d909db301240278ba49daf0e8c18c4ed585320a4c1244ed38af615ba768c5a30c25080610082a49d9f1384766c057037e0582765c57d09d13ace1aa8eb29d93137419b4ec780b20cda762c0271d65) (ReplayFast.packedGroup 6 0x129c4f38e990cf21adc045813e9f5f046408f81211f6229647d68a2302ce3ebc51d4fb18232047c0908fad1f6205d40b58faf145d3ec608f8121143205bc50b8faf80ae0052775c1b31dd61de2747c62d1d1d3eb60178f469f5716542548bd29f53135c2b94f47834a3d1a7d3c4af124d0d161a283249f4b07240ea4fa3823e048403280149f43071405840b5837e02d254cce5b09aa10d421d806515313e7e231812c816b048408e805d01693e7622782b70c913e5e2cb8435085a11ec7cb4f9b80ca37da17bc44f05ed3e6603284e11d4a2a6619d89c39cc610124cfca2702ee2a624c4c989133e02dc05c8970933f253405d899e931325444c480bd13853e5e08e81389f1f1d0c06c40778a16136c14a829b09523e3c03b8e2b0be2092a410c4a909f91e4e3c980a510413e06259803106e23e027cac0fb0bfa092a7c9ca7714be39347ba8aae9f2317042d74f8f89520a6c21d850b00ee124c317862d0b5d266e4cd89ad008619d27c6c62f09f53e2e146829b1e1a3dec01c82129f130a3414d84d509f63c347bd81630b9200e413582129edf00e47b74f87899e15ba7c2c4910aa53e0e332856e9f030e8418c4f7f811a1faa7bec39706b20c2a4b4c969007a00c44ae496992d200bc50e4f7b823e048400a4f79859a0be233ac3ed0cea39627bbc4e100ca3a2a7bac207029114e604781248a5b14b429c84929ee7191428884409ee30f3c18983808d0b116c31e84490d093dbe106814e9edb14dc29584929ed717142e684929ed3123c24385d49ecf0e041bc84d306753d962248f629e2f0b5478b4daf88923d8c13fcdaf08e9066621b8431080906560cc827f03293d8e159808b02493d8622d845d0f4d3d7e1ed83b086a70d4c1a88b3086bf347c58c835f1a49390e286838a98f7390c1074af595ea32940b88c7a9ebb12442eb414f8972053a7adc2ed1eb317d47a4c46b0cc9227e2b48f5490db18247a44859913e21b412e8858913f098c12a889e9eaf119c7aac2ed0ccd3d4e6b7865c9ea3114c6da4f4f87c603427a6c2bd1b693d2e21384049e9303ec1254f47896a052a790c0d31e413d1622586488b5316a41f24f43896a05227a0c5f70cc93c5e22d8f169e7f172432a415982b238f279ec53b0a5e124a792c45f1e493cee167865c9c4709847114f2d85863cb279cc5590cbd3cde21883b29e6b12cc18d42f785ee360c3244f33886e0eca798c2c308a61952797c6cb0d553cb62298f1c9e5712dc18c4f2989b6057a793c7490dd93c962ee865c9e4712d40a64f218b62084a113c153044d3c3e2458f0e9e3f16dc4354f1d8a7e36d2473c4d711cd35de16d8d770cb93c6e26e83329b2f365c3234f198bd2197278bc5df0cb93a866cc8ea09e2b13747634f1389720522788c38b08813c3e248854a9e1b12bc0a44f0b80c60cd2784c68b0d5908ae172822b039137460138dd09e0f12bc780c02f02953b9e1b68ee69d4f17542e781e11d4d3bde17786649deb119c3324ed980be3b0276bc58d09f91d4624787509d6b006c1ab830c9d471b4c17d4ea1899e13f2736c4ad1cd932b625d8cac8b4f169c0f54e8b897600f45cb4e83806e0c5a73dc4bb007a0c720c6c5130319399e06483e49caf124424485d49b4706fc0ea40b380c202ca6b9c039041a2ec2656c03d0635327e6d1830a993706fc7334c9980b639ea612c4ad06de3092614c03b0aed309601b8ed6983f08140a64c1d80c61ae260dc4a70615080e269820297c716641b784fc97c30e1428b4bd389a613f2117c1e10495080e1b4821883f7080c75a8487029a052c0fd819b037a0a94117815c840706841018146976312e40a64baf884a10125d5c487066d2ea607880d0974f12bc0a54b9d87de0d1c1934b9782c605840a68d8902952d9e25d814c94370dd4493c59909f92416018837100e1210e25d814a8e9b068c0a5470580b21c1239ec5eb07de19d234dc0c700ea007c34d85ea8e2f009c06387431d351bbe02c86b88da301641b68070876f00c41b9807087630ec421483b681070fbc7504047808e015c04186d11b862eaa368c083008e1d3419e86d1175e131c0868b9d009a0fbc2f586f10d32015c0898119172e2e9c73e821b0442058c26f8bb08da3015c19e84db02c6086c089810d172e2e7402683ef1cfa1a6437885eb08fa13047448bad06e62ea22f5c04d1d1511fe2e08492883b187c36843238b3e39342f587090dc9020e023808300ae13540b1821b02c206c43a683730226043450d8e57067a0124191841d00920cf475186ed0dde1bc46d9873d0d3211fc1f78e7d17cd11fe6128bd30e2e009c23f830c883b328c1e4857b1d462f8c37686f11b66373c493841c8eab0fbc60d4323983a2f8419183ef1839020e08c808286473bbc19140ed83c2083a041c04700ae044c041831f0e9e328c3a6833d06ee0434076455f89be0582076c0491d461bc434c80ed190e30845f283ef1cfa086c110816309be32a2076cea30de21a6402480ed0eaa189c26f8bdf1836058c06383ef1d0503b605c890509823a8c37587270de21c246e786990dde1cf4274847f090203b40d8855f1e023092076c04902c2057426f821b16ce0fbc07680a510852d9e6148ea10bd524161e085830b0232b46128b6707560fbc4824be387de30aa510c18909251676258863881070464041804700ae))) (q (ReplayFast.packedGroup 6 0x208670984748e9317243294747889e04923a1c5f50c651bee2a486568dcf023409246798be639ca2f2c2ef08de027433285651ce514161778ee4874f0e741d38440887f126c72e86210df510761b58ef0874b00ec18e429f892e3b2a14dc3730ddd08ce02b84df1d1508862588e4e835b10d414a866681cb043420240b59b5a1922055c035035901de55580ab10ee01dc4fc80e5016a155c03b81a51e8e00242ca829f052a36847d240e580ee165425480e509a23a3c27d895d0c523d1c01c8232816b165421a8295016a142c2678f82816b01dc43b84a914822864559816d1e8e069411b8a5f002e052453b8f7503da0d5c5578f930b3e1864373407790ee10fc216869b044201dc05a806506ca0da47d18a9914be05cc5138035075e285a05ac22100ee039434d83a5087e02d421684350876272c14d887680ef13543a781c100c201dc0af429b816e2692110c2210952165426a84fb0c2a1a6c19e80b510ee0a6c7a381a5007200d411b80090292058c50b826b1c423e2c1b48629133602dc4dd89d3138226f44da84c507da107214dc4a90b2a135427d869b016a21dc14d8e8f0a0a01946d885fd0675141607283a50a090a6e515843509aa10ec14d80651b620cec07d840485372a3c254859509aa13ec43b80b50d3605cc072861513aa010c19e811d016e0e944d6829b16c20c0c6f843a5835619e404d8037074a0de2110c4d5016a21dc10d8163001208842f289d3016e19e44d645e58952165443b84d50436057c0e0816300123d1c21a843b1b62018420184fb016a0a3414a842d1d1e18a432a86670c2612442a681ab0a0b0a6c0b989b9016e263a14dc9bb016e264a110c0b5087e10d410d84d502be07040b180091e8e1a6c19e88770b2a12a414a842d0876176c3348221139602dc33c89a48443135410d816300c201046d887430bca284c26285db04422a3c72386ed14d2135414d843b1f1a16bc5158abb0926129428287488e8710d421d84030e862a3c1fa892a8e8710d421d840314020fb44954237807a3d1a119c0e5051a0a6c4ae8213034a3c32055caab01ca047c08e8821015604ec25a8f47034a00e47ba8009002e00f40a481ed04661d0c4b4897312aa25f424d8355061a188437286911b9e1d1c74d8e9f12b2167c4c082371bb2041a3a1c743129a043c501494d82e2043c4fa47438e86279c54e8a71094625b23a1c17106c227745228965146508ce55580ab096a06940a481ed10423dd47a3803d0072002401a813b01ca08cc05a8e630e8625344a889c5136a273c4de836112cb259472e494d940627f4507894d141525b675a89659b7a3a6a4a8c951016e26b24a8c0b7134226a44cb894d86c2186c72e859f0dcd1d0e00b896912aa25344ac89511d36031c03a80450e8502ae055887781ca2612055c0e5132221dc055800900ba278405b8679134102ae072899110ee02ac4f080b701762684549896183560e9404d4233823e10d421d811d00c2371c1198ea50802041a43bc17701ca2644410887712c2002401b898f016e02ac4dc496182ee03944c8811f0242005402e89e1016e19e44c7487782ee264450e8877022a276a43bc36102ee10fc21a842d08761b7436f86e50dd6373c43b8a291cc63ae4032805d03823b844f08e75133d21de1b08e710c36287c20d8ea507e227ca410c0e512c221dc4108a2290ef259443b897292c3039444c813b1e8e069401c803500121d3c4b085971b4628bc4b4895112ca25544bc897309361b7431383551ba21b7c1f386eb1cea370c4b64a2f954605e45344961913202d44c44899913225cc4b0816f12c9285e0d284b50b2a3e242a8495d942e25744b0816712c919e60908678943329040b48a2693f328ac0b48a4a932327e44c889728dcf1b9c74f49e1938a05dc4dc48999132278250bca1902e605b450b4a19945e05a450c4a2394b205dc50c482182f220824fcc9f9147605a451149f982e205dc50b49e194b205c4517499192c205ac4ae489982f205b451d487782ea05e44ae482192e605cc511469b8b2a135441040ab824204740df80aa8cf306ac04a41ad896a06b40a540e5821a044c33c80e511320464072869b051a10d414d843b1dbe01c40298059080626444f089dd146e0fbc7d6820f142e07c443b49e1932210d421d840302320a6c14a824702ce12a414f8295023a3eb438789b903923bac513499193ea059c7d689f28d37226476f869b145d226608f81210e2f01b400a469b93f2012c4f08435087601c402980591376100c52983ef099a1c5c7c08e7914ae264c1a3869a8e2f293c1a088ec81cb046401885950e2e03944fc8a4f145e012c0378fab1042140452984d10c2a0d0433a8a648e2f165425484d500de13f2072c43b085a00c4015828d05360464017820f00d210fc21a8295048e03944f98a1712d208740378fab11320d0477040e5823a059c4fa89dd146626440f8885d0f06039404387168cf304647d7802f0cf237dc52c8a2302ce28ea6fbcdf702ea05bc50b4df7943205ac5174679805600bc01880170cf23ec44fc89e100123ba452f84bf0062293c00b8eb306aa1b7c37586950bd6294c6fb8db11b8606fc10d83e713763ece0228e7c9f630024017806902ea27cc4ed89690936189c1aa8dd107ce0fbc6e18a1e8cf3280c4f38a591446268406381f114e2) (q (ReplayFast.packedGroup 6 0x19526c2c2c3054927864f08d84a03312d42a54ea7896e3a9a0bec13b02f9405e04881ae9cbf397c5f150158b4e02be0098011015d1d0615b87409da318dc7688638a0271dac32f50118026003404b500b854e402a807c2ab05f53a8e1558ea28ed70adc3b3876b0db7071c36d500d8bfa18da805c2cf04c60be2804c53d0ca1400622a9000a00f02740e280f30a0940162d1860ea00714647a650018a86171c328447f88aa195c32a85310a8611fa7ffc4d309253f2600480ae9d870b9c7e44e8780663b0c7434f838b463da430741c7856e3e0a03ec2a5038e01f276ac4af029906e60dd8ed4836f06e414081b69ffb17f407d86e11f36101a7fdc5950c6d3fe61ed8ca29fef12ac2eb49e183ee1c723a0cfbb0e8227824fac2d313e93fd62db8b9c9fe73adc79486689f9705dc67f4b67807a2d9a7c1c69f0eb636140fa871c97770ab47e582f496e702342dfc44f056e3e0c3a345bb806a2ec2240c5bf090216ea584cb73161202dc5dd4a1f8ad6287a7f8c4db0add0dee71a805f00a60dea7f7c213007208427f6c46305b604aa7f5c02b1dbd3e7e16d8f9e933f0cf44cf4fe9891e13ea7f3c16f160d3f96195837e9fc73e347f0c4af095608527efcf550cc611ac26f86109e5f11ac33442259e5e08927eec20f1e12052a7edc0531c69153625a854c820707842e585c3139d03f608180fd002929163218a449fb300cc01a8214831b0b0479f407d80fa06327dfc4550cae14c47df4fd78b46140c2e74fd587c611027e9c2a905f537061738dc09adf35bc4a84f4185d23d02784c20f0972084a52cc211096a29625b0cf09017d065e5b081969fa30b3c17d4fcf8bee092a7e6c4f70c713f2e6c1871c9f9311b408281309f13137c3074b9d973a276a0c9cb6103253e0e3528f8295f7022c7c44aed95f62bb40ba8b009f8f2f842494c9f872e327a56ac0bd15a93f1634e82d91af229027e1c2ff01891cae39a872a9f8303dc0ac4fbf90ee027426b8e0e9f7b135427d4fbb856e1b9a7dcc2b71b093ede1f085ef0b8629927dac10d080d3ec608582129f5f371c5114fa583c2091a709c2b7089e384a7c1c7610c953c660708f8293ab3c6458349b193aa261405b89b09f2729ac552817514593b867708b749f1f37dc2b34f8d89f6389426886629f1713443074f898e8e0bfc05f4d7588c20b6c4a880e71ae907f60fe82a49f07034c08d4f75997e2c1c0b98c809b4f138c6d34f519e523adc3314f4580ae157a79cc05702c53c862fb88769b0f0bac6c34dc18bfa0414125444b88960e54324415d9d6e37040ae8061080d3c6657c816b16613c3615686469def0b047404ee58a7e1d22505c2ab1415270615f89c1041d3b8605b8b0c9c430aac71086e69d2b3a5431c4ecb849603cc09c4eb989ee0dfa75ac6790cc93ace15582cb1d472abc3734d7f88c235fa748c08d0ff53a2e14981ae92cb0aac4b24e818a7a195a739c2ab0dcd39be2ab85db144539b62ed86329c9f37242034e47884e10dc1da4e2185922aba709c6490e821d1a703c4251e6d37de32281850549376615f81430b960842520c4631481370e02980709b7b044c10a4dad8b86084a6d1c5cb09e218e26bbc1430b960852682c0c10d59327639d811a8d930bd46bd812a844f1b24361815304b6089a141c2d7025908a608f81e31b0d06d60da82830451029e05480a69937050406e82149837334462f821d19f12f8e05282d7142d2e763a0871c96c31b043504227844e0a0c0da45e5813a15842f24ab38b9e084a557cd8d05f52aae6bc8ea2953b038408d4a99890e3a4253bc06102c129c61888a2e94d302b40e440a7814e0052532c1e50b5d297e0f28a598422084c01c814a943b1924500ca010ec114e60f180148a4b0ad422585250c921d7c35185388c0f181c50e4a57945e0024018833b06fd19fe33f86d88c030bb432086070c0228841524a53806a2e9a527c05f06f9017602e8e6282f705440bd4a4b9b1a09f20bec17d035d29160f282a4948302940964a3b8916121c3084a37854a06142494a33806e0c72517c38106ee016419d4a2980ae0572513c8771f520272511c46f05de19a250fc56d092528763008492943306145f0468d85921a3250bc4610259283e166812c94170be436a8a038d3e1b9a500c68105f527f60c2851693f3094c13e474d806a1d324fac0e713e7118409549e7886e0eb24f0c51d1e8927762f8856293b7113c7b149d383c203cc125470d8e1a113c3a08f62939f124c4e2c56702b609224e0c299035d17ee0d7818103b1159e2f885fb0925158e2b18567092526f631e8e06887f0d8421f49bb86aa3a021a2c2d91e710a7e25f829e8087010c1a2486d85d221b24dcc4631aed26d62568be2935b01345ce49a9804e0c324d2c2b30a712566231895892a30b544a8474985821d223a3c2b70e8d268602e8c9a883b016420e499f8052306a4cdc4d31cd9265e1ab8e5c93271354737498f8c3634124c0c4b70749210e01e884292fb0af47a8497986e63272392c0650e4925b616d8d790ec6118c4ac812b0bb603842024969888a0ef423a4539889a14e24b2c44d05f2363429c495985b619724aac2b7089e1a7c3ad81231e421c724a8c45f1e31253622883d108f51b9e22686e68ad315a404e40c3825a3c24061407580ea007c7c7492b9c0a197243bc46f1ded) (ReplayFast.packedGroup 6 0x6d6167845f1ea63f42069c017095a12a427884af09ea18b431485db0d5606d4362821501a61fcc40488b904b622742fe85f711ee1fc447f48098c5218b425784ad0d8a20246de87de90130d041ab84f1002e1fcc467825b116218a431684f5095e1b1410a85fd03c2084435684ad095e201c8448b208fe71eb427a84f111dd1eb631684f5095a1eb23f8c45f1e761d9c34f8fb88d8b13c444084f509e21b1447747d999d207cc64a47ad89a21b2c6744789895a12bc64a8ca106ae3b9c57c46c589e2005c467862d09e212b400b84f50d8a134413086cb86820d5c5868ec719e51b16467826119d11aae3a4902d0ca640043288453119e23bc355826111011aae35582c91012259448746ab916217f435686ab0d8a2224206888a8d8b04f440446ad850e0a2439d8725048d06d62788940802f005c2788629095241fc4a0813703690f761a08cef07ba2fca355cc8306823212169cccd068233220dac62909ea12a400b81b520fe247416985f520d90f760fb888485a712a400b862905a641fc4a342d389e218a431684f50952005c0da83c705a60f6c67c42d38c5213d425784a9002e13c40da83c71ff218a431684f5095e12b4254801709e206d403583c702ce1aac169908b03e60f7459b908319bd1aae15c82111b7a07843ef8f75068236c459042d38c5213d4254907f002e06d448e83c70bb604cc3c484490fb106d683f85db026e04cc47e87ad079211243ec89010bee17d445088fb05a6039c4fa86a90d5a1aac34f86c50d963d943f881cb106e02940a981b48fb3117423a8e0512b10b561cb81910fb1005e00b84f109ea0b523efd08f16311eae3d58af902ce2c323d5cf7516321c941a08b2085ab23bc2ed8137123a103449b85fd0bea0b52374c42f08f50b5647783c5088e250c16a88b08d6f419c77840178c5a12bc2548017210a2ccc843908319b50f0e01488330d6e377418740178c5a13c48438629092a13d425784a9095a147c3ef813703960e3448e87ab07862c1c3f9908d21060d04089810d100e080c20e86d1002e0c3c374867b17ce32346838bff03ee04fa5f3c83318562ecc6408b6919662f9c02581f5018e01d2419c13f02ce07cc66f4807994233340b38cf28f5713d424a84f1095212b484384e30fbe072c1c686150f561fcc779841a8fe712b4257862d192a33a40b381731992420c58c47ab923a11641e4844708ea1c4438a8d790cfa16142ab88330ab22f8c47a809d0f551f7e28f8137123a111c40383c90fbe1fbc22c8f5f010a0adc13f81248fbf176c2fe85f50fbe0b543f948078a3e247422385db0786103440385fd0bea1f8440682d585aa424622d892a9b5700a40f98daa960f2c1c1ab908f992a05cc6745087895a13c425784f5092a18b4314908f210d2c1e58c8af9161a0d040b38b211f362c1a847c51f0a3a04dc1ee891d079242366518d1f211600a46d5cdab061d422e6518d5503e633e2843c4f109ea421c09b83dca11300b476f5087895204dc48e83c91aa1336e6808caf02ce336a842ccaf02e63402841c4ad095213c427a8feb076204dc1ed508188a2394423d4ca199420d0464a507f857a194a83ec2791f9941ee22d82ad059e11d438887130e361d8c3ad86811e76191c17c85db0b62094c31a5079857a3a0283bc2ed0cc541d62698332a0e714c45f04f2585b63c92838c68104f91fa615587e8a05b0b0c81643238c320c8a05ac4470169205e16a88169d630aac7584825859e0b2c1648824a0df0acc0924e9381f63a4a3f4c2b30fd141b6206893aa0d713743094eb19d6204925d4c0db175141a625b831c850702941415067801e002404a506589c2124a519c3ab1465418e6e38400a0c305dc0b48cce8317062c28b492b925611d282fc45b1e75417622d82cf1c291fa615b87e8a0b732b40d183b0a0b30aac0924fd1855a3f4282bc4b50aa5415665683b097530f8c5d4505381f63e92828c3c5077e2372827c4ab095e084246bc4ad0635177e2ef85e911ad413604688c2a0970b3c50050498f8e103c3e1493d928a103c49e504788aa0eb27c2c48b1f093de61558f78825311740944f01896a3c025d4c1e3175128de15f8a36a08b0f842ff84049b871a7c4d24c7389660c52519c4b314651e961488287042d1e563ca87a496170164334c02f00e1181e303866895df00bc6e14aed961631cc577816b02ee2bb2639cb0b02f205bc5764aef95de05c46394b0ba08a2c2c0b3817315d92c2e65c8169161541166438c7902da2bca821c4b70b9d41060f180db01a140fe29c82a49b07360c13e503d891e121c2e7405b80b6014c08d4a01855a2804786503ba07623423cac26504b61e523d2c7a504be1e2a417c3c5077e20ba81dc413116d40e610985a315673c2455950378022002406f4d8d934a36347e94bd1823a2f440985003885a400c03b5035847606f2815c3e30b55174625c85d097a30a9411ec23d20552e465c880b717a13b867708bbc9bd7016c6f581069f93002c7e440ad801600240564f8d895e3e32819c46b0ccd40c60b38ca297d32fa45fb816b17bd40be25c8492a05b15142e386529e273c4c7a18650a057032c2d5c5ab03d540a625885d6a04f046431b502582d62c8a520c2d91481408e1568648a04317bc1f08400a03f17bc2fc8f3ca03b137471346fb85861bea80dc2c30b82)))) (q (q (ReplayFast.packedGroup 6 0x15c4085814788162ad2085c6c5005e0104147829d053e15f473a85070e521ccc4a0810b042605340a38487031e068c766852913160e5c4df4941852e0a7412589b7037e28a2493c4c10082137c6e389270bd63ba47668a091cea26da493c62109820104379872f09d2249c49bc62109821cf2493cdc7120215f47748a089203153450348ff8b2223ba47ec1a30135183e321864109be08d430748338dda36cc41948f783460ed2477c6450c823fc2475c54d12ed20ce55e8a81106627c245cc039183d1eb652e817912ed1af62a68a96897b05c452341b1895e15342cc81b109f6134444e84bd0ae310e4219831f08022aa42b88d5e897b12bc44e86bd0a9a166471284fb09a21eb425e8507117229ec53e849d1ce2167c79348b9895e166427d84bd157a010e4cb86df0dd6010a44ec6430c7e173a3d6c04114f22a9c55a801d093e39c43768db31c9a26a45588d7313d906c60d884af0c8a190c27784928f572a0472e8abc8f2723ac2ac88e88d7b261c1ba81b18b3206c41eb45718c32102e1f6893884a3133c76b41b182ae10f4215854d061e0ed2020c041113a0cf465687ac82af10f421583af01560eb2020c89d005e010476a8b6702ae1eac5424157913a01045b3802f1daa0d043d58a728083227419e8041117222ec6ef4041913a01040ab88fd150901061a5804082af227419e8cad0f55010647b805300aa015c020889d11fa28f45028251036223bc266821d02ae1af434c81131dfe27a2128ca05147a271c14b843302621914320829d087223fc2c8857103b2135c13982511542102c52d83f5043e1e4a47fca05147a271c14b843302620a7421c8a9b0232091c2018eea91fb23dc02b8053067a0a8414b84af0e1e16640e483db11f704dc0ec48f7805e0cf403848b991720d3c1a08a82917329b41a38a6e913b0cf445c8b0b113923be08c8a5a917710f42158237005a0eca45cc3610c3b223c55246178c2a187430b8a510ba229ea458c5070afa14a2450c54d14e9227644e833d195a25aa44ec355111e0d5c4ba833d1615223e25788069117191432084d90b2215ba444c6450c86419242cc62714c520de223907a90670d0c47c45d18c8618fc2e848099516185c54645d1840e174212cc859111e218c12c88ba900f19143218ffe813300d40d180988a9b165c2a647f38c8a10f41518433085629f480e8a6c8fe300f46f940198032125c7be47df872e0c2a2a6c6450c7e15323ecc6450c7e15ec2be89770a9b06942a647ad8f5a25ac1a68a6c8f5b0d041ab896e8f570d2c1aa8a6c8f13043450246ef8c8a190c25d84928d9712741c883068d8b126c24c8a7a8d7732b41e68e7a8cd3015c33446b1840a174a303c559137916ee166845d1c29120615a851f01691076172860687bb0b042298f3e827f0094252813e8537081c2dd40d381a60a6c01d80310c5a13444da833d193a0f0e1e1834d06ba34e21e1cb27068e2c82194cf7502da059c57c429b81a60024268833d05360cdc010c0211a720d3c68a429b802e134419e892681a7005c268833d09fa0a6c069859906522c641a78b2686530d741ab8d1e8537005c26880d30536286c010c31f068e008214dc0d3002e134414d8d15069e286c010429b89a20cf476341b3870a0eca069c33d002e0c6a014c0170c5a134401480d306522c3414d8cf3068e06ca194c4d106ba0f0a069c62d06522c34069862d00520ca4586829b19e6005c1b984d10c2a13f420e805707b9107630a873d099a131c65f8d031e7227742af43dd997e133439e4329805218b4268832916ea02f41e1c9b519f10ca63168029184a33e405d8bbd1bda32fc0168169191900b60d18842805318b40148b0d005a33e405d80bd177a2dd46f68cbf02d23234187c1a314a500b600b84d10b3213f43168ce90c52341c0148b0d132e1b946e7802d002e18541b48cf308362c342cc89970dca373c1f78c451b8e32fc0b48c8d061e2c3400e8f0308e20ca4529814b1dc2002c64c432983463b840978dd7039604e2187c38d083e11c41ec4029805a18a43168ce91a0e005c2688615005206ce50d8cf8805306cc20d84a30dfe36cc1838e4d07220e4c0148d0116ea02ac64642d3899a38ba0d9c3e71dce33cc1f780d3821a3112016c62d19d2134419e86ca8043347c1a08d38802f1b1425684af09ea18b4268802d002e1f7c1ab83410f562be42fe81671eea2c840328162802f00b400b80d3095a12bc27a84950c5a18a426882d30a3e06cc6968c950fb2059c6648ded1fd63ba46e38f3917822dfc6958c530bfa01140108ee7027e345435883ef098e1bac19441b3802e034c169851f0a3a00b436284ad095e13d424a862d0c5213441a78341211a0f742fe8f39100e0f0c640873b00b210741018ec116d22ecc615804b1962008c10e81b309920c3c35d815687bb0d0424a8ee70f1236ac6a342d38d8a12b425484af0c5a13446948cdb0682015c0b18d410bfa3b9a016c7ad0d89005e00b87f1119218a431684af095a1b143f984950c2a1204314862d09ea1b143f886ef095a12bc65083dd005a3b7c40382d30682059c67443dd895e12b46508fe1110a09841ee8ce88ddf13d437746b5805204fa240c7df06ae2be45868b370052098424086b5027d1fce00b84f1031e076a3f8c01709e240b40ed46c589ea2392355caaf1acd) (q (ReplayFast.packedGroup 6 0x102c4bf4393821a0342185ca81008200741c984b9061612fc25187291df6046410244a3808200742058391092e15fc1dc81570e6636cc73f8d69031e026c4d5440b88161b2a1c9c30b005e052c0d1802f0296063c24b801d003201041c987f31332185c1ca829f0e5622c21c9c02f0296063c219842b0c8a10f4151901d097e125c00e8041072222c439c87331bba1ca46b48efb0c3626ba185c01d14e60e442bf85570a320ee40ab859b121d007600c8a910c3a007414dc0191521007600e8a9511162ada102c62110b1007654a829b040a0c2c00e8987072636cc251817914a2298c36e8d7313c5128e54a801d040a0a6c1858987072601042514393897e15f424b80410e5213a40b881791462222425c862114c50a6e102830b097e00742be849700820a6c3948db300860e4c25e896b12fe106c47c894f12ae068c35844bd8086010425184bc8087190c31f8042894736cc2d887aa8537007424b804109d218542e8861b0c4225fc55c81710c1e291a102c30b097e00742be849700320104536896f094608146d9872902e213a451c86150c1e174440442058082106c4ce81a30536174c545820511f22792251c17914a90c2e00c830b1521102e6d986210e520a7a1c9c43308723e6200ec019003a153454343239f0e2a2200ec88f0d7a1914321801d09b2124c25a8aac803b153453a8aa7097e15341858977003a010432286430f5a05c451f84e11b6237ec817821b046a281c5548d5f07e20c8a185c36b16150266322863f20ad006600c8a950c8a19041858099099e163c2b7409986162a043768391072600640ab80410c8a19042b8840b152e268c51f81a30e9a02640b785d30972272452e8205106617aa205c1c109b615e2185c01902ae0c2c2058571154d102e540839109460c7c00c81570082102c2bd80410c8a190c257867489470c2c00c8a8102ae128c54d84af0e4e2a9c24f80410e9a269c20d86df0dd61b1405e897a8d8b12bc3a689a7087a10cc21584390d8a02e44e546c5805e3b542578041051e190414e8ded1486133402782d307ce39644d68ab514123a3c5b18fb089472a04185801902ae1c9c5538391063e0104271858306ee237a185c0191502055c18584a30d8a1c9c54b8581120e00640ab8a8109461b14393839311fa268a393c6450c7e4062251c4a300321c860ab85708ddb00640ab831f0082102a251c01902ae2a04185859a88170ddc46d430b8c8a190c2578493095e010432286430c7e1354205854b0d8a28fc71886ed1b661d344d180230726236c18584ef0946173c55446c5872215fc483440b895e010432286430af619d41c88393081602ac4d94675920e236c27684928ae3191431f85708bd701246c54571896a06942a9443f955202ac4d5441b80461f7a205c74d134506c61c88393028f27ac055898c8167045c4f7401983622a94059831f0c8610cc320843900321854310861b021625fc55c81710e42291a085c4b91139006626080b3008200644b58171146a23fc2a68a7914ea0a7c39386eb1ce217ac53e8dc713fd006608584c103620c7c059837d0c8618fc0a38019008712e410385d68033153426080b300322aa40218976803306c4059831f06fa130400c840b097a25fa205c041087a10ac31f88f30816147c28e87ed11ee2372205c43f130d006647f89870082102c558829f0e521c9c6d986eb003239d44d589a113a1102e260843f0af615f44778ab6828f259c2a681710f5a28c40a38a63087e15ec2be88ef14c1051e020843d085612e43a683b5028e2652085c4c103620c7c059837d008210f4215817902de189c4b5896311d6153408584b90e9a0ed44a78147872e2372085c253063e0df439e88f112b6371c31a40b383620104017810b097235cc44e8e0d029618540a380b30936102c4f1816f13be153477481a313d627b44c6829f0046327a059c0410362042c6b984b9113a38340a384c10c2a2944450816f146a3ba453c829f0e4e1bac2f58e7513fe02cc4df440b808206c4017810b1ae612e444e81470936185426086dd1b661ca4274857b029610f421589bb08e215340d183b507b1051e30a8a7313d2043450283ef0e7a11f46e8410b836201040858a73153e051c3c48a5b0c4a128c1f78dd1022627a20a3c4a3063e0104219863f0872045c4f489a90dca1a446e78111080628141f7841b1d3616dc49d410b80821304362814714f6102c2f58a0d0222051c02084c10d8a29ec20585eb141a298c0b78627148e371c2a68ee91552042c558440b80821bb43798db30e5e26a44f7811714c605bc3138a470a9a3ba4554829f1561051e0a38041126d051e20581470c421b142b8810d13ee05bc4fd457189820104322864112720444480811713b21b746d9872909d20a7c2bd8d9f1411102e0a385710362102c4938675127304444ff467587da188402086750dfe1bf46d986eb1c9a000472c492782222842205c433063e10e420086210c6a102c49c816f07da292233ac041083515c6219831f0872100431081b107de18c449c41478c4213040a380410e79051e36289270c4201040a38111142227fc1f68e030ce9051e219831f08721b1449384010c4206c402086350a9a3ba44a085710de61cbc14f8146881710cc18f84390802102c5334941836218d4219831f08721004310854d1dd2) (ReplayFast.packedGroup 6 0x28b40b48e71149a2b04014860e887b0a7454882d5154a083c256875d1582132c08b89f1003228b4322864307da1ad421e86f109261a6426a8a4d02d2013c4c38111142a088c73e46b585aa2a94256829d15220d344c3869b80620c6a33dc6430c821344306451f8c5a0fb456044a5886610e472d8402887b0b4c1938a4d009a396c50a42d5841e006451682d5149a10f475e8177130d10f614e8a91069610cc21c8ac108020fb447642d5803205ac516429d803228b414e8aa502d610f214ec11713e20b54560820f003228b4147863f053a134c7228abd042e07dc34d8a81110a201c2548aad0b3e129430c8e9f11061d2c278867b1102147c35a469b8c8a190c256849285ab083c12986430c82137439d8a150d362a94014860f05aa183452683e700961b44735821b041e00645168a81094e3a2408a89f08da31a6c55284dd1d92191432180590926261c256835715011a6e26e869b1d8e261a34dc01902ee28b221ecdc91499083e00c8a2d14d6083c0b9898685ab190c3208f8a841f1b445358019145a0a8421e828f08560a7408b8f9302ce27c41078a4d03e23fac02b869b1366241455681af076a0b5454047ed890e1832368c0191f261b445358019145a1fb40b38a4c8fdb3fac34d87ec8da32a54368834f15011b4654a87f300620d1c3688a908fe70d6c5524117803228b408b8a6b02e6059c4c390891499045e00c8a2d0c8a190c2198439022e261c0bb8169154a29346f68e5b09aa275c50a8493095a2a043f985990e7a0d5c560840507e223b23f9c0bb15291fb65568a95003228b4150843d051e10ac1d989b3035e0e540c887ea8fbf0b341558449155e04923ecc7011af629023d6c3c91c291eae1718f2e8f130a64145820e8e7b1404268872b802e13f2394c269045d1c9e1fa8ac08e43119c33042e985d2199a387c2671bcd1bce1e4860785b2181a377c45b09851bb64ea816902ee3362365c17902ea2be2362c4f70c6d198e17186628d7b0b347e9435386a60d7a358c2cd201d16ee22485ba8ceb1d246d386388b770aac2dd46498592385a293c2710a4d18d66e187128c3b0b2c17d461784ba09f22e9c2ef1eb11746354869f1ec9173e00c8b968b670b9c4e94571858614fc329454f85863c7203ec1eb00f915360a582148a4f07841748fce89b7164404e44c3877e11d225ec453096b119c23d44a388ca1002225c5d70c7110fe23284028837114c232847a88170d341b083571a190c8e1a0834b16250c2e1aa8b1c860f09a482942b5823233a214dc2b70d3e1d6c2258746840f0dd4102c5990a0106c6243848d0a9d055e15a851f088e1922020c373095a1c3a00ec4dd1c95006600e80190976190c31f8157008218542e74041808208dc00c4041853608140d8801916ce055c1038843031e12ec02086450c8639ec1c687ad02f205bc24b89631c5625ec3ec829f0e5639fa17bc5f90801081600c8205036200645b38157040e35cc3778643051e18fc14e8cad15660dbc17b8def14790bde0b68974836300645b38157040e0a6c0d88a5b06de32b214dc019040b0dc465641b180322d9c0ab8207036229541b18cac8363055c00c8b67040e259c25d80410c8a190c0d88a671ce21bcc3978e7b02e20e8451887ad1c560a7c53041b182ae00645b382070dde137c0b88a3082af00645b38157195a0dbc552820504ee24820abc019195a0dbc55280191cf632b41e7836306de0dc437784bb0c8a190c219843902ae25fc4b3896f0c4605bc4b18e2b09be25ec31a840113061f641f6894882af05e4535410b856e0bda059c3671915007600c88bb1cf5006614d80b3111e0064034801d07720e046e440b38536223c5528019013305c452640438afe39fa00cc0430032223c4b78f07031e29b4257801d0772055c02086450c8215c43a68a87133a127c1c8841b0dc61cd404c857b0afe0c8a04cc6450c8639fc54484cf0925010e14d801d0772055c02180b3013215c44bb4099860e02644d1801d0772055c47e4099821606c41838645154e136404c849b003a19046b48db30e523b4c02084e909863ba451f4307803a0ee439041b18c8a190c53a8a79096a051e26c8492821700741dc8157021615c453a410b897e00742c080410936026427487291b6635a436e810b087e35cc0a3410b808212fc00e85810936026427487291b6623e418381130361026600e83b902ae190c30a810b0c42186c5548ab90e4e026426e8f3c8167010c00e83b902ae15c454b4043803a0104322864300860c2c0598a731536136424984b9153e1b2c3728691021a044c08c8a0513d2296c0fa8e9a816702cc53c8ee9146a04640b78a508167007402c83b902ae0a5c14e8391016613846d8888909721d3c5588621067624447ca843308723a944e140b38166290c08c816f14c102ce00e83910b06125c52684c30c86191426c84930972007402080b31c3e36cc39484e9040b188455e40b38082009c2058db30e5213a431080b30409102e02083068617010c00e80410c8a190c4ba897b12d6136424984b912fe18841858efb0e5236cc365430b92ea130c4b180650e9d010e00e80410a0e15fc185897512d6125c25f83910816253c6b486df0dc636cc39a87290a4e3bec05c89530086258c0df8f9a808705bc33689670b66010c4bf440b803a25ac020874d0972))) (q (ReplayFast.packedGroup 6 0x2bf62138bae95eb145c24945478a8e14d42494ac19c960df254fca9f00290ed679183b4957b182c55cc60309252ade5b3837c94fb29f45044ab58b92364251bc1e10c1628da558c3c9077e241a107c575041e354a0fec01903f9205e6e981990712294216cc2d9102d2abe27784f509252ab61df890c955714ec80f840507c23cf42eb84eb0c6104c6175813095530f842024aa78bde19ea552cb27179a02dc5c54aa19ee6266254fce331dc52a6e22d89f708ea0f2448345af87c216ba54bc0f9152d15162a285d48f573ca475b87aa952f03c400a4a918df6076a546d02d0cf12a2e4cc8492951319e483b4a87a05a027454188768be740b435a901b143e17cc83b40078d32001a542c2cf089235aa541c5ed143d19ee2a2867a92b3137c309425d84ba282a440c88112b12a061578124898720246bc871108ba111426146f7896e31ea339c6330e7a18e22aec59f0aba156c37b8e7e890b19cc2424a7594ea27da52ec0a514ba20221dacb67076929f60bc8fe694f72ef45dc816f179d149e079852694bb26e4354875b14b929e67e28fba94eb1c4c34f8fba8d07117434188088e8b02343a2417b89c605ea539c6431bd11c2606880148e0f1c2438346f78e6a1bda3fdc3d309691f7e278831a8e8b1fec3a345bd86ee137451741c78e261c6c0e390708b7737dc5e880af03d5108673f87450b7907e62dd87de82fb1084366817d03f129be13b8d76868b0b3c6b8834494db112470a4969856e41720a1c143042123f647e8fd08c6b18d44b44a6b87c2124a533c2c30df60c5463984b70ca5298e25b831494c31724160888894bb186438e4a5b83d23e4252acfb70e92172413b8f6d0bf218ca529c18d0e920b042e48427084a14dc295874b0cf20a442d786610aca3db2528c5f90bde124a526c2cd1d61292e2868db491bf158446f4a4987e2344a523c4b10ba922ee2b288ba9487159421e4a4185de386a51fd067066928e62e08562946b00dc2bb4a3187e22562516c333066a121c0048318944b137410c4a1d862e0c540048baa9433363c1318d82942307846e0486d83c209a443648f788a223da506c609080d211e42380a50f7504c60538130941333fc598816d19b125060468941050502d615b80b48a6314c42494a078b263672502c3a118e527fe23a87cb88b611743e549fb859638524fbc4450ddd27c61f883ed187127be0c38dd293db00e476a49eb830207224f4c2911b2923f636c870b0da61d8c167845b088e23f449d49e5879236ba4f1cc3907da310a4f0c4d11436005c10349df8b3e186474249dd89621434249464f8512193c2d749d9854e41724ebc46506752756166880692cb2bd44b28cd302d22ca24b2c17702d62c0a1afc2c10ba90d66130896486a70d7c1a98d4f06b22c9a194c329197e32340b48b0c93a7059c66c49d199fe32fc0b58c8c939f2b340c88b328ddb1bb44ea8c8102e232aa4e5c465129927261df8e16938f16dc5004481879212024e1cd971e4926fe6d890628b9f050429c423f80ae00bc25c85ce847308fc11c82a4936f031c022866a83cf079c7a748b9897622e24dac36304311d1639a87449367014c1db49af8be207a412549ab8c66034c31c49a9895612a432849a7859e116c80942d196ce0ec2088c40702220df2081c26b0205089e1688226934700647bb499d823a361a191c34d06451c3e00c8f928467006411940ff88da03fa2f5c2dd0e1d0d261a485ea827f07dc09f49998a6a28624afc01912bd265600c8a24931b0b944e7498b855e27824c3c2ed1fbd040e17281029307069482d41fb803207ea4bfc271201925ee23588310cc925de0f485ae92df0b8c7ac496b83ce03bc71e49678c7e36124b1c08d1c25256e17682a48b770aac166845d0b760bec05c8d7c92af11244a9c2ab20b91aae15586aa8dcf0abc373494f87ca3c424a4ce911ce5250e1668ea292830294682493b888e201a49ccafd02d62c7249bc2711ff91b8613886e0924f3d2c23d45798af2166a44fc46712991a36233889e8c8f05ac4b1425584aa0ab434686469203111c78648ff88aa402247ec65f0afe11d247cc25504f923de1e6847a91df114c4a683d10a7a3cda041c08317b923b60708fec8dc303ec37048eb850e091a46fc52b11be199c21284311b6a0a2c28b48df850e0a4c6da88db8852145a45dc6050fe522c62698e7691430f641ed836f076922761e487ba911f0c8c5874097801e002404b415983c20562444c1e104d2084a442c2cd15560a0a440c2cd055635c242cc18920e520ce2558dba81ff0f8c07f8404906318142ff8492901311741414807855a287233fc67f01891fce23586608f270b0432a471780de1c5a3a5c655084a3ad2393c349079638a46c546df891a09ac0f0848f090e273a368ca4b1ec51ad6161901b205a36d433dc5330925183e2678ec48a17017c19a41478a16051a28fce1d0bad0bfe05f82ff0249132e2fb8df880eb3ee403a8746894b1654756443d88d617d433042d580620c5a169c5b120950a7626a8f38841f1e4c4184117803228b4107829d15220b54552811713e210f454084a7068226a436f86eb094a293402782d31cb20f9c28f867b15811296107829d15220b54552811713e20064516843d1502129c1a089a90dbe1bac26589871cb6129475e8a150e4e23b2265c2530032) (q (ReplayFast.packedGroup 6 0x32fa2d5cca30ae715cc0ba8167199d15ce67a816b196d157667c8cd102de353a2acc57d19b915264e98caa8a8b40b431b87650bf2294433d86b5030a236a29dc133004114be1b68fb48253211c09487ba8a0b116c22e87cf0f6a1d043e944db890e3062225cbd3080d104e0b98ca28787212c34187be82230cac0888636875b1d94225433194a218da16cce1d1fed096605285590f8109561e483bf107d089e05287bc8043008446240a981521e7a0e2c37700620dfa0bec42713cd04be26e84d106fd041641887f2804311c4010813881a70b3c16487988043034c0e680d30af60aac010818f04aa04bc0db817d05f618fc08e86d30daa1d8c34f8e73120636442e685c5038a0b9c0828a370e51071649289211e2e22aa0bec1b705560bec0db817d071a11240e241b7859e0b2c426412f85560084520886d013e04bc17d86d30d8621044558153044e39bc0db425581a60aac0108a110ba6209417d85d31dca2844412817d071a15ec224818f038b1b543ad86d30ec6248c49288411e1a408c22d865f20be12742ae417d85560bec36a869f1ce6240a069c11d00420764069817d0df607120bec47115620f640be8a951b11034e06981d8838b248c49288fd123d05f6155844902fa116c1678a9b0f5a1c4c501890682fb243471088ae825f0b24165881c81a729040e2809c8043231401080d310ea0efc4908a19120603fe37d892281a7008443a80d308922484492845b1042402a069c0d310ea008470c89211156098c16182ab08920b240ef861714163ac436986d50db2240c04286c70e1615246c884750b6205f2069c875089200844908e19124616dc12a88aa8183292c70740218042030406981f90f6d034e06986fb01eb0efc48140d390ea0efc1e483b91206247c49185d30a82249416789a70ed6155c82f899901ea176c2038afd1c82066419583e1075a0c4424940c188e204e4060844913b2174c49240c1889207e43c080d30e260302069c0d3089207e43c0869f0eb639cc43886fb01821c443b1887d1e1a16c42e9887f08b60b3c4fc8e6d0cb9034e22481f90f021b6438580c188ea116c2e9887e816b14ec23a402188e2008409c40a9814a20a2010c0b5004202a481d40218042073423880c101a61bec1ea40d3804202a406080d301ea0b0c29f80ff1d8604bc7e48427086e19642bb9047107103fe41c8d9108aa3e0c0cc9047146a0eca069ca41078604ba060c0a9207602a401080c109b621aa060c0c10152104c49040c18042073415580a901ea1124010886b0a5e2904069809f025e09643738819084e10dc17c83b30dae021406040d38c121412054c0a9016b0f1447240a988e202a41ea86fb0892008423880a907aa174c07a81cd016a22dc46a80d308b611d4388876312fe0b644de865d0aae176c4cc8e41080e18c41f08dc9138e0164198902f0dd902d62e980b501fe034e27884eb01a61634720899914d503fe07f892488db0cdc175d037023502a601085d308da02a40e68a670df6153c2b88449084e03d472084030bb618a478a8353104d02a64628021039a02a42a28e1a815311b401080f51556174c22482eb01522dfc4b489228a8b04bc01085d31f9210dc21380a90a8215143ef83ac8a8b2dfc07fc837124502a648a86ef1fa2248a010c0a9207602a401080ff0df60f0c41c82eb025e386a1e1c2c3084e0f8432a85451b6904be07a846d1c82289420140ff8152008452082c301ea11b408e85050bfe181430482190cf6100c21383e30cb216ac2ea84b912b638e481b827b00b5008610784710892008447180b58892254c47a402187b603d42368a4105de38643328605013a2d8c2368403084e07142b98e611f920084244831b1ac900867e486e7062e0082054c47107b6083c05480b50ba61bec07f8449119e2454303882a816b112447888d508b611d4389869f0eb621bc46988690a3202d2054c0a90ba6083c37d88f301ff03d4236811d03020bac70d896701fe04bc749902b080503fe6e486e10432123c2fc80ff03d502a6054820f878a0f2447440a988e20f6c47880f5015211b44c584072042100c2fc8547084e10dc1f183ad0766024c0988577041e26ac08c83c2931703d423689c70022002409881d88153112423883db08da23c407a898b05d6386c05489c7025e100c2ed83e30262288c47a845b1536381479d4a23878600c401049c7866e1ae424784870bf2175c318498b956223ce2248a7513b22452478c5f51482288c76c812f825e101a435c449131623d4167886b089223cc4e388f094eb21cc759881490731124828898b12a620e24c5c3c511c51b9e12c82ab10320be436a869f0eb61b9c7868f1f11e123861df868290df230453a88d28dcf2384373886e90d321a4469874713162dd25bfc8f5078a11244438853128e0b2c3558a0103ea07dc7588b759946021482a46ef88b6112436c870b08ea1bbc1e288dc96c7027476c8a40925703c407c8a971c66405a471d03b0826220c4ec8944917b047c7ea4827904e20e645e88391d66238a48ac91511aa3acc429482788b6209c4954a9f953e024400a49fb854e27ea4adc6410302256a589c10f0c6d2c1e052884092f72e2459280b7179514162038a231db2141229dc45d0f6d08c6468823110d114be177852f0a7625ea581ce931b921b82508c26b1421) (ReplayFast.packedGroup 6 0x174e2e482c104ee174a0dbc4490fae06dc6b545d3813a3efc74a87488b670b2c22485271ad61bcc22c891b0ba620122cfc5e9212110860ee84211026167c48d884f0b9209dc3308a5310363f34417882508b20aac536459f889229542e98a110faa20946b5442183ba10842248d6d0fb510862248eb31ada108448d840d1006172413b881b1f9a1faa210ca55100507760ee857b0841149e22482ab0f590f7e7b28810844f0b3c2238227077e0f7a0eec1dd1026149c2d9859f1066213a2cfc82510a2167c42945b3857e09dc08e82e703c216cc6ec8f8e8a4f1a4442a87d5088e35ac16782c910ae149c411469184ee20c44258853059e167e22d8447140224ec7e8849d0da61d8c32f905f0a0e13142cf871e83bb077443a442185e607621efc2ad08b20bec500893b08421b4a0eec82704ee0afc2e7818f07be20cc0ee892c88431d8c21043df857e09dc0c7883503bb1c0436a869f088e0b2c22c82ad140224ec24e8e17077e1b64369863b0d56255482c81dd0112021c366817f0a521cc439b83830d221b3c1ef80d8884312740da865f0bc6108241ac94704ee0aac30e86d30ec6417c4a885db0b6622d2419c2771063368c2f24827889235b43ff482185de14ca40dc455031908960b88ba483bf077c0a989f501ce089240cc27102351eae3d58af7194e05c463e47e9851239223efc00d0012041a3eec1c11f5d1eae3d5816b02ee2c123d5ccd502d22cb23cccb2306962c6a3c6c7511532175a39fc73f194517ae14488ea84cf099c0f0904f09f63ef426885ea88ff0bb4800878d08fe0a243cc8a1f10b2124a3ccc5c11c111e36246856d15110aee45d82ba8ef7101c57e81471b69036e06d80dd002917ce17685f3084a3d54332856b15191dae2db82b113851d2e0a080148e5717147b641939eda36d2047c08f03262692394c44d20b11c1e205888e8ddf0e04269837880eb031c03a42638b6e098c5dd46e78bea1c822b8c3c9114d159646f854f0ae240b454684250ac90b8604e887709ae11bc15e863f05c204747908533151a2a1c73081851bee41fc80a8bd08cc30b042e4874904d6078452c45658b8219842b284928dbf27d43ee4533857e17243a4902d0a661d2a117c1870d8d03f60f082e7023a259c0c182bf1bee03f2109c2990516084a07ec26b0b9237647f7856701fa08ba2efc5df0bba224a124c637049609242758a768a430b3c16687b485530b24166878c832f14841548d8d0502065a364c3e11f211b1e1728e2c8d870b3c3e845258f7e14943b943bd877a1eea33dc8bd0029065e4d2808f032d19362cf870713bd17fe22d87c08a2b14541c542758b9209d431945158a2a0a92104c5ff0a0107f610481fc8c0b12a450340d3859a034a2e7c021123515d62f88a5a8abf18a4419453b85ca1b7a28fc4b70a3d139616686c8876b0b2c16782cd0ef50aee46f82c104763dac21386530a6e3db44188a6484b326943f2423b85823dac32a4227888e25a2103cfb70b96124a0c5c3890315079e3f4812482872a5c02f8402825300c418e40b5956e1bb2010c0210396089c01081d104b21bec09481430a7602c4037806d0aba2a7c5d480f10606044c1f1806903ce112405a855514521c5434580c5010a08ec1b58207080615242128431076908ee6088cf9183635540aec1f510b9050e113802103a20964094813301620c0c2ae84e50602074415d86050aea26642e78f9b02ba03ec326811b080e157c11d903702862af22e7c5cd065237d400c81a50336068c25789b109f60a94247860909a203ec07c80f11d1a173c0f546059c321eac2e68f8d065115761e4891e89cb2a94593860519f1089e01081d1041e11c41ed81290a02353c09980b1179a211c27284e7044e20d212cc021026602c40e8847107b215740948301060640cc5588bcd1aa633e4423819f04b21de441d884905b6111430f90908cef089c42446598d962cc216ec2dd14e5028e05180a10ced1576094802108e207442ba83d915620b8c70c87ab0cb2122478283030ab9173e6e985cf035d00fe084810d007e2a5a32cc5751f523d22326c40709be3bf456046179f36057407d8a0c8c130cac26884068c0f109472846058346104a2d3c3e1074d140e24585028a8b182c126452f8306374a168c3e105a114166e48f150499040608081e685a3180c4bb41298042072c094419f8f820294426416d82da18e2094c02112de0aec23881d10a7604a42ba83030a8a067c27786b505a2194c553863285a310a42e0864d13fa2aba0cfc1d112de15d42a286fb07b202c4816863f0bfe13f4319848d09a6172420382d11e9a06ac180810d126e03c42d38989033d0b46213842505ed05b61bb85d506fd04a6224802103a225bc2ba853b057611c40b689990a0a138c16883b907b60da455790210bde10942188457080e11d40708715025219f42c385191142068c049892a85a300840e8896f0aea26642828303126e05743028aaf0bde3edc2978329034a068c1684605841e260c668903119f1141618189370c6e18e40ae8a51078712e42a4416d804225bc0e8853b016215d423883d9156214146a98bcd08ea211c1e183030e2a096449b8cf90cfa05742ae8cd109c605b42c38b270a3a043460d881a8bff17e439545d5806241a22a4c9d10a9205bc0ba8c808b9b282453e8b0d02e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9d615787130db61c6a139c2a71c4504462778110837309a40dc408f8566023a133c3e70bbd09661e08940847717bc3644213831e06520f5c0cf03d5077604881dc818310a40604195832a1ffa0f1c3bf04fd065611d8213032a04ec3db81e304b2248c4908ff510e9096683c845d01ea36ba0f1c19503c61eda11dc213032a08ec3db845d03c636bc1e28923173a16c483e88e48477084c0ca823b20f2073c3db845d1eca36bc34e83bf1af2202441e423b832a084c0f187c513ca11643e5896f0f8504462fc8110842706546f8420f9af21d8c5188fec8403096445f41fd8792255a0cfc4dd1ced065e62e83ef1a6d065621086a30ffe11246b6884080fb1d4403e418d9442145a09dc18d03da04ec330418d8ffe07b409d8841033e17445f141578da61b5434f812d9af201d409641458f2e1f4c4a887cc827704ec0fe8157028a08040ab81450476172413b813b031a295440689ab1f9a06543f7418d82ae051411d813b031a203440081959aea1f820c6c44902ae051409d845d103606345588474831b063421284270e221c544b6867d101e0f24109413b8b861a8c1078157028a080411d813b01a6206c0ca8d8d0f6106560cb87ae827705140ab881b02ae083c3518145040204ec3d18f610c6a1e7209dc157028a172413b84490e92026c28c82750c7200a40458f630d421b040ca813b042a044c0b98acc841f170c10742559aea224211dc277058218fc0dc8a608427172413b8674841f11740ab8145041e206c12a890e841f11744f2420185da09dc2e4818d08fe1d242128e950ccd07fe36f87e683c711742ae8dae8363034c17d4145828a06c43ff845d1b5e0f240f141b1918a07e40a2c14500d21a8c8248775089206c40458f650f421a840e7868b113a03120fec6a30ee5055e49181570d8e1ffc22e848103c7073c48f415783c61a8c3d087c90eea3d943528761039e055a0f1c2f30d8d06c6179877503622a14132879510da1f420ddc08d01161dc20d8c7a10da21dd20a2c14504e61b1a0d6cdb102c613541bf41458d4611c44e6820f0c7e051406e813905be400c15d81bb03fa080416e89930ca5051608d80e10b86083c23886a3139a06b409c82132006078c07c81b105760ca42e681451086140427d86ef07721734271847107b2195c28c81ff089227fc38887151af219f47f68587125d07fe2ff8daf0ee906c631f816309aa06f416e81ff0caa194c22a81b0842718fc0f0826720061b12107c4710d4627340d6823b041e037408482bb083a14920f1c7df1fba0aec0f18061020d083e23886a3139a15ac08d86c705be06b42e1823b0572149407c820f06521734257858909f6084c0e4420f88e236c40b1848709aa40f41be83bd1fb20f6c1078aa48a4b149448d456b90861bdc10a4525927a41242078d75115910766d884071fae3e242458a5e881736c4292816285bb0b7432c8b0c85bb0b747e58c8c85bb05cc3658caa857306fc05682ba847711c435189cd0d8e170c133823b0e1e06e211dc26703c203b408d801901f6246c2e68dc7037a1d5c55f83ed151d06e60f08fc1045e036a0d6c23b01ba06e423886a3139a0bb40d682ba8477170c0dc84710d46273417682b8837311c435189cd0c8207847e0822f01b6222478481b90b8a287c09c8e11047610d430041b988e21a8c4e68df103c23f04320822f01b606e215cc1ad1fc6173211dc2df0cc619942b6856b084a08ea0d6c1c10376102c0d68a448373078415c8f0905ca40e45598de70372124416e81c1086a1072367d04f09fd08be090822e842740f410946c788e21a8c09c45c38d4611c46f144c38b86130a351c13303b615a4351420184160802362c1bd0b991a8e09988c5124a2a143ff468380de046a2e9c5970ca5172e62f83f11aad14ee2b181e104d614ec4c6852d14422f822a6cdb11e72149626f8406881707044c3421183c21b1c00c8210864714ec2e585c302062884296856317c10c2e383840b06460c2a261c5cb143e0272222cc5f07de34e21efc4271e650ef6084854c857717345d38328836f122c243861282af055c3e2419f9236067c0db80fd1082130c0108525057600841de87130d3e26943ba43bd888a0efc4ff41b79082067c22288e1033e03f4010838d013611c41de83d9011a2e2a0cfc6a3108219842e980fd0d9e067c010845d05061aa434f8f650fed067e83c802104e60b5c22486f3033e029434183c5137223942ed86c4833f11740cf812d0d521a7c0db83de8de741e4491892514ba2482367c27305c611ac4368e111fe602c42c780a514f51b3603a812a8d471984348c8410892081c48f466181fa1eda2b0c7590ebe35e4351812b1e323ee2103c3c90d05048e13b8a430e8610f42b0820680eb011403a81228ba703f46f845bb84d203ec305824d09c2101a2d6cee50cc107ae2d681ea8b67190408e8a27030a16ea2cfc3c910f115c62798a70884304cc46240fd826603f44624255877e36ba0eec1831dc503f607e81dd0b9e103c49041dd85e6074a0dbc9db101903f60db85cf03ba108440a84591dca2ad407e882104aa11244128527104a208c2cf88568843173c22c82cb0a4e108437d8eb310e510862e78ee5156a03f441084211d66245a210c2ab08924174759861d1ade15c20dbc42103ba16cc40983c90ba61124155905d036d) (q (ReplayFast.packedGroup 6 0x18dc2fe86ad123609240df8c99048d09260e48dc7013609240468902849309245b28b8302ea2dc2124c3ef16b62d4c0ba8b4e839f0f6c0f484f10b3213ac24981cf03a60f6451084530a2e10c423d41cf89e213ac1ed849303d23d3483f81cf060209bc214862904920a6428b43db8b8215d4213865087b3074c17281890a2e10a43288db50c5e18a41448eca879f13ac27881e911fe3a042e0828b1f8d07a603e858b03d1023e04787a883d33be40f4897d1e5a074a047c77d0f36023c3b742a581163dfa0f4c5c7147106d62e38ef880bf017c23941318c0607a40da40878262021a040c0810549078e046808b03c504c605281308797122c3f643c987a613dc1bb86370eca41aa16fc08b05bd0f16599857d16690efe1df8c0106aa302a1dfc34b068230121dec5430a610e960188e54870719c418b803102350d661ac8ce506b6339a1acc355069e33d2112c22515ae2edc0b48bac844b0894569816b15a108960bb822486930d246658169192d0d260bb817118ed0d165e7817717650c866519061204a2bfa177c2ef06ba0d6c1a38b1c80cf019c54f42ef8f320d841a68d3085db1bac1a442e393e233c2170c3ed07de3192165ccbd02d6072a164c2871d15085e73d821709660e9215ece6b00c63d9a159c4530f250ac623086cc806f00dc64742a7879a065207fc0ff0f8d0a166668c3707ea33820a1c11f086a10ec09081430029077605881dc84ff113c3b54275a03e2aa479e427383ca09dc6d6422f86e61a6a0fec627042504fe09f86b303f9089e1aa86dd1b4a081a010c0210e4d084e01089ba840f008420b41fd804210620fcc021082907be010841e83c700843fc41c780420f2a0dcc1b9038e05ac61e83ef19d907460ba816f18f9072e66a8ca702ce33ea0e3ccb507de30b20dcc7551909014e0298a4e836b15542d7419588a611ea0bfc6430c8a124a0abc4f509ee23ec09dc13b02a5055622986b482a70bb477a413b95063d5a06bc56701ad04c60108844824b0b3422782ab1ef2055c272411d8a7a23fc3038a351c0d03fe3c185b70f9103f607e898f19f6187c6ac40fd8b6218644c7862519f903d61d18e8281ab27f424940a78be225da043c0210f7101f6010891c80a31184442402180a206540e5802100a206540e6807d11890086010892480fb07f448f405190820354028845b00fa03f410981950b9e2314153834504e61b6438589f7010e065403e80fd04e61b64385805101fe029a06bc0f31dd9029e4fb890280a301f409981950b9e084c03e80fd014e014406b40a7814e065401086fb128d035e01088ca814f01f407e81950b9e029c22c844900422ab44fd40d5826601f2053c1950b9e116403e80fd0266008482688c30892078c5404087881e1c040da82270daa178c2f383e9134e1a142ad875b0d3e1d1c38e8f9d010e1274242409d898a1c7a03ec07d032a11c40e8813880fb1a443db40218042035403e813b01ae073407e407d8042035403e83bd01f901f606a807d03f21e02010c64101ea049409d82ed045203b40108181057e035c08e846f148a027413b84c31936029c098810914de287c3ee81c8813b21dc04e8a3b081103b615f8269045e06e40f080ed1f821d2a092c19501aa054c2e78125111a01f42cf81550c92217a0aac0f501aa054c03e81f9200e1e120a9c19502a601f406a84490b9e11642cf84750e261d6c48080d70e361a0438a867d1c2e09f416481551e42216a0aac0d50b3e02742ab85850c4621ea0a9c0d701aa04942e7845901ea01f429382c9200e2182092c0f501aa06542f9812510f501f606a807d10cd03d606a80fd01ad035606b8153032a00842e780d50bca3c842b48565055e05fc0e3844708b2055423a840d01ea08ec47241c7832a054c2b2892282ab1c6c13a86810c39035606b817f123e054c0f6819502aa173c22c80d502a63c8422481950b9e11641e4847504fe1c6a0bfc07d118905561778f21058617cc43b85ed0789035622383c901a9054e4908125881e108206bc07d1be103560e3847480a30b2c4e484590562111c31d82cb0e021eb436986d50db2201c5008e170d3e16e42da86ab024a035c06a81ef010e02f405c828502fe14a439883830cda19ac37a832102aa0fac028407d832a072c20e807d108203f41df835905c60f3c22481950a66081c1ed407d83da0efc15e835905c610740a98f2105c201f20a9c421079e11c41df841d05c60d640ca827905662ac41ec83db1ea2054a20ec133083a10862e78194883b0f3c1ac847115620f640588bcd081e19da1edc47101622ac41ec884717990f3e1df86fb03290f1623785b2877f04cc42083bf079e0f12103c2070f010f3e22382070f6d0f161ac891e877f212c1df8449040e1efa1dfc35912590ef60e6819486b307440ca42df811a1f8a12cc2711389077e13880af8ace18da03ec09d10ee11bc08e8641144e144c5e880af00f9054e0ef877902a61e3a0efc459108209640ef88a4856709bc2ec8f410bee10941598f4d0c1e18da140c9f5115908ee24383cf0ae104f67ac829104760a1c2fa843d0ef62bf42e38654811f0d6409e8281011d0b5e217864e83bf095c16b81de84cf099c46c85e111290ae6077889a856717dc265869309de1ad213ac2750592207a13ac71b04ea09fe34088f91169054e0a98257196d) (ReplayFast.packedGroup 6 0x10345e482ef1789103615982f91785102659882f916410fd61fa8b8305c22de21fac2f906862dda1f5c6250d4d0e6e03d839a84a31cac12843e996420fb459c439b87360e2a1eec08f08ca0e9c63940eb81d607e21edc0310632121c76343cf898218841e743d9811e10fa1eac62709820f3e0fc8d9b064d07be4cb8da503dd0d3e6ae8d570b023582171c9e307de0b8a14cc34f05310f261e9841a878f04dc03e40e785ca039a1dfcd3305c234621ddc753096909f633f827c86ff048408f871686c30ba451d435f884e2bf478a843e86bb24d4346884a86b72e041f78b5886b30fc45ab435786ae0bbc1708d1a86af344416b8d3486ab325c1708c9086a70b5c6914351a082226c13d434f87de0fb4636434d9a920b84697433d867a13a2103c33d040d0c3619e830c83f30cf40fc41ef867a07ba193c33d064d0c9619e8324838f0cf40e3434b86ae23921a3c4e711c90d0e1aa88e480d701ac47243418776239219fc3c711c90c8e1a888e4862b0d74472430b88222392180c34d11c90be61a588e485df0d1c47242e786862392170c34111c90b661b088e485670d6c472428b85c20a2a045c08d011507a626981e8845f12b41174251856601f203ac2b700e904f664590750491048e03e8f5b0dce11ac16c847b0246055c2c68a9904a1048e2fa8637021e048c03e85f50c6211ac16c847b1eb61b9c09e85910f190b6603e86e708d617d42138afd0802018c760815716250b5e1a788e48247048c7ad896f03b10ac66da835f0ca10a961388162853f17bc55442999a8a316420383f112350a2e62b83f11a7909be28a844084c700f47d189a284b30f7c70383b3080a0e1455c425789c201944eb408b81161ff20dacb09036a2b5459e424986a60e044724229886e0f8c297801483d30da47d341e3928a16dc44340a7864609ac0478da3014e14ea0e7c5a70a5906d605d80b91589053e1bf82ef11c9052618588e4827315041e89080825b0bec369844f14321b5434f8d79056235fa08ec11d1ab6186c6b1411d8c4218646ae40f38c660b6431b40e7845203b206bc2ad059e0be4369846309ca1b5434f844f04c604b2047c4270dd1021e2328926807f01f42298139007e021c275862d1c8a3be432a85931eda0b5c23d4087807e047409c807d1e5a046408a809b010e0f9c0a4808f01e604cc06b8b7906ae2b2206bc22706c22b1a047c07d027204740438149083607a41f38f2d013600fc08a8615054a15ec0fc87030e5e023c5a38b4d1692126c25f84e8811f2e3c0fc87030e5e089c5be829f0b2e2dea043c08700fa0474796809b007e043c08a8279027204d41ee86151236035c44b82a50292023c0738b5b16aa084c5a040d780fa114c01f8279023a053c08c813908a618fc0a48353061611dc199848f091a035a0a7c28d1f2e36d20a4c31518e606d2057c453015d047609c807d07a204744a6403f807e13ac278807d08a607a42cc847b08621654057cef91b6a17041458af4807f021c03e8139026a3cb41ee81e90eca18e431b85c7015e0f4404d83150492073c086814f12362944295818b029200fa0a7c3e712b21f7c0a741cf810e01f431b86390b8e092409c80af07a20c5423b8f2d07721d9409b813507ba185412b891b1e3625640e7811b00d201f47968259077e09bc0f180e7115509be0dd80c50d161b5c3d0879111f21e0a12cc2a51f860a620e7c1131ede0c2c0e74257827201f422983dd03d229442fc852b1b6a0a2c28b843708063b1c236424991be19e20f1c1e318960d0462b41e384260d2c62340af810e01f431c86370eca04d479683dd083612f44ac80af0fbe04340a7c14f15d902be03e86390b8e3cb41ee81490272021c03e86390b8e02bc18a863708363c6c3b284bd12b204dc48d83dd039e0d6439f85ab02ea059c665833f1985073e44b81b904ae096c4314139810e01f42298f2d03d20f4c27b87fb083602bc2cd85370a5604e431c863702da00741e441398136106c48d813507ba046408783811e860c741bf875714ae02b426e8139039e078c1f88b2501722b620f1cae701722b3a0e7c1cf03c609241f8817718fd092605e8c3283c7335c1f88c34839f05c40e783f103bf05a465441cf82d2308209cc139039e05c45ad83f11719073e56583f1158504e65b783f116a104ce046808b0fed03ce079836106ae3012079cadf06aa2b7206bc335001e00444a740af83d214f41e7859a810f021c295853703be02bc22980870b2613ac7b686e90ae902be057826f010e14dc29585671ff502be09c80870a7e09c4295853705ce03cc06b89af1eda056c0e9408784e207a4043902d07b6153c21489fd092613ac057408787b607a4043907920023a04144828705162f840f18492810f021c09985c7039e077a0f1c25903a504ce0f481cf0b363be41388fcd07a9021e0f481cf0b36021c2e986510516236a043c1e9049210a428b818908a6109c0c5848d0912073c2cd809b0b5a0c040a481e304e204cc0588087167a2cec0ba8b3e849307a40c5848d039e166c2d68db51e9a0a2c28b843704920c061ea83010272044c079889b0e2d0c061ea830107b204e4079881887b340dc4bf833a86030df4834813904e203cc1d2424983d236d47a681cf0b3616b41e98248853322dc39488dc849312240c5814904e2074c14582870512))) (q (ReplayFast.packedGroup 6 0x42e0698a0b0216244a061c3e3032a030a110c3c703b507463048fe48187046409a83c7090a09240a781d104d236c42a882bf09663afc110831d042e02b406141d18232121412484b30a96143c75f84db02fe154409a83c70a320c7405681d1035209ec03b822a890b136c732439780763782161c39705de0b0a1cbcce505c233aa12fc397120d01f646888cd04be0304448407980f201f2102c20500f9007600e807c815302a403e415382a601f2240cdb700f9115622a807c87bb0f7403e43d987b201f209cc13900f90f261e4807c87770eec03e443f887e01f21aec35d00f9029e053807c84af095c03e447f939601f223dcdb900f911e6755807c88ef23dc03e408f811e01f2043c08700f902be057807c8837106c03e42a7854e01f20abc15700f906560ca807c827704ec03e415582aa01f223ac72100f911ce7ab807c88e31a3403e446f913e01f2234c8ef00f9119e25e807c88cb420403e44538d7601f2228c94d00f9111e798807c884b3cb403e44118ea601f21face3f00f90fae6df807c87c7119403e43d188ce01f21e6c46900f904d609a807c877b0f4403e439b879a01f21c1c47b00f90df623c807c86bf11dc03e433188a601f2168c45100f90b0e16b8ce28583177416542a3894601f212ac25511a90a863bb870d0fa50a5e6ea8e8c852b014c71a428f80b211ca0a4c37d029109be0dc817502ce30d2136c95f0c8e25d200bc017095618ca135c59d066109765b389ed049101fe3918009191d01e603f80791b7d08465b08f9e8207191415082a3051e09ac0818210841b3f0c3a3420b8f6e397c3a3420587c610fa0f1c0390d0506ee04582fd037626e405c8e3a83a323ec03e41cb8aaa08342048119022609720ccc26f03a2072a09bcd4b0686346a060ce19041603041688b0301f601f409a8465026e081408c81990226141420385db0c16078c4a68501041a097612e862105f233cc3538c0c84bb33fc1f58c14841b351c17c8d5a83c70f5c16a825d03c6351c1708d2c83c703fc11889231102078a102c0fb040a09b41068409082a0a4e1d288d684db081410580fb04da0a4c12386bb0dd90a4e6ea8407082a12b43ae426d846a393a106cdc90a8a0cda102c20b16060814004820d048d09767b68ef8848f104416c834b1a49083635d88d708123724376420b81f601f4232808707b211ec3058f1508a20cdc2238009062e09220f0c31505de0b5c58741af99da08bc671419383262a4c16c897083270c5415989728183030403e40c393d20762060c0c3160603ec060826904da395c7b48e450326101c7258148832715542298f691cae11946e48193080a1fa41f08a471b69064e19b800f08a618fc2328e0f051a0b0c1fe838b129a076a060c0c308ca2c0c07d811b026e30a40c981490492372423c824d0c06182c19b800f206e082c1068fa502b20a4c14a829707fa03044ee8dbb09120e2c1cd894d035e075a0c9c1e10326101c30283d8832712ac6e486b909a6093481b84f90c06064c2af41e188ca07846e486b9049a40dc6db855e83c312ac20384030c06157c21382b08187119458180fb06be11ec08c8505080e180c0f080c31352181415840c383c203ec23281190a0a100c21b84070c16180c1af8b0301860ef46da82b105120a1c25b82471fd636a2061c1e101f60464282846506be11ec09a83d707063cb404d80c307e9078607d8465023214142038603026e0d7c23d81131606157c821855503c2097455983d1057e0b02061c0c303750b0604d82e707ea0bf413282de83270b040c9425d81f609a428284070c0610942dd846508f62c0c1eb825d077a36da12ec0fb08ca100c203860304d2044c0f08dbb208640e425882871c8e3fac183419984d2044c4448215050e19a4183412798b60fc46a4401d87660f7c1d88199070a007421f40c382660ee41e380690186049c3f28fc30e51049e1dc83c700d2030c2268fc320dd030e45f87f50cfe1af2054cf2d007e0bf2052c0a50d1a049c6f140a5878e097448d846100fa0f4c1e883b901520b34237883b014a01ac061446f877201f41e883c704ba246c054846708e239cc34e8d7913ea11bc40e4471877211c2054c127105202a445f8be3089a1aa438c869f0fca3eec79688c884bb0f1c093807d07a20ee40918e1904ba02a445f844d0e321f94796874511910976166890308e2207412e884888e302944a4419388a6064a237c59105d10b9e67f8ce905ce33ca13ec06b04f90b2e22f82cf1ae23cea137c2cb19110206040826e88db1cb419e43bf877e0b5c1778d0e82a7133c28084fd1d42005c0a9433f867e0d04483446b960e1eda20ac41506020d2c68a445d88ba2c441808d0a88bb0d2c1708b1a88b70ff478d41538e42054c54c4281850224a222ccc2115d205a461a445588ca36c44df843e8103020422044498bfa03ec57e44479bfe10f621e8d1f062a2c6221ec2d706962c9a212c42701f6109403e84050bfa11441348383080616ec23c843d049209a40f08dc9060e0a1c367443d80fa03ec1af442f8bfa2bf2210c12304f51026204830116420b6469f441f823209221e9c3d300f9035679e80d4832f065c1f883ed18a9107620e83f107da2e7a20ecbc707de2e8220cc2b31591105e5c082f9170d105658c82e11641104659883431631103e315827a881b) (q (ReplayFast.packedGroup 6 0x9c1178043009632b40b78167192d012e0218001021a009c117820502260dc438b8087009605bc62b404b80e60dc421f8427045e0f9c025821d02de302c0638e7d01d61a5c312866f1a7600942ea801d192e02444214043821a00040138305023206bc021807d86e20f6203dc01d1b7602441e481da808b18842368206808732b40b58c84804f00c402c836700e1007e2808209002e112a002c3e3000710a41c14001800200140608003003e04641e383e7004e3c5431b402780fa008e132825b1165007e38280048007001438281928003001402c810d0232044c09a83e706da01bc1b580870002000c0138bf517f20e4400f8b99004601ec0c78bf709360e440d18bdf133e1b8c39a804317f61d3c5f4402381722d1200fcbf917ee2fd42c1829501620fd45a28907039a04ca001c2b5000300141b5808706fe01bc1b6810d022604d41f3800300463494195805907ce189c0fc86ff0dfa1a3c34a8175003e324c62680c702de3314205823f0436349c73e81f50002036200fc3e70c4e07e437e869506d6125c00f857d0b0602540b78cc0803f0f9c31381f902ea1c0c39786fd0d2a0dac19e816f097e025463a8c2f198e031c7d08bb5008a03a405089b7003e2dac0d1807a812b01641f3840b043602547d9874f189d02567678ee9177d008e6018c05180e160c313849702de07e45f587030e5e0cf425f8ee91811000e002836b010e01bc1b680590226043409a83e7004e0404313849b03f21bfc6d9816f02b60c341f3862703f21c0c397816f0dfe1ccc0008003004602545eb8bed01d6086c20540958936160c1c8833d090612fc294818f00f62d343a78b4280f7025404d807b08f1056e1f381f90dfe36cc24d8c0f17e22f646b4840b1696086c14a8b9b061a011400180ea8203044c1f3810d06da01bc1b58087182a009e1138027040e1bfc6d9868f061a1254253849f18c207b46524005821a044c1e383e7020201bc0ad837707a6073c0f38211044e009c10386ff1b661a3c1868495094e001462b8c9703db07b474d4005804e081c37f8db3061a129c24a847d0dfa1bac3478227064e00140268e99184207b60f6814c842330541f3862703f21bf4375816f181a13041938049009a2e545ea81bf03b1079e0ad8d25039e04041f3862703f21bf43758d15021a0f9c2608327009a314a0e7c15b0327046408983e719fe2ffc1138ce882b70434080843f084e0f8c1ba83828203043421f8427080e0f8c08589e1070503fe08082b301fd040608082ef05ae3432080c1011a2d042e08582e1068634fa0a1c00b001e01c209bc10b05c230341098d3e8217345417c8d2482030b8469840ff85f20d0c68540e585a204846c9408787c6128c04383c7117e14641e38087083608aa061c8bf0782231a043c0870a32106c4a182cd05560bec36a875b1f3a242a043c0c3026a1f04043808b026a0f1c28c84670f3e039407f87b281cb1ef407f844f1432201c3bf886d0551021e072808f0116021c08084a9021604dc1958e64826f0b441f1840106f204bc1ce83ab062605fc09b844082170f8c086870508050406072808f0186021c09a83c70f820404320832b02860434242810a82870f8c12483ab06260e9c09bc143131103961f1808f0116021c08b8501020203940c983a7049103961f18f1501c9040621f810d029d03fe0468e130f7d030e1e381350f3e030c09a83e3032a1efa061c2cf0a320f8c1c18443100d022e04583e3032a248a045c3c70a32030c07f88c505b6022a07fc0c302460f1c28c88cb059a022a061c12307c6065404380c3026a0f1c28c80ff0f9e1e9c3a0844f05421ed440382c701a60ed407d86e1135e056c2a340ff878e04d43cf8519059e022e2278806810f073c0898fad0186165407f8639083604341f1829f20521e245d484b10b620e0c228808707b2137413a809b08860f1c28c808b1216023408086890d3e079a045c1230b7e022c82582de820301a404680c5017e0d0404f88170e2d03fe1f183830886073c086808708a23eb4089841b018604d41e38519045a085407f887d0202258c3bf410193aa09a207fc41b078e0abc0e781131f5a030c10b810d010e08b410a83d909ba0f8c1c18443085a10ac21484510b2a01a409a813706a604c470c81011e7a1c5c04d82c503a627bc81a809f05fe066407f85b7026608444a342ff85fa0bfa1a9cf391242248c2db8198826f04dc4908e3b0b6e0d04489426990ca08c45b9422d896236ea09bc13705660d4a10bc1cf07c600c425981e588220e0a0e7c595039e030c1f18383011e11441cb8e7b023603ec22a8aec839f1654124411581f6180c04340c38186165408c810f096a074406183e30492053c259832d02fe04547b88f7b039d045608c810f096a074412484b3029e12f4061841b022a04d41e3822d04d236c40f28f850aa6210c0a3850f20861e9418e80ad0392074a0f2c3e31e7a0afc1f0848503ca10148028216845b046408784b503a20924259817f097a030c20d83c704f604c479e8493058a143c7cb822d010d12f608c810f096a074406183e31d7209c413b84f704ea3d0c6d886ec896b030c08c84b504920f8c2288c72896b1654061c3e30186128e1688382890b0f8c822410b8a8e076a061c253026a0f1c28c83e301860654091827102162304115c9631191) (ReplayFast.packedGroup 6 0x1edc491892501ae248201ac1350f6e04d400e802501620f4c129846b03e6110c5e68adb017a2932012c3e308a20f4c01d84f3010e0f1c01281f3085211c42c781d313fa0412012c3d3003a010c1bc832d006a06b4012803d039a0aea01ec3d3007600740218379065a00d40d68025026a0f1c17884ed09e60f4c0f98429085a163c0e980d506523b540cd81a1148900d61e983c7007613b4279808703e6045421481e6804b0f4c00e804306f20cb401d84f709da13cc20d8087006a1a0c0f180dd007a04c40f98429004a0584194403d87a600f201ac13507a6007402180ad06f20cb41e3803b09ee03ec1ff81ad01b600d419440db836a1e542c787f30046232c04e8aa4808700ec27983d3003a0c7473d8009074a03ec01ec1ad065100ee00e83d307c6053c124803b023603ec1fc80db008600f44df8aec81b70f4c0a783ff049212dc7e680fd1241010e1f183d303c900ee1e9801d0492010c047803a808711fc4c08fcc807700741e98249007604240a7832d1fca021c1f1804305a20c440bf80e5002a036c08f83a904b209740d68aec808704241f18405003a0f4c124812f0bb600ec7f2831d0912099c0218e19003a0f4c0a7832d1fca04d40b081cd013624840dd82508087386404380430af1099e00e83d3049239ec28184710c2e2bb2097c4b707a604bc72585a31b76237c20d860c84a32e4c3108b8e848325ec05c80bd15b1083e5b78acb02e22e32102c205013a083c1e381350f3d083e167809d026a3a8c3d7409d9206030c04e8425078e0d041e4891b041e1a74739820084670944240409d878e030c2bd809d05b622fc48587d9089e20ec6b581cd0fe9027616d809d1d46232204ec44d05b6118c31e8fbb14f2258c14d869d0d4a146c1c785230ece1d8437a865f0cba1c742d0809c845b1ac410786d28187240c1e383c1026a1eec4a180c2845715fc32f421d8062046411785770c71085e49c8af08423317c1918c66840b0d0448641f7899e372a0facae306862ba20f9c3e3070507c60ed89eb03b107b619889a88333066459983011a81079e2c7802501aa074a0ccc19306962cca0c9cdc90332064c0f081998332348426981e71b9233140f881ed077a13f42578169192507b60f681e683e3287469441ed862a3462057c9a9015d079e0cc8b151652078625686b900120c6a0ccc4e305b2066458a41cf835e137419b8009062d06be168839908b506666e48193995a25920c7c18f163e0be4597418f86020b6469e418d82d6353416c8b2482d70acc18a8b2e82bb057418a83011a71057659082ef164d056e33c847482a305441f683ef18a105465248c468267007464540d9877e0e441ca80d916ed04a645f825b04ca0984451890910e209342f58629111104060a181351b0103ae23283c7094903a616880df875e10c41c140d985de0fbc62440c788a204e421886b708f502860f0845c812b01543ef807080fb0254026807d026a0f1c0ec81db0302309426a84cf140a235c656800b00120b24534409589a20d3203ec07d09a20b5c17783151a2608bc58f407d89a234dc18082e1164a08bc68e404d89a2166404782a31236013403e81971a6e0c040868b2480fb01342688599011e0a8c48d84eb0b2a0c2c16b82ef062a344c58f8979136604342288e07083a04d435b807b839a19da026c3c709a2166404782a31236133c23a84eb09aa01341f68d39062a2c82026c91b0232043412682e30046099a022c10d05c5010e172896b060e037a012c4930ac6063200ec001021a009c03e8043004a0074000810d004e08bc0608cad0a9a31dc0ba8cca8087009400e8001021a08bc018811902260f9c0218045009a32b42bb821505f231e40f88874809b0434000802700f901165ea8bef009a0f5417c4043804a04340008027087e0f8421d8439080e08bc10280310232044c1f3823300ae15347a2824100e2241400a821b1d26061c04380731d4e08540218627098207e437e86eb064e01340ba8ca3184e308c2c184990089010e1f3804318262f94312804b83e621ea021c0431842329c02680c70c4a03aa021c1f1000e318c3128882800f01340638006804b04340008027040a010c38b8073003a10fc21d822f080e0c1408c811307ce012c0d78cb917ee30f4119854d018e0134643821b000f39f40128006809704340008027040a010c38b801d087e0f8421d8439080e0464089804b196a2fcc119854d1e8a09046428e93030e3a9c10a8cef0c4207dc441404b821a0004013804306e2021c1028717003a10fc21d8437084e101c08c811307ce1304025854d043601ec2ea8129092a025467b8c4117fa26b40268eee812b13041e7804d187630fc2c1804480f7137c1f183111c4e3ba40c5404b86e20f9c6168cb7197601342c183cf197a17541c6802080870074000810d004e08bc08c80c10a9a32d417c8cb8803b000411781190086007402582f919fd012e02184cd009e0f9c19386f11b9e081a00ec043099a013c0868001004e10fc213822f040a044c1e383e700960dc438b8327010e1bc434c8dcf03f21854312862700f6087473e816718262f942ea802d003901ee1b88027087e109c117840718c6175425b807a8097010c000810d045e00c408c811301820be465685770096059c610404b842a054410e8167033205745f240438002)))) (q (q (ReplayFast.packedGroup 6 0x6040e482c9010a09f4464806b0419013600e804d003f091c317801f00a3307420a404d848e0464339403f83f236941864025804a0fb41ac402596ba0fbc5c240038006013427b83d3004a00fc1c085bd204d00fe001804d09ee0f4c01f811904e209dc75c804b9b622d9c376403f809a000c1e98fcd096e13dc04381c5063a013400183d31f9a12dc27b8087038a10441c1845708620eec75c810d00d216c43b2808f007e04d41e383ad20821c5c04680a7039a158c2cd8519146627bc04f83c700a20adc012844f15f6192c3ac8d790096283c0ff404b80a2013409a83c70eee012c3b6408d83ba074a043c04d000613dc7e68637004a1d5c1b384dd1c020cec08d80110fe22bb2028c04d007e248a026c13500060f4c0438467011a1efc04d808d010e000c1e984670cb601341ae82ab00a1026e0268461011a000c04383d308ce11c423783c7105a026c141408d810e02740268471026a0f1c051808d041620aa051c46f078e230204ec04d00760ab4051803b010e11bc488808708e2013404687290d3a35e45f1884881371aa434f83c711920f1c212820080eb113c23085dd05b609fc79289b90ece1da434f86af00ea04aa043c08701130f1c4624087826a000c1e3804d07a6009404384250556022406d80a9017e094c08c810f05ea1b5c35f809d0136419c71a88ff1d023bdc7b48e9704f60cec20e87e9029e065c05d817a813b000c0268087055604d404480db015202fc12982f50dae1a2c08780a507a60654234809d018a328c1ad825702d22db2054c08508d202a205fc003010e031c08680bf026a022406d804d084a0cc401280d9013614f447f8e811dee08ec1588289050e035c2d182e304960a0406a40d98006021c063810d017e0134044813507a611a41ad809d8f7a027449940c7810e000c05f83d3029e13b411981350112036c212819508ae031c2348e87153a036206dc2cd0d85036606b812b0f6d035e1558d790da60bd41308882818f021c00180bf07a6053c1bc84ed046613cc0448425026a026c18e80ad074a06d407080d5059a031a06ac2610f0d031e0268087084a02244f98d790da61af440540bf810e029400183d3032a009412b80bf1cd602cc57640bf80060f4c0438025017e09243778f67057a08cc17540bf80060f4c043819504ae0f1c0268425011210c4155808f026a0094034806d00de044c086836d051e16f42cd824d0a7a074c069809b05fa02fc04f89ef13d21c2205fc0bf0d0e1a2c6bc86d7142e1e5417a40a5884a0cc400183d31e26210c24082331e021bba044c04d05560b044924087809a022404382ab0581021e155804d0076022416582cd05f61b4c6bc89f307e6038c6bf84610af6021c498408980760b3402682ab014a02244a540a5809a00ec49a80a3859a04b2044c2ab025a2512043c2ab05f61b543ad869f0d023a8c31d844f1402276c3a38f9d0846127404480a30a121ce4294404d804a246a025c00304ee0b4c7e64037821a06e2001c0030b32009400183bd006e322c5168246806f009448d8409006e044c1858136806f01342048037004a000c1de80311bbe0c6425b83cb021a044c08c811d01060a6410a804a809b04d40268037000616441e882e9078e029420481190f2a0b9a026c00307a2102401b83bd004a00c418c859106c211d201bc025006e013431b8f1b0811013601b804d048d01ee0fa82d908b10136138827704f200dc012800312360ef46ef8a2d009a18c40438319090e06dc238815f00f5021e3188ddf0012398c03dc07b0692085a03dc2f907de0c040878ae8809b28b420784b7063204d43ef828b05f20a2c0c782d907e22b9201bc11900060ef431c803700623caa01bc0251916185408981368007009401b804d043a046400180ff049e18da001c037009a08740128ee7018e13c408683c71236163c001849102b6081422240038b2a13c427581e70862000a026c025009a41d40ae404d804a053c12483351dba002479a859a80870c540b582b307e22ba201ac321006a089201bc025006e0464021872520ea092476e8a2d0b36150442186ec808700dc08c815c806f0f1c01b403d882e0bbc1598b82806f0094026813d009a028408982c301fe00dc26a803c806f0134050810d0086009448d803705ae054201bc043006e013407f80e90142044c08682c3004a246c26884ff09520364094404d80f6010c02682b305de34fa026c04d00f700943928e6b004e32b45764043808601ec012833506660024243831a80f7010c02680251236053c0868444809b01347344043804a246c09e80ff01420b0c0868113032e134401ec4ff095607b47f08357124209941184037810e00f402181351fb61034015803700e2419c03d80250616246a025c04b05c5021e021802b010e025c0384087810e0eac0754087807a00dc0268e6908c9010e01e815c806f00f401b80430d6e057201bc0971de2028401b814e808700f409c821d02b900f6012803d147e150476e90750b3500f604b8334804b0f8c228803d004a0b546ff8409004a11fc50e803d804a00f400e8246807b1664012801d087900d605c80bb0831000e27585990006079a012c3e307a6009400e810f03a211441ec832d006a13dc1c082a51cf61bb201ac3c7006a231201dc1350f6d00d601a8471004a0f4c12981350836) (q (ReplayFast.packedGroup 6 0x3712016c0031c16390c6358c690afa097a012cd5f1aba15f46b0401f87c611da00cc019003e00941cd802d06ee028403d8f06805b00941cd82d1003e00b411b8042805b00b400f4025803e00640128aef195a1052012c01f0032009401780a101fe260c783402f995a007a012c01f195a007c00c8025082a04d4001801d023219a404a891b021637f404d807d05c60fb41f888ab043e30c2012c019008a007c1e38003004a054c0a4802f023201c402a815903b62ec437d8639039501161e3802b80060762012c2e5004a052433481f0804b3b6c0f8401f800600ac00f8119004a13540228501002e13f2022c01f0056009414e813500ae0edc26a8113078e000c1cd806f0062076c2a38a9f02fa0ae2018c0791b01009600f802b003200941cd810100060e6c0a9809b078e076400e891b023204d40f882e5012a020c171816705090096001803109a200941b98041843a1402012c135078e000c0ed801d123601040d5847b070e3604086841d032e02e4012404181d60ec2018c3c70006076c01884930a8e12b42324031891212341c289990a6a286c0208478803f00ac1e3800300320b4400f8135014212b4018831308ee07cc219843507a201342778aaf008e18b4309804503b2076c172896b13320274076819d1f4208f40334047805600c400c801f009a2abc0228019003e0b440f980471235013616881f312360284256800309f63ef4268804787d20ca4087808302d20a12022c3c7000607640ed81c1133100c600c815d003f00ac00c8031008a246c001839b003d0116015839b003200c41f3804c8063000c1cd873d0062101c48d84ad09fa01f401ec3ed024d00c6087839b000612b427e84d507420e641d18501078e0b444ae8a9103b60d7c08486731382147a015c019006200ac0a783a3029100ae086801d12360464018802b003204d47ed803700ae01c41cd8377008e0c441d5803d05c6137c7a28a2109261d3c5f0403d80ae0f1c001801d123600640ba828b03b61d3c26f8a8a806f06e4022803c8063006403b801d0232246c0188037021a06e4022c17502de0c2463b403780ee046400e891b006e01dc08c801d1236043401ec03d04de059c1f78cca807b325c1f78c20806300c400c839b06ee0c4403b83c70006007448d811903b2076c0df809d008e137c01e8175008900f600e891b021a0a2a018c01900ee050c00e891b021a04d46c0803106be02441a3828b007a0f1c00181db0df6006403b801d12360a2c089811905a206e40498f81073227042fd82c9051a17ac0f8851f09ae18e4308409386aa059c66582e1198500f61e3800303b2007408980571dd2137c48284730c1a185409b4031823203fc01e840d008e00c405c8edf0ae5024603b81190a9201dc089811900ae2414173809104ca04da048c3c70006231a03bc14f0736102200cc0bf00321384051802700ee024400180930dd902fe1e3807701460c440488003073602740ed40a380ee02441f5843108ed024e269836507d60fd41c28aaf1cc90246001822100ee0e6c05f809109a6151c2324091817e024404980770736028c02c801500060f1c089801d026a1d5c147837b03e206ac148817d0725028e05f80a300ed02661368099132a05a451e40bf804e006403b836505a20e6c049809106220e7c05f87570dd902fe1f18fe5065a05fc33d4019817e00b405f884300ee0c441cd809d065e006204ec2d10926151c0d94019817e01dc04e801911722d9c189839b04ee043c11b83c705a20f7c75d8351002902fe03b839b013a107c00c409d87360b442698365095e124c1c28d65015611ea00cc077003201641b3802f003a0cec243807b029500661e3801900ee0e6c168824904c60c441898b67108622643a68f47057e066c1ef8ebb1c0e2a8424984d909ba0cac197891b1bca40fc29c82c7000607644ce8d8920ee070c82080e1054e027405482550f1617a43d340a985560bec36986d51af21d8c4f9895502890276120820e80f706940d183f480ef01dc585809c80ef001403b807b003a02760028077048d01ee6e48c8b1e363c2c48d807b013a0fc41a182d9162d01de002907500ee000c00fc5010006007a03bc0051f56119201ac0030a010016002907507c602a2002c035017e01dc65680c505a20ecc0028edc818b009c08b8e371b92264476e83e305a2023c220407788a60e8c44580031d82018c0048edd004e37244c88aed035e3a74181831b0bf6366415f87e9084100d601a80771b92009c57683a30742000c74e82c9060607c44da8487063604d4056407788a600d61688077006a12ec3a680439c0e0e0a01ac077004e3724190811705660c545958043004e0c140c985071b920c8418a82b31602132457984a115da26441f1810f018a0fdc26e83a9043200d2062c321056611641f1831516020634202822307be28d432687aa80ef009c6e482370642146403b8e79018a142c01a40c5862a009c159897507b9010e78d8f0b0086246a05fc4b3028d02a6228899a81430de405040a79b6225fc3ab40a5891e0cea051c39b0491027e00180c2813b11641f88b2f03be335a04dc3750e7902360c1818703a9021e2458fe8810b0e6c1b88981023501ae00183d6809b091c83a8414803f00741dc801f009a054c339841504a63a741818ddb1b92080c0f48fab0df6) (ReplayFast.packedGroup 6 0x1562012cb31179e02dc5c7400d809601ac17986370c62043c08c82770292029c0068111053e00940aa8046804b175c25c86ec801b000c31b810f004209dc08c863112363a7400684d90dda06941f88024801b0cec0048bb10dd9002e035836900160034014c4070086246a006c04b001601ac27784f502fe0dd41b4815709c60df41dc808905e601243148029007200342208e27009e3a4c023805b855606c436b867d0b0a161c2ab851913f9013e316811b019216a2006c04b0006176c17984370806246c01581db009e0104006404f81a6096c15582cb1d4622a2006c26110e9002e025800300d613bc27a817f06ea0da41be808905e6043c00580fb01f240840b18aaf001a18a401483fb007211041c48a970652098412d81db0282216a01cc98514fe017c55d40138096368401c400d8006012c035836920422abc1ba84ef09ea0df404482f3052e100421d81db02aa03cc194818502821d340d282291f42145a005c0890212043c1be804900d60da448d805b06ea013c00589851b4205cc4d8830f1455002e025800305e601ac27784f50026002c00680ad0fbe01842d485671b8e090c7b981f080c3012c001817f0c663abc01581db071601040aa8f5c80b700a467983ed1a11004e001804f05e6246c03584ef09ea05fc1ba8369002603bc00a805b0056076c046804102aa0ca411c82451bda06a40d383e917223b84130887d0a3a21c202dcba71daa010401540138096000c179891b01c201ac27784f502fe055c06981071bd6058c00990110196033422081db1c86382c0aa81f1050e0b240548ed4809f000c179891b01c201ac27784f502fe0dd40ab800f0022002404b805b01ee01844d880d30056076c0aa832903423b54054827305220f94027407b8f663fb448c4079800614442b7407780d238040318ec108e900c6018840880e3012c23b4069809611dc0004067803e0002032c331015d001e1f7800680bf07bc1a5405986ee03fa02bc36500fd0156001815280a716947334051809610e417b817e809f012c04084411c1627a2025c3c700960f343db404b87a2012c492404d87de350a025c3e3123608b446240498006247a023c00303b501160028444808700841f781268083040c073403d8006075a01ccdcd088100ce138811904ee0924025814e80630434000402d821e000200cc0510001001600e891b00020dac02c836706da000c00280010b7a030c2e54005814a0062000c005005a0004099810a800300143828031000600b400280011236026c016803d069900c60168005004200c407f80590006000408c891b049e0ce431b830b07e20d3c49f4031800a1c1401680050006000448d8445067e0b4407580de805b0014010802d003a246c64583ef045e34e41598d3e805b00140018119120a015c22980410a910016002802782ba10f40f080271a9e0c54598402785b20acc5934005804e0014204802d048e045c0e7402d930a0b645514005804e091c010803307e2246c1f18407080a0f842298a0501ea0664016800514c500b601983f1048e0474016803080672ce416c8d5c806300c416c8b3715f22b844e7813e8063356c6558b8f182a064409f402d800a19c2013c027063e1054001802107de246c28084070c5a0a4a013c003004e00c4016891a806308242034027804e00246ea402791ae009a016c73d024d009e00183d700061054280907507c60a7c00c40218042317c016839b004e319c0188c5b1baa1c140048aeb0696235c62940318042317c016839b00620c045754031863e009c633802118be278401840278042317c016839b06860be416c8c5318b6009c575402d80862f6c0168aeb0066319c0108c5f00720dc462981fd02323112021c02d02262baa016c03318ce00b40bb8c2a805b00cc633802118be01a40168453029100e60198c6706860be416c8c5318b60f6c57540338042317c001803306ea0f5a019caeb0042317c00183d70042317c1b78c5306d2000c01884d11dfa31bc4cb81ef0dca18543128dcf010e13ec6228207095e0f9c615861102d208d461b403198b631c420383ed1235008600180c3004200c41778c5a806300cc010803103c2314a019c0210566319a010c38d003e11dc1e6804318ce0ee40228c6b00422bac01c814e804300c462980b318b63e845d180b900922d7c0108a33006501166338047008a2e8a023c5810062314c05d8aeb038e02cc37c82ed18b5011663385810062314c05881bf186e011457580b318b6013c010404582e2319a021c03118a608bc57580bb017a2e8c5af830f134230ac0b48c3680630b5c0188aeb013e007c02183050772028445880bb174500c604f82d1071a010c18283b906da11dc2328c5b08620f441e683af03ee00c40558c6b174630ac2638049133e394c19240438772084404f801f060a28bc2478018807302ec02f8ba28067160c634402d95d60b641be836318a6010c1f3802d16be00cc1138bda805b010c50a8a13007231c41fe8aeb06c6314c1cd802d00160112021caeb0eae05c461b403380662baa01cc36918ce0d8c629836b15d6186c021803916be00ce0198045942605dc0bc81711856311461b806503f500e61b5836318a60da4633861b00862bac509804502ee05e40b88c2b188a30dc01c81fa808b014c05b8ba28087084c5ed402f87fa))) (q (q (ReplayFast.packedGroup 5 0x1ec3da880708be08aa003c10d004e0de4031810900720b4404f8f67164e304468f83e70116006c6a8849f007d000e0448007073601a4086800900320e6c1798069021a0024016801702120df41d183a10732015400680030c66134403e899917c2062401e400387320e841d1839b005a005c18d8453015a002c26a80470592000a005c01700ca002a006c121193226c2005c06100fe124c3c48be0801300b4018873b0c6d001e04482f300d6001c1b1836f06e2002401581c1001618dc08780288017002c31c82770169002e31585cc801301ac003837106de0d8c04480490012002c48d800d0c7218dc0428dc70b990036087827700422d9c029804d078a15f40bb8cae801702240248007001201ac1b8836f06c625fc005810f04ee101c5b385f9016a01740b18097004a0f141a28177016e2da2005c37106de18e431b8085096e294407880f90316379416e400980d60dc41b7836306fa12cc4b0800900a2002c31c863704d6021428680f907f6004c4d8804e80170bcc4bf810f04ee10fc023802b087607ac0d481bd01690026035836305e6246c004810f04e2010c023802b0c5611cc22380870126184a004c06b06e20dbc31c86370eca02142e6824502ca11cc4ac400780d60224179804900160034017891b008e00240a4810d0226046403780210056014c007804d000e00440df81a50a91003e179802b0c72246c0e0800f011a01045d88036801f18e41e1813a800f002c017891b00120524086802100a6044c024804d0022258404482f3009201ac005802f008e00240a4811312360434010804d00a600440d481a50056060408c837f000e10dc21c8dd30e2e033c0de8548800f022402482f3001600bc035800d008e00240a4811312360434010804d00a600440d2802b08e6046431c876506fe01bc036800f002a01cc4f780070a91014e1f78d3e800f052426f8959047e277410d80111a7e30540038caa802315f460b82131a51003e068889b12b227a2004c08900920bcc005802f00d60034023837d1b8a0dac700819f09ba1d5c00780110012025c4d881550056014c13882770b52026423980030c2606dc1438093029a020a029c00f0c72046c02980950133382c445804e812b11cc4f48fc11da1000e00181f08127000c787404b80960652048c04b053d023600188e6810f000c26d4083800617ea040c04b137d01fe025851e80fb012c713407980063a3a030c04b1c39013e02584408073012c1c1402f801600740a480a70b9a000c0448049001600740a480a700d60cb400683f7024604441be862b00723a743768099034a068c017801300f200941e28b9102e2) (ReplayFast.packedGroup 3 0x492002c615000304d40008920800701a4038810d006a01dc20440018006001c000800900160e0400280588017022417980490006001c0048001007210a427181570016347c023800d123610bc048805b155d003602285cb164e18a402f8d5480170b4404f4009800200e4168800909ea10441d2800b06ca0f62005c91b00ae01e4021400980720b4401983a520d218e2003c00300720b4404780890092043c08680071cf6002422480810651002601c82d1004e038448d800902da18dc26e8ea8801300e41688e7b004e012c0ab800919f2104c59340078006001a004c44305a20f0429082ab05f61b4c6bc876313e6)) (q (ReplayFast.packedGroup 1 0x649280010df60f1c00388c905561ac416086d3123635e44768066800f000400283c705b6118c03a891b003e019c00e80c1021e15846c788c50046) (ReplayFast.packedGroup 0 0x3b078e011c04482cd1d46240c00080050005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22943 : (runProg 6 (evenMask 217) (s22943,get4 s22943 0) p22943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h42 h44 h64 h72 h76 h80 h84 h88 h103 h106 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4621 u39 39) u42 42) u103 103) u106 106)
  have u81 := (R (R (R (R Z4622 u39 39) u42 42) u103 103) u106 106)
  have u33 := (R (R (R (R Z4623 u39 39) u42 42) u103 103) u106 106)
  have u97 := (R (R (R (R Z4624 u39 39) u42 42) u103 103) u106 106)
  have u8 := (R (R (R (R (R Z4876 u39 39) u42 42) u72 72) u103 103) u106 106)
  have u20 := (R (R (R (R (R Z5390 u39 39) u42 42) u84 84) u103 103) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5482 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1343,Z6258,Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z7248,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3038⟩,⟨⟨(R u65 Z239 65),(R (R Z5634 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1474 29),(R (R Z6568 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2492 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3339⟩,⟨⟨Z554,Z5788,Z554,Z554⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6812,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2679 u84 84),(R (R Z7726 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3729⟩,⟨⟨(R u93 Z1070 93),Z6022,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),Z7001,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2846,(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5526,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,Z6368,Z1370,Z1370⟩,⟨(R u45 Z2304 45),Z7314,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u8 Z302 8),Z5670,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1497 93),Z6668,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5820 u39 39) u42 42) u103 103) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1785,(R (R Z6855 u64 64) u128 128),Z1785,Z1785⟩,⟨Z2750,Z7754,Z2750,Z2750⟩,Z3769⟩,⟨⟨(R u88 Z1132 88),Z6078,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1962,Z7066,Z1962,Z1962⟩,(R u49 Z2901 49),(R (R Z5261 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5559 u39 39) u42 42) u103 103) u106 106),Z88,Z88⟩,⟨Z1404,Z6434,Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z7350,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5718 u42 42) u106 106),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2578 49),Z7589,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3531⟩,⟨⟨Z926,(R (R Z5848 u42 42) u106 106),Z926,Z926⟩,⟨(R u44 Z1820 44),Z6901,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2776,(R (R Z7790 u64 64) u128 128),Z2776,Z2776⟩,Z3829⟩,⟨⟨(R u88 Z1181 88),Z6134,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u8 Z2046 8),(R (R Z7136 u64 64) u128 128),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2973,(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1424 20),Z6520,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2395 45),Z7383,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z512,Z5759,Z512,Z512⟩,⟨(R u93 Z1582 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5978,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u44 Z1838 44),Z6946,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2815,(R (R Z7851 u64 64) u128 128),Z2815,Z2815⟩,Z3879⟩,⟨⟨(R u93 Z1281 93),Z6190,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z7205,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3009,(R (R Z5447 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5490 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1350,Z6280,Z1350,Z1350⟩,⟨(R Z2240 u108 108),Z7253,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3044⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z5639,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u93 Z1485 93),Z6588,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),Z7519,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5793 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6831,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u49 Z2687 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3735⟩,⟨⟨(R u93 Z1083 93),Z6030,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z7014,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2867,Z5245⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5534 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1386,Z6394,Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z7318,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3080⟩,⟨⟨Z343,Z5679,Z343,Z343⟩,⟨(R u29 Z1502 29),Z6680,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),Z7555,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5825 u39 39) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6869,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2757,(R (R Z7762 u64 64) u128 128),Z2757,Z2757⟩,Z3794⟩,⟨⟨(R u88 Z1136 88),Z6090,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1968,Z7085,Z1968,Z1968⟩,(R u113 Z2933 113),Z5268⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5563 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,Z6444,Z1408,Z1408⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7354,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5730 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),Z6725,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5857,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1824,Z6911,Z1824,Z1824⟩,⟨Z2780,(R (R Z7796 u64 64) u128 128),Z2780,Z2780⟩,Z3848⟩,⟨⟨Z1200,Z6152,Z1200,Z1200⟩,⟨(R u8 Z2050 8),Z7146,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2985,(R (R Z5296 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5601 u42 42) u106 106),Z141,Z141⟩,⟨(R u76 Z1442 76),(R (R Z6530 u64 64) u128 128),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2412 109),(R (R Z7391 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3263⟩,⟨⟨(R Z534 u12 12),(R (R Z5764 u39 39) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1592 93),Z6773,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2649,(R (R Z7696 u64 64) u128 128),Z2649,Z2649⟩,Z3641⟩,⟨⟨(R u20 Z992 20),Z5990,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1850,(R (R Z6958 u64 64) u128 128),Z1850,Z1850⟩,Z2822,Z3885⟩,⟨⟨(R u93 Z1293 93),Z6212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2192 44),Z7216,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3018,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,Z6288,Z1355,Z1355⟩,⟨(R u44 Z2250 44),(R (R Z7271 u64 64) u128 128),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3049⟩,⟨⟨Z283,(R (R Z5656 u42 42) u106 106),Z283,Z283⟩,⟨(R u93 Z1489 93),(R (R Z6600 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z7525,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩,⟨⟨(R u76 Z599 76),(R (R Z5799 u42 42) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1750,Z6840,Z1750,Z1750⟩,⟨(R u113 Z2719 113),Z7738,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩,⟨⟨Z1114,Z6050,Z1114,Z1114⟩,⟨Z1936,(R (R Z7030 u64 64) u128 128),Z1936,Z1936⟩,(R u88 Z2876 88),(R (R Z5251 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5543 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1393,Z6408,Z1393,Z1393⟩,⟨(R u109 Z2319 109),Z7323,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5689 u42 42) u106 106),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1507 29),Z6692,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨Z776,(R (R Z5835 u39 39) u103 103),Z776,Z776⟩,⟨Z1811,(R (R Z6873 u64 64) u128 128),Z1811,Z1811⟩,⟨Z2768,Z7770,Z2768,Z2768⟩,Z3810⟩,⟨⟨Z1148,(R (R Z6098 u64 64) u128 128),Z1148,Z1148⟩,⟨Z1973,Z7093,Z1973,Z1973⟩,Z2946,Z5281⟩⟩,⟨⟨⟨Z113,(R (R Z5570 u42 42) u106 106),Z113,Z113⟩,⟨Z1412,Z6496,Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z7360,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z455,(R (R Z5735 u42 42) u106 106),Z455,Z455⟩,⟨(R u29 Z1564 29),Z6734,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨Z936,Z5958,Z936,Z936⟩,⟨Z1830,Z6919,Z1830,Z1830⟩,⟨Z2784,(R (R Z7811 u64 64) u128 128),Z2784,Z2784⟩,Z3856⟩,⟨⟨(R u88 Z1242 88),Z6160,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2070,(R (R Z7166 u64 64) u128 128),Z2070,Z2070⟩,Z2994,Z5311⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5617 u39 39) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u76 Z1449 76),Z6546,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2435,(R (R Z7397 u64 64) u128 128),Z2435,Z2435⟩,Z3320⟩,⟨⟨(R u76 Z542 76),(R (R Z5771 u42 42) u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1604,Z6797,Z1604,Z1604⟩,⟨Z2665,Z7703,Z2665,Z2665⟩,Z3647⟩,⟨⟨(R u20 Z999 20),Z5998,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1857,Z6983,Z1857,Z1857⟩,Z2835,Z5213⟩,⟨⟨Z1321,(R (R Z6232 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u44 Z2199 44),Z7222,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3029,Z5471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,Z6358,Z1359,Z1359⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z7307,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,(R u44 Z3055 44)⟩,⟨⟨(R Z296 u72 72),(R (R Z5665 u42 42) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1493 93),Z6658,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),Z7534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5816,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1761 u97 97),(R (R Z6847 u64 64) u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2734,Z7743,Z2734,Z2734⟩,Z3763⟩,⟨⟨(R Z1121 u24 24),Z6064,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1951,Z7042,Z1951,Z1951⟩,(R u88 Z2885 88),Z5257⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1400,Z6416,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z7344,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u8 Z357 8),Z5713,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1527 93),Z6704,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),Z7582,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5840 u42 42) u106 106),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1815 u97 97),(R (R Z6883 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2772,(R (R Z7775 u64 64) u128 128),Z2772,Z2772⟩,Z3816⟩,⟨⟨(R Z1173 u24 24),Z6114,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2030,(R (R Z7106 u64 64) u128 128),Z2030,Z2030⟩,Z2964,(R (R Z5287 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5588,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1417,Z6510,Z1417,Z1417⟩,⟨(R u45 Z2383 45),Z7367,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3209⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5751,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1568 29),Z6746,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩,⟨⟨Z979,Z5966,Z979,Z979⟩,⟨Z1834,Z6924,Z1834,Z1834⟩,⟨Z2796,Z7840,Z2796,Z2796⟩,Z3873⟩,⟨⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z6172,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7183,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2998 u106 106),Z5434⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5628 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1458 76),Z6556,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u80 Z2476 80),Z7495,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3326⟩,⟨⟨(R u76 Z547 76),Z5776,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2675,(R (R Z7711 u64 64) u128 128),Z2675,Z2675⟩,Z3689⟩,⟨⟨(R u20 Z1009 20),Z6014,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1866 u108 108),Z6995,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2839 u103 103),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨Z1329,Z6250,Z1329,Z1329⟩,⟨Z2230,Z7243,Z2230,Z2230⟩,Z3033,Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5484 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1344,Z6270,Z1344,Z1344⟩,⟨(R Z2237 u108 108),Z7249,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3041⟩,⟨⟨Z244,(R (R Z5635 u42 42) u106 106),Z244,Z244⟩,⟨(R u29 Z1477 29),Z6572,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2495 49),Z7512,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3341⟩,⟨⟨Z555,(R (R (R (R Z5789 u39 39) u42 42) u103 103) u106 106),Z555,Z555⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6813,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2680 u84 84),(R (R Z7729 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3730⟩,⟨⟨(R u93 Z1076 93),Z6024,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7003,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2852,(R (R Z5240 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,Z6378,Z1380,Z1380⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7315,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3067⟩,⟨⟨(R u8 Z305 8),(R (R Z5672 u39 39) u103 103),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1498 93),(R (R Z6670 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R (R Z5821 u39 39) u42 42) u103 103) u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6857,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2751,Z7756,Z2751,Z2751⟩,Z3771⟩,⟨⟨(R u88 Z1133 88),Z6084,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1963,(R (R Z7067 u64 64) u128 128),Z1963,Z1963⟩,(R u113 Z2921 113),Z5264⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5560 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1405,Z6436,Z1405,Z1405⟩,⟨Z2329,Z7351,Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5724,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1535 93),Z6715,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z7591,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3536⟩,⟨⟨Z927,(R (R Z5849 u42 42) u106 106),Z927,Z927⟩,⟨Z1821,Z6904,Z1821,Z1821⟩,⟨Z2777,(R (R Z7793 u64 64) u128 128),Z2777,Z2777⟩,Z3830⟩,⟨⟨(R u88 Z1182 88),Z6138,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2047,Z7137,Z2047,Z2047⟩,Z2976,(R (R Z5292 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5598,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1426,Z6524,Z1426,Z1426⟩,⟨(R u45 Z2398 45),Z7385,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z525,Z5760,Z525,Z525⟩,⟨(R u93 Z1583 93),Z6769,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2628,Z7688,Z2628,Z2628⟩,Z3635⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5980,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1845,Z6948,Z1845,Z1845⟩,⟨Z2817,(R (R Z7852 u64 64) u128 128),Z2817,Z2817⟩,Z3880⟩,⟨⟨(R u93 Z1286 93),Z6192,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z7206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3011,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5491 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1352,Z6282,Z1352,Z1352⟩,⟨Z2241,Z7259,Z2241,Z2241⟩,Z3045⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z5643,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1486 93),Z6592,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),Z7520,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨(R u76 Z593 76),(R (R Z5794 u39 39) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1735 u33 33),Z6833,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2708 113),Z7733,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩,⟨⟨(R u93 Z1088 93),Z6032,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7015 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u88 Z2870 88),Z5247⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5535 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1388,(R (R Z6398 u64 64) u128 128),Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R (R Z7319 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3082⟩,⟨⟨(R Z347 u72 72),(R (R (R (R Z5680 u39 39) u42 42) u103 103) u106 106),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6686 u64 64) u128 128),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2550 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5827 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1799,Z6870,Z1799,Z1799⟩,⟨Z2762,(R (R Z7765 u64 64) u128 128),Z2762,Z2762⟩,Z3795⟩,⟨⟨(R u88 Z1137 88),Z6092,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1969,Z7086,Z1969,Z1969⟩,(R u113 Z2934 113),(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5564 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,(R (R Z6446 u64 64) u128 128),Z1409,Z1409⟩,⟨(R u45 Z2337 45),Z7356,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3183⟩,⟨⟨(R u65 Z446 65),(R (R Z5731 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),Z6729,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),Z7599,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3575⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5872,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u44 Z1826 44),Z6912,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2781,Z7805,Z2781,Z2781⟩,Z3849⟩,⟨⟨(R u88 Z1229 88),Z6154,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2051 u39 39),Z7150,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2987,(R (R Z5297 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z5610 u42 42) u106 106),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1443,(R (R Z6532 u64 64) u128 128),Z1443,Z1443⟩,⟨(R u109 Z2420 109),(R (R Z7394 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3317⟩,⟨⟨(R Z536 u12 12),(R (R Z5767 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1593 93),(R (R Z6778 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2659,Z7697,Z2659,Z2659⟩,Z3642⟩,⟨⟨(R u20 Z993 20),Z5992,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1851,Z6961,Z1851,Z1851⟩,Z2828,Z3886⟩,⟨⟨(R Z1304 u81 81),Z6216,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2193 44),Z7217,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3023,Z5464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5513 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1356,(R (R Z6290 u64 64) u128 128),Z1356,Z1356⟩,⟨(R u44 Z2259 44),Z7280,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3051⟩,⟨⟨Z292,Z5660,Z292,Z292⟩,⟨(R u93 Z1490 93),Z6606,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7526,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3418⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5800 u42 42) u106 106),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1751,Z6842,Z1751,Z1751⟩,⟨(R u113 Z2720 113),Z7739,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩,⟨⟨(R Z1116 u24 24),Z6058,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,(R (R Z7035 u64 64) u128 128),Z1937,Z1937⟩,Z2878,Z5252⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5544 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1394,Z6410,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z7324,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5690 u42 42) u106 106),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6694,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2554 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5836 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6877 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2769,Z7771,Z2769,Z2769⟩,Z3811⟩,⟨⟨Z1167,(R (R Z6100 u64 64) u128 128),Z1167,Z1167⟩,⟨Z1974,(R (R Z7094 u64 64) u128 128),Z1974,Z1974⟩,Z2947,Z5283⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5571 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,Z6498,Z1413,Z1413⟩,⟨(R u109 Z2358 109),(R (R Z7361 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z459,(R (R Z5736 u42 42) u106 106),Z459,Z459⟩,⟨(R u29 Z1565 29),Z6735,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),Z7618,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩,⟨⟨(R u20 Z941 20),Z5960,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1831,Z6921,Z1831,Z1831⟩,⟨Z2785,(R (R Z7814 u64 64) u128 128),Z2785,Z2785⟩,Z3861⟩,⟨⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6162,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2073,Z7174,Z2073,Z2073⟩,(R Z2995 u106 106),Z5312⟩⟩,⟨⟨⟨Z194,(R (R Z5618 u42 42) u106 106),Z194,Z194⟩,⟨(R u76 Z1451 76),Z6548,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2440 44),Z7490,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3323⟩,⟨⟨(R u76 Z544 76),(R (R Z5772 u42 42) u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1606,Z6800,Z1606,Z1606⟩,⟨Z2666,(R (R Z7704 u64 64) u128 128),Z2666,Z2666⟩,Z3649⟩,⟨⟨(R u20 Z1003 20),Z6006,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1860,Z6984,Z1860,Z1860⟩,(R Z2836 u103 103),(R (R Z5214 u39 39) u103 103)⟩,⟨⟨Z1322,Z6238,Z1322,Z1322⟩,⟨Z2205,Z7239,Z2205,Z2205⟩,Z3030,Z5472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5523,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z6359,Z1360,Z1360⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z7309,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,(R u44 Z3060 44)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5666,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1494 93),Z6660,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),Z7535,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3430⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R (R Z5817 u39 39) u42 42) u103 103) u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6848,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2742,Z7745,Z2742,Z2742⟩,Z3764⟩,⟨⟨(R u88 Z1122 88),Z6066,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1954,Z7048,Z1954,Z1954⟩,(R Z2887 u128 128),Z5258⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5551 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1401,Z6426,Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z7345,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z360 8),Z5714,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1528 93),(R (R Z6706 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),Z7583,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩,⟨⟨Z883,(R (R Z5841 u42 42) u106 106),Z883,Z883⟩,⟨(R (R Z1817 u97 97) u103 103),Z6887,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2773,Z7784,Z2773,Z2773⟩,Z3820⟩,⟨⟨(R u88 Z1175 88),Z6126,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u8 Z2043 8),Z7120,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z2969 u42 42),(R (R Z5288 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5590 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1418 20),Z6512,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2385 45),(R (R Z7369 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3211⟩,⟨⟨(R u76 Z488 76),(R (R Z5753 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1569 29),(R (R Z6747 u64 64) u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩,⟨⟨Z980,Z5968,Z980,Z980⟩,⟨(R u44 Z1835 44),Z6926,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2802,(R (R Z7841 u64 64) u128 128),Z2802,Z2802⟩,Z3874⟩,⟨⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z6178,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7187 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2999,(R (R Z5435 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5629 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1461 u84 84),Z6560,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7496,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3328⟩,⟨⟨(R u76 Z548 76),Z5777,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6807,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2676 u84 84),Z7720,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3691⟩,⟨⟨(R (R u20 Z1014 20) u24 24),Z6016,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1867,Z6996,Z1867,Z1867⟩,Z2840,Z5234⟩,⟨⟨Z1335,Z6252,Z1335,Z1335⟩,⟨Z2231,Z7244,Z2231,Z2231⟩,Z3034,Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5487 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1347,Z6272,Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z7251,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3042⟩,⟨⟨Z247,(R (R Z5636 u42 42) u106 106),Z247,Z247⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6580,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7513,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3347⟩,⟨⟨Z557,(R (R Z5790 u39 39) u103 103),Z557,Z557⟩,⟨Z1712,Z6815,Z1712,Z1712⟩,⟨Z2681,Z7730,Z2681,Z2681⟩,Z3732⟩,⟨⟨(R u93 Z1077 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z7007,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2865 u24 24) u64 64),Z5243⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1381,Z6380,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z7316,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u8 Z308 8),(R (R Z5673 u42 42) u106 106),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1499 93),(R (R Z6672 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z7552,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3458⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R (R Z5822 u39 39) u42 42) u103 103) u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6861,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2754,(R (R Z7758 u64 64) u128 128),Z2754,Z2754⟩,Z3773⟩,⟨⟨(R u88 Z1134 88),Z6086,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1966,Z7082,Z1966,Z1966⟩,(R u113 Z2927 113),Z5265⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5561 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,Z6438,Z1406,Z1406⟩,⟨(R u45 Z2331 45),(R (R Z7352 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R (R Z5725 u39 39) u42 42) u103 103) u106 106),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R Z1552 u78 78),Z6720,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2586 49),Z7592,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3540⟩,⟨⟨Z929,(R (R Z5851 u42 42) u106 106),Z929,Z929⟩,⟨Z1822,Z6906,Z1822,Z1822⟩,⟨Z2778,Z7794,Z2778,Z2778⟩,Z3845⟩,⟨⟨(R u88 Z1184 88),Z6146,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u8 Z2048 8),Z7139,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2979,(R (R Z5294 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5599,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1431 20),Z6526,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2409 109),Z7386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z529,(R (R (R (R Z5761 u39 39) u42 42) u103 103) u106 106),Z529,Z529⟩,⟨(R u93 Z1590 93),Z6770,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u20 Z2646 20),Z7689,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3637⟩,⟨⟨(R Z988 u81 81),Z5986,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1847,Z6950,Z1847,Z1847⟩,Z2818,Z3881⟩,⟨⟨(R u93 Z1287 93),Z6200,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7209,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3012,(R (R Z5456 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5493 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1353,Z6284,Z1353,Z1353⟩,⟨(R u44 Z2247 44),(R (R Z7264 u64 64) u128 128),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3046⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z5648,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u93 Z1487 93),Z6596,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3397⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5795 u39 39) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z6838 u64 64) u128 128),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2713 113),Z7735,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3741⟩,⟨⟨(R Z1091 u81 81),Z6036,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z7025,Z1924,Z1924⟩,Z2872,Z5249⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1390,(R (R Z6400 u64 64) u128 128),Z1390,Z1390⟩,⟨(R u109 Z2317 109),Z7321,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3087⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5684 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1504 29),(R (R Z6688 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),Z7557,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3464⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5833 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1800,Z6871,Z1800,Z1800⟩,⟨Z2763,(R (R Z7767 u64 64) u128 128),Z2763,Z2763⟩,Z3797⟩,⟨⟨Z1140,Z6094,Z1140,Z1140⟩,⟨Z1971,Z7089,Z1971,Z1971⟩,(R u113 Z2939 113),Z5275⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5565 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,(R (R Z6448 u64 64) u128 128),Z1410,Z1410⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7357,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3201⟩,⟨⟨(R u65 Z447 65),(R (R Z5732 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1556 29),(R (R Z6730 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3589⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5954,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u44 Z1827 44),Z6913,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2782,Z7806,Z2782,Z2782⟩,Z3854⟩,⟨⟨(R u88 Z1231 88),Z6156,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2067,(R (R Z7151 u64 64) u128 128),Z2067,Z2067⟩,Z2990,Z5301⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5614,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1445 76),Z6536,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2421 109),Z7395,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3318⟩,⟨⟨(R Z537 u12 12),(R (R Z5768 u42 42) u106 106),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1594 93),Z6793,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2660,Z7699,Z2660,Z2660⟩,Z3644⟩,⟨⟨(R u20 Z997 20),Z5994,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,Z6963,Z1854,Z1854⟩,Z2831,Z5211⟩,⟨⟨Z1307,Z6220,Z1307,Z1307⟩,⟨(R u44 Z2197 44),Z7219,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3026,(R (R Z5466 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5514 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1357,(R (R Z6292 u64 64) u128 128),Z1357,Z1357⟩,⟨(R u44 (R Z2263 u42 42) 44),(R (R Z7282 u64 64) u128 128),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,Z3052⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5662,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1491 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,(R (R Z7530 u64 64) u128 128),Z2522,Z2522⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5801 u42 42) u106 106),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6843,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2726 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3761⟩,⟨⟨(R Z1118 u24 24),Z6060,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,Z7037,Z1940,Z1940⟩,(R u88 Z2879 88),Z5255⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1395,Z6412,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z7326,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z352 u103 103),(R (R Z5691 u42 42) u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1509 29),Z6696,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),Z7579,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3493⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5837 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6880 u64 64) u128 128),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2770,Z7773,Z2770,Z2770⟩,Z3813⟩,⟨⟨(R Z1169 u24 24),Z6102,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,Z7097,Z1975,Z1975⟩,Z2953,Z5284⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5582,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1414,Z6500,Z1414,Z1414⟩,⟨(R u109 Z2363 109),Z7362,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u14 Z465 14),(R (R Z5737 u42 42) u106 106),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1566 29),Z6737,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),Z7620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩,⟨⟨Z955,Z5962,Z955,Z955⟩,⟨(R u44 Z1832 44),Z6922,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2786,(R (R Z7816 u64 64) u128 128),Z2786,Z2786⟩,Z3866⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z6166 u64 64) u128 128),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7175,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z2996 u106 106),Z5427⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5625 u39 39) u42 42) u103 103) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1452,Z6552,Z1452,Z1452⟩,⟨(R (R Z2459 u16 16) u64 64),Z7491,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3324⟩,⟨⟨(R u76 Z545 76),(R (R Z5773 u42 42) u106 106),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6801,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2668,Z7706,Z2668,Z2668⟩,Z3661⟩,⟨⟨(R u20 Z1004 20),Z6008,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1863,(R (R Z6991 u64 64) u128 128),Z1863,Z1863⟩,(R Z2837 u103 103),(R (R Z5215 u42 42) u106 106)⟩,⟨⟨Z1323,Z6242,Z1323,Z1323⟩,⟨Z2209,Z7240,Z2209,Z2209⟩,Z3031,(R (R Z5473 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5524 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,Z6362,Z1368,Z1368⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7310,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3061⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5668,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1495 93),Z6662,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z7536,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5818 u39 39) u42 42) u103 103) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6850,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2748,Z7746,Z2748,Z2748⟩,Z3765⟩,⟨⟨(R u88 Z1124 88),Z6068,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1956,Z7054,Z1956,Z1956⟩,Z2893,Z5259⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5552 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1402,Z6428,Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z7347,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z366 8),Z5716,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1530 93),(R (R Z6708 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2575,Z7585,Z2575,Z2575⟩,Z3503⟩,⟨⟨(R u20 Z894 20),(R (R Z5842 u42 42) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1818,Z6890,Z1818,Z1818⟩,⟨Z2774,Z7785,Z2774,Z2774⟩,Z3821⟩,⟨⟨(R u88 Z1179 88),Z6130,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2044,(R (R Z7127 u64 64) u128 128),Z2044,Z2044⟩,(R Z2970 u42 42),(R (R Z5289 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5591 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1420,Z6516,Z1420,Z1420⟩,⟨(R u45 Z2386 45),Z7375,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z499 76),(R (R Z5754 u42 42) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1580 93),Z6754,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3620⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5974,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u44 Z1836 44),Z6930,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2805,(R (R Z7842 u64 64) u128 128),Z2805,Z2805⟩,Z3875⟩,⟨⟨Z1254,Z6182,Z1254,Z1254⟩,⟨(R Z2082 u72 72),Z7202,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3005,Z5443⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5630 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1468 29),Z6564,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),Z7498,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩,⟨⟨Z550,Z5781,Z550,Z550⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6809,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2677 u84 84),Z7721,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3725⟩,⟨⟨Z1042,Z6018,Z1042,Z1042⟩,⟨(R Z1868 u108 108),Z6997,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2841,Z5237⟩,⟨⟨Z1341,Z6254,Z1341,Z1341⟩,⟨Z2232,Z7245,Z2232,Z2232⟩,Z3035,Z5480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5488 u42 42) u106 106),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1348,Z6276,Z1348,Z1348⟩,⟨(R Z2239 u108 108),Z7252,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3043⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R Z5637 u42 42) u106 106),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u93 Z1484 93),Z6584,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),Z7516,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨Z564,(R (R Z5792 u39 39) u103 103),Z564,Z564⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z6817 u64 64) u128 128),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u49 Z2682 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨(R u93 Z1082 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z7010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2866 u24 24) u64 64),Z5244⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5532,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,Z6386,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z7317,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u44 Z3072 44)⟩,⟨⟨Z340,Z5676,Z340,Z340⟩,⟨(R u29 Z1501 29),Z6676,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),Z7554,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨Z724,(R (R Z5824 u39 39) u103 103),Z724,Z724⟩,⟨(R Z1789 u33 33),(R (R Z6862 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2755,Z7760,Z2755,Z2755⟩,Z3793⟩,⟨⟨(R u88 Z1135 88),Z6088,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1967,Z7084,Z1967,Z1967⟩,(R u113 Z2928 113),Z5267⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5562 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,Z6440,Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z7353,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z5728 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,Z6721,Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z7593,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3564⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5852 u42 42) u106 106),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u44 Z1823 44),Z6907,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2779,(R (R Z7795 u64 64) u128 128),Z2779,Z2779⟩,Z3847⟩,⟨⟨Z1190,Z6148,Z1190,Z1190⟩,⟨(R u8 Z2049 8),Z7143,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2983,(R (R Z5295 u42 42) u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z5600 u39 39) u103 103),Z139,Z139⟩,⟨Z1440,Z6528,Z1440,Z1440⟩,⟨(R u109 Z2411 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z531,(R (R Z5762 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1591 93),Z6771,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u20 Z2647 20),Z7691,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3639⟩,⟨⟨(R u20 Z991 20),Z5988,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1848,Z6955,Z1848,Z1848⟩,Z2820,Z3882⟩,⟨⟨(R u93 Z1292 93),Z6210,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R (R Z7214 u64 64) u128 128),Z2189,Z2189⟩,Z3016,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1354,Z6286,Z1354,Z1354⟩,⟨(R u44 Z2248 44),Z7267,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3047⟩,⟨⟨(R u14 Z267 14),Z5653,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1488 93),(R (R Z6598 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z7522,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5798 u42 42) u106 106),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6839,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2714 113),Z7736,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩,⟨⟨Z1095,Z6046,Z1095,Z1095⟩,⟨Z1927,(R (R Z7026 u64 64) u128 128),Z1927,Z1927⟩,(R u88 Z2873 88),(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5542,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z7322,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3093⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5686 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6690,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2552 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩,⟨⟨(R u80 Z755 80),(R (R Z5834 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1801,Z6872,Z1801,Z1801⟩,⟨Z2764,(R (R Z7768 u64 64) u128 128),Z2764,Z2764⟩,Z3799⟩,⟨⟨Z1146,Z6096,Z1146,Z1146⟩,⟨Z1972,Z7091,Z1972,Z1972⟩,Z2942,(R (R Z5277 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5568 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,Z6494,Z1411,Z1411⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7358,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3202⟩,⟨⟨(R u65 Z452 65),(R (R Z5734 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1557 29),Z6732,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),Z7606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩,⟨⟨(R Z934 u81 81),Z5956,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u44 Z1829 44),Z6918,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2783,(R (R Z7807 u64 64) u128 128),Z2783,Z2783⟩,Z3855⟩,⟨⟨(R u88 Z1236 88),Z6158,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2068,(R (R Z7162 u64 64) u128 128),Z2068,Z2068⟩,(R Z2993 u106 106),Z5309⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5615,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1446,Z6540,Z1446,Z1446⟩,⟨(R u109 Z2424 109),(R (R Z7396 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3319⟩,⟨⟨(R u76 Z541 76),(R (R Z5770 u42 42) u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1595 93),Z6795,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2662,Z7702,Z2662,Z2662⟩,Z3645⟩,⟨⟨(R u20 Z998 20),Z5996,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1856,Z6969,Z1856,Z1856⟩,(R Z2834 u103 103),Z5212⟩,⟨⟨Z1317,Z6224,Z1317,Z1317⟩,⟨(R u44 Z2198 44),Z7221,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3028,Z5467⟩⟩⟩,⟨⟨⟨⟨Z35,Z5521,Z35,Z35⟩,⟨Z1358,Z6350,Z1358,Z1358⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),(R (R Z7286 u64 64) u128 128),(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,Z3054⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5664 u39 39) u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1492 93),Z6656,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),Z7533,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3424⟩,⟨⟨(R u76 Z605 76),Z5813,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6846,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2731,Z7742,Z2731,Z2731⟩,Z3762⟩,⟨⟨(R Z1119 u24 24),Z6062,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z7039,Z1943,Z1943⟩,(R u88 Z2882 88),Z5256⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5549,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1396,Z6414,Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R (R Z7331 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u8 Z354 8),(R (R Z5710 u42 42) u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6700 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2556 113),Z7580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3495⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5839 u42 42) u106 106),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6882 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2771,Z7774,Z2771,Z2771⟩,Z3814⟩,⟨⟨(R Z1171 u24 24),Z6108,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1976,Z7101,Z1976,Z1976⟩,Z2959,(R (R (R (R Z5285 u39 39) u42 42) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5583,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1415 20),Z6502,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2382,Z7364,Z2382,Z2382⟩,(R Z3208 u128 128)⟩,⟨⟨(R u14 Z476 14),Z5740,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1567 29),Z6742,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),Z7621,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩,⟨⟨(R Z962 u17 17),Z5964,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u44 Z1833 44),Z6923,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2787,(R (R Z7817 u64 64) u128 128),Z2787,Z2787⟩,Z3868⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),(R (R Z6168 u64 64) u128 128),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7180,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2997 u106 106),Z5430⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5626 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u76 Z1455 76),Z6554,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u80 Z2470 80),Z7492,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3325⟩,⟨⟨(R u76 Z546 76),Z5775,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6803,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2671,Z7709,Z2671,Z2671⟩,Z3668⟩,⟨⟨(R u20 Z1005 20),Z6012,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1865 u108 108),Z6992,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2838 u103 103),Z5221⟩,⟨⟨Z1327,Z6244,Z1327,Z1327⟩,⟨Z2229,Z7242,Z2229,Z2229⟩,Z3032,(R (R Z5474 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5525 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,Z6366,Z1369,Z1369⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z7311,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,(R u44 Z3062 44)⟩,⟨⟨Z300,Z5669,Z300,Z300⟩,⟨(R u93 Z1496 93),Z6664,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z7537,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5819 u39 39) u42 42) u103 103) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z6854,Z1765,Z1765⟩,⟨Z2749,(R (R Z7747 u64 64) u128 128),Z2749,Z2749⟩,Z3767⟩,⟨⟨(R u88 Z1125 88),Z6070,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1957,Z7059,Z1957,Z1957⟩,(R u49 Z2895 49),(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,Z5555,Z87,Z87⟩,⟨Z1403,Z6432,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z7348,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5717 u39 39) u103 103),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1531 93),(R (R Z6710 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2576 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3512⟩,⟨⟨(R Z908 u17 17),(R (R Z5847 u42 42) u106 106),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,⟨Z2775,(R (R Z7786 u64 64) u128 128),Z2775,Z2775⟩,Z3823⟩,⟨⟨(R u88 Z1180 88),Z6132,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u8 Z2045 8),Z7133,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2972 u42 42),(R (R Z5290 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1422 20),Z6518,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2394 45),(R (R Z7376 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5757,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1581 93),Z6758,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5976,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1837,(R (R Z6931 u64 64) u128 128),Z1837,Z1837⟩,⟨(R Z2810 u39 39),(R (R Z7848 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3878⟩,⟨⟨(R u29 Z1255 29),Z6184,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z7204,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3006,Z5444⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5631 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1470 29),(R (R Z6566 u64 64) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2491 49),Z7499,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3337⟩,⟨⟨Z551,Z5785,Z551,Z551⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6810,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2678 u84 84),(R (R Z7722 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3726⟩,⟨⟨(R u29 Z1057 29),Z6020,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1869 u108 108),(R (R Z7000 u64 64) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2843,Z5238⟩,⟨⟨Z1342,Z6256,Z1342,Z1342⟩,⟨Z2235,(R (R Z7247 u64 64) u128 128),Z2235,Z2235⟩,Z3037,(R (R (R (R Z5481 u39 39) u42 42) u103 103) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22943 ok22943)
